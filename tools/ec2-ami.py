#!/usr/bin/env python3
"""OS 4.0 AWS EC2 Graviton (arm64 UEFI) AMI builder and test-instance helper.

Uses AWS EBS Direct APIs (StartSnapshot / PutSnapshotBlock / CompleteSnapshot)
so no S3 bucket or vmimport IAM role is required: only the non-zero 512 KiB
blocks of the 1 GiB GPT image are uploaded (~1-2 MiB total, ~5 seconds).

All AWS resources created are tagged `Project=os4` and instance launches are
restricted to `t4g.*` types (DECISIONS.md #152).

Examples:
  # Offline validation & block scan (no AWS credentials needed):
  python3 tools/ec2-ami.py upload --dry-run build/ec2-disk.img

  # Upload snapshot & register arm64 UEFI AMI:
  python3 tools/ec2-ami.py upload --profile os4 --region eu-west-2 build/ec2-disk.img

  # Launch a t4g.nano test instance from the AMI:
  python3 tools/ec2-ami.py launch --profile os4 --region eu-west-2 --ami ami-...

  # Read serial console output:
  python3 tools/ec2-ami.py console --profile os4 --region eu-west-2 i-...

  # Terminate all Project=os4 instances (and optionally delete AMIs/snapshots):
  python3 tools/ec2-ami.py cleanup --profile os4 --region eu-west-2
"""

import argparse
import base64
import datetime
import hashlib
import os
import struct
import sys
import time
import uuid
import zlib

SECTOR_SIZE = 512
EBS_BLOCK_SIZE = 512 * 1024  # 512 KiB (fixed by AWS EBS Direct APIs)
GIB = 1024 * 1024 * 1024
ESP_TYPE_GUID = uuid.UUID("c12a7328-f81f-11d2-ba4b-00a0c93ec93b").bytes_le
ZERO_BLOCK = b"\x00" * EBS_BLOCK_SIZE


def verify_gpt(path: str) -> int:
    """Validate Protective MBR, Primary/Backup GPT headers + CRCs, and ESP entry.
    Returns total disk size in bytes (a positive multiple of 1 GiB)."""
    size = os.path.getsize(path)
    if size < GIB or size % GIB != 0:
        raise SystemExit(f"ERROR: {path} size ({size} bytes) must be a positive multiple of 1 GiB")
    total_lbas = size // SECTOR_SIZE

    with open(path, "rb") as f:
        # 1. Protective MBR
        f.seek(0)
        mbr = f.read(SECTOR_SIZE)
        if mbr[510:512] != b"\x55\xaa":
            raise SystemExit("ERROR: missing MBR boot signature 0x55AA at LBA 0")
        if mbr[450] != 0xEE:
            raise SystemExit(f"ERROR: MBR partition 0 type is 0x{mbr[450]:02x}, expected 0xEE (GPT)")

        # 2. Primary & Backup GPT Headers
        for label, lba in [("primary", 1), ("backup", total_lbas - 1)]:
            f.seek(lba * SECTOR_SIZE)
            hdr = f.read(92)
            sig, rev, hdr_size, crc_stored, _, my_lba, alt_lba, _, _, _, part_lba, n_ent, ent_sz, part_crc = (
                struct.unpack("<8sIIIIQQQQ16sQIII", hdr)
            )
            if sig != b"EFI PART":
                raise SystemExit(f"ERROR: invalid {label} GPT signature: {sig!r}")
            if hdr_size != 92 or my_lba != lba:
                raise SystemExit(f"ERROR: invalid {label} GPT header fields (size={hdr_size}, my_lba={my_lba})")
            hdr_zero = hdr[:16] + b"\x00\x00\x00\x00" + hdr[20:]
            crc_calc = zlib.crc32(hdr_zero) & 0xFFFFFFFF
            if crc_calc != crc_stored:
                raise SystemExit(
                    f"ERROR: {label} GPT header CRC mismatch (stored=0x{crc_stored:08x}, calc=0x{crc_calc:08x})"
                )
            f.seek(part_lba * SECTOR_SIZE)
            entries = f.read(n_ent * ent_sz)
            pcrc_calc = zlib.crc32(entries) & 0xFFFFFFFF
            if pcrc_calc != part_crc:
                raise SystemExit(
                    f"ERROR: {label} GPT partition array CRC mismatch (stored=0x{part_crc:08x}, calc=0x{pcrc_calc:08x})"
                )
            if label == "primary":
                type_guid, _, start_lba, end_lba = struct.unpack("<16s16sQQ", entries[:48])
                if type_guid != ESP_TYPE_GUID:
                    raise SystemExit("ERROR: partition 0 is not an EFI System Partition (ESP)")
                if start_lba < 34 or end_lba >= total_lbas - 33 or end_lba < start_lba:
                    raise SystemExit(f"ERROR: invalid ESP LBA range {start_lba}..{end_lba}")
    return size


def iter_nonzero_blocks(path: str):
    """Yield (block_index, b64_sha256, data) for every non-zero 512 KiB block."""
    with open(path, "rb") as f:
        idx = 0
        while True:
            chunk = f.read(EBS_BLOCK_SIZE)
            if not chunk:
                break
            if len(chunk) < EBS_BLOCK_SIZE:
                chunk = chunk.ljust(EBS_BLOCK_SIZE, b"\x00")
            if chunk != ZERO_BLOCK:
                b64 = base64.b64encode(hashlib.sha256(chunk).digest()).decode("ascii")
                yield idx, b64, chunk
            idx += 1


def make_session(profile: str | None, region: str | None):
    try:
        import boto3
    except ImportError:
        raise SystemExit(
            "ERROR: boto3 is required for live AWS operations.\n"
            "Install it with: pip install boto3 (or run with --dry-run offline)."
        )
    return boto3.Session(profile_name=profile, region_name=region)


def cmd_upload(args) -> None:
    size = verify_gpt(args.image)
    vol_gib = size // GIB
    total_blocks = size // EBS_BLOCK_SIZE
    blocks = list(iter_nonzero_blocks(args.image))
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%d-%H%M%S")
    ami_name = args.name or f"os4-ec2-arm64-{stamp}"

    print(f"GPT image verified: {args.image} ({vol_gib} GiB, {total_blocks} total 512 KiB blocks)")
    print(f"Non-zero blocks to upload: {len(blocks)} ({len(blocks) * 512} KiB = {len(blocks) * 0.5:.1f} MiB)")
    print(f"AMI name: {ami_name} (arm64, uefi, ENA enabled, tag Project=os4)")

    if args.dry_run:
        for idx, b64, _ in blocks[:10]:
            print(f"  block {idx:4d} (offset {idx * 512:7d} KiB): sha256={b64}")
        if len(blocks) > 10:
            print(f"  ... ({len(blocks) - 10} more non-zero blocks)")
        print("Dry-run complete (no AWS calls made).")
        return

    sess = make_session(args.profile, args.region)
    ebs = sess.client("ebs")
    ec2 = sess.client("ec2")
    region = sess.region_name
    if not region:
        raise SystemExit("ERROR: specify --region or configure a default region in your AWS profile")

    print(f"Starting EBS snapshot in {region}...")
    snap = ebs.start_snapshot(
        VolumeSize=vol_gib,
        Description=f"OS 4.0 arm64 UEFI boot disk ({ami_name})",
        Tags=[
            {"Key": "Project", "Value": "os4"},
            {"Key": "Name", "Value": ami_name},
        ],
    )
    snap_id = snap["SnapshotId"]
    print(f"Snapshot started: {snap_id}")

    try:
        for n, (idx, b64, data) in enumerate(blocks, 1):
            ebs.put_snapshot_block(
                SnapshotId=snap_id,
                BlockIndex=idx,
                BlockData=data,
                DataLength=EBS_BLOCK_SIZE,
                Checksum=b64,
                ChecksumAlgorithm="SHA256",
            )
            if n % 10 == 0 or n == len(blocks):
                print(f"  uploaded {n}/{len(blocks)} blocks")

        ebs.complete_snapshot(
            SnapshotId=snap_id,
            ChangedBlocksCount=len(blocks),
        )
        print(f"Snapshot {snap_id} completed; waiting for EC2 to mark it available...")
    except Exception:
        print(f"Upload failed; deleting incomplete snapshot {snap_id}...", file=sys.stderr)
        try:
            ec2.delete_snapshot(SnapshotId=snap_id)
        except Exception:
            pass
        raise

    waiter = ec2.get_waiter("snapshot_completed")
    waiter.wait(SnapshotIds=[snap_id])

    print(f"Registering arm64 UEFI AMI {ami_name}...")
    resp = ec2.register_image(
        Name=ami_name,
        Description="OS 4.0 bare-metal Forth OS (AArch64 UEFI + ENA + NVMe)",
        Architecture="arm64",
        RootDeviceName="/dev/xvda",
        VirtualizationType="hvm",
        EnaSupport=True,
        BootMode="uefi",
        BlockDeviceMappings=[
            {
                "DeviceName": "/dev/xvda",
                "Ebs": {
                    "SnapshotId": snap_id,
                    "VolumeSize": vol_gib,
                    "VolumeType": "gp3",
                    "DeleteOnTermination": True,
                },
            }
        ],
        TagSpecifications=[
            {
                "ResourceType": "image",
                "Tags": [
                    {"Key": "Project", "Value": "os4"},
                    {"Key": "Name", "Value": ami_name},
                ],
            }
        ],
    )
    ami_id = resp["ImageId"]
    print(f"AMI registered: {ami_id} (snapshot {snap_id}, region {region})")


def cmd_launch(args) -> None:
    if not args.type.startswith("t4g."):
        raise SystemExit(f"ERROR: instance type {args.type!r} refused (DECISIONS.md #152: t4g.* only)")
    sess = make_session(args.profile, args.region)
    ec2 = sess.client("ec2")

    bdm = []
    if args.data_gb > 0:
        bdm.append(
            {
                "DeviceName": "/dev/xvdb",
                "Ebs": {
                    "VolumeSize": args.data_gb,
                    "VolumeType": "gp3",
                    "DeleteOnTermination": True,
                },
            }
        )

    params = {
        "ImageId": args.ami,
        "InstanceType": args.type,
        "MinCount": 1,
        "MaxCount": 1,
        "TagSpecifications": [
            {
                "ResourceType": "instance",
                "Tags": [
                    {"Key": "Project", "Value": "os4"},
                    {"Key": "Name", "Value": args.name},
                ],
            }
        ],
    }
    if bdm:
        params["BlockDeviceMappings"] = bdm
    if args.subnet:
        params["SubnetId"] = args.subnet
    if args.sg:
        params["SecurityGroupIds"] = [args.sg]

    resp = ec2.run_instances(**params)
    inst_id = resp["Instances"][0]["InstanceId"]
    print(f"Launched {args.type}: {inst_id} (waiting for running state...)")
    ec2.get_waiter("instance_running").wait(InstanceIds=[inst_id])
    info = ec2.describe_instances(InstanceIds=[inst_id])["Reservations"][0]["Instances"][0]
    print(f"Running: {inst_id}")
    print(f"  Private IP: {info.get('PrivateIpAddress', '-')}")
    print(f"  Public IP:  {info.get('PublicIpAddress', '-')}")
    print(f"  Console:    python3 tools/ec2-ami.py console --region {sess.region_name} {inst_id}")
    print(f"  Serial UI:  AWS Console -> EC2 -> {inst_id} -> Connect -> EC2 Serial Console")


def cmd_console(args) -> None:
    sess = make_session(args.profile, args.region)
    ec2 = sess.client("ec2")
    out = ec2.get_console_output(InstanceId=args.instance, Latest=True)
    text = out.get("Output", "")
    if not text:
        print("(no console output yet; wait ~15-30s after boot and retry)")
    else:
        print(text)


def cmd_cleanup(args) -> None:
    sess = make_session(args.profile, args.region)
    ec2 = sess.client("ec2")

    res = ec2.describe_instances(
        Filters=[
            {"Name": "tag:Project", "Values": ["os4"]},
            {"Name": "instance-state-name", "Values": ["pending", "running", "stopping", "stopped"]},
        ]
    )
    ids = [i["InstanceId"] for r in res["Reservations"] for i in r["Instances"]]
    if ids:
        print(f"Terminating Project=os4 instances: {', '.join(ids)}")
        ec2.terminate_instances(InstanceIds=ids)
    else:
        print("No active Project=os4 instances found.")

    if args.all_amis:
        imgs = ec2.describe_images(
            Owners=["self"],
            Filters=[{"Name": "tag:Project", "Values": ["os4"]}],
        )["Images"]
        for img in imgs:
            aid = img["ImageId"]
            print(f"Deregistering AMI {aid} ({img.get('Name', '')})")
            ec2.deregister_image(ImageId=aid)
            for bdm in img.get("BlockDeviceMappings", []):
                sid = bdm.get("Ebs", {}).get("SnapshotId")
                if sid:
                    print(f"  Deleting snapshot {sid}")
                    ec2.delete_snapshot(SnapshotId=sid)


def main() -> None:
    p = argparse.ArgumentParser(description="OS 4.0 AWS EC2 Graviton AMI & launch tool")
    sub = p.add_subparsers(dest="cmd", required=True)

    p_up = sub.add_parser("upload", help="Verify GPT image, upload EBS snapshot, register UEFI AMI")
    p_up.add_argument("image", help="Path to 1 GiB GPT raw disk image (e.g. build/ec2-disk.img)")
    p_up.add_argument("--dry-run", action="store_true", help="Verify GPT and scan blocks without AWS calls")
    p_up.add_argument("--profile", default=None, help="AWS CLI profile name")
    p_up.add_argument("--region", default=None, help="AWS region (e.g. eu-west-2, us-east-1)")
    p_up.add_argument("--name", default=None, help="AMI name (default: os4-ec2-arm64-<timestamp>)")
    p_up.set_defaults(func=cmd_upload)

    p_run = sub.add_parser("launch", help="Launch a t4g test instance tagged Project=os4")
    p_run.add_argument("--ami", required=True, help="AMI ID to launch")
    p_run.add_argument("--type", default="t4g.nano", help="Instance type (t4g.* only, default: t4g.nano)")
    p_run.add_argument("--name", default="os4-test", help="Instance Name tag")
    p_run.add_argument("--data-gb", type=int, default=1, help="Extra EBS data volume size in GiB (0 for none)")
    p_run.add_argument("--subnet", default=None, help="Optional VPC Subnet ID")
    p_run.add_argument("--sg", default=None, help="Optional Security Group ID")
    p_run.add_argument("--profile", default=None, help="AWS CLI profile name")
    p_run.add_argument("--region", default=None, help="AWS region")
    p_run.set_defaults(func=cmd_launch)

    p_con = sub.add_parser("console", help="Fetch latest serial console output")
    p_con.add_argument("instance", help="EC2 Instance ID (i-...)")
    p_con.add_argument("--profile", default=None, help="AWS CLI profile name")
    p_con.add_argument("--region", default=None, help="AWS region")
    p_con.set_defaults(func=cmd_console)

    p_cln = sub.add_parser("cleanup", help="Terminate Project=os4 instances (and optionally delete AMIs)")
    p_cln.add_argument("--all-amis", action="store_true", help="Also deregister Project=os4 AMIs and snapshots")
    p_cln.add_argument("--profile", default=None, help="AWS CLI profile name")
    p_cln.add_argument("--region", default=None, help="AWS region")
    p_cln.set_defaults(func=cmd_cleanup)

    args = p.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
