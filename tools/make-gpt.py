#!/usr/bin/env python3
"""Build a 1 GiB UEFI GPT raw disk image wrapping a FAT32 EFI System Partition.

AWS EC2 Graviton (arm64 UEFI) requires a GPT-partitioned root volume of at least
1 GiB with an EFI System Partition (GUID C12A7328-F81F-11D2-BA4B-00A0C93EC93B).
The output is written as a sparse raw image so only populated blocks take space.
"""

import struct
import sys
import uuid
import zlib

SECTOR_SIZE = 512
DEFAULT_DISK_MIB = 1024  # 1 GiB (minimum AWS EBS snapshot size)
ESP_START_LBA = 2048     # 1 MiB alignment
NUM_PART_ENTRIES = 128
PART_ENTRY_SIZE = 128
PART_ARRAY_BYTES = NUM_PART_ENTRIES * PART_ENTRY_SIZE  # 16384 = 32 sectors

ESP_TYPE_GUID = uuid.UUID("c12a7328-f81f-11d2-ba4b-00a0c93ec93b").bytes_le
DISK_GUID = uuid.UUID("4f533430-4543-3244-4953-4b3030303031").bytes_le
PART_GUID = uuid.UUID("4f533430-4553-5050-4152-543030303031").bytes_le


def make_protective_mbr(total_lbas: int) -> bytes:
    mbr = bytearray(SECTOR_SIZE)
    size_lba = min(total_lbas - 1, 0xFFFFFFFF)
    # Partition 0: Protective GPT entry (type 0xEE, starts at LBA 1)
    entry = struct.pack(
        "<BBBBBBBBII",
        0x00,        # boot indicator
        0x00, 0x02, 0x00,  # start CHS (LBA 1)
        0xEE,        # OS type: GPT Protective
        0xFF, 0xFF, 0xFF,  # end CHS
        1,           # starting LBA
        size_lba,    # size in LBA
    )
    mbr[446:462] = entry
    mbr[510] = 0x55
    mbr[511] = 0xAA
    return bytes(mbr)


def make_part_entries(esp_start_lba: int, esp_end_lba: int) -> bytes:
    entries = bytearray(PART_ARRAY_BYTES)
    name = "OS40ESP".encode("utf-16le").ljust(72, b"\x00")
    entry0 = struct.pack(
        "<16s16sQQQ72s",
        ESP_TYPE_GUID,
        PART_GUID,
        esp_start_lba,
        esp_end_lba,
        0,  # attributes
        name,
    )
    entries[0:PART_ENTRY_SIZE] = entry0
    return bytes(entries)


def make_gpt_header(
    my_lba: int,
    alt_lba: int,
    first_usable_lba: int,
    last_usable_lba: int,
    part_entry_lba: int,
    part_array_crc: int,
) -> bytes:
    hdr_no_crc = struct.pack(
        "<8sIIIIQQQQ16sQIII",
        b"EFI PART",
        0x00010000,         # revision 1.0
        92,                 # header size
        0,                  # CRC32 placeholder
        0,                  # reserved
        my_lba,
        alt_lba,
        first_usable_lba,
        last_usable_lba,
        DISK_GUID,
        part_entry_lba,
        NUM_PART_ENTRIES,
        PART_ENTRY_SIZE,
        part_array_crc,
    )
    crc = zlib.crc32(hdr_no_crc) & 0xFFFFFFFF
    hdr = hdr_no_crc[:16] + struct.pack("<I", crc) + hdr_no_crc[20:]
    return hdr.ljust(SECTOR_SIZE, b"\x00")


def build_gpt(esp_path: str, out_path: str, disk_mib: int = DEFAULT_DISK_MIB) -> None:
    with open(esp_path, "rb") as f:
        esp_data = f.read()

    if len(esp_data) == 0 or len(esp_data) % SECTOR_SIZE != 0:
        raise SystemExit(f"ESP image {esp_path} must be a non-empty multiple of {SECTOR_SIZE} bytes")

    esp_lbas = len(esp_data) // SECTOR_SIZE
    total_bytes = disk_mib * 1024 * 1024
    total_lbas = total_bytes // SECTOR_SIZE
    first_usable = 34
    last_usable = total_lbas - 34
    esp_end_lba = ESP_START_LBA + esp_lbas - 1

    if esp_end_lba > last_usable:
        raise SystemExit(f"ESP ({esp_lbas} LBAs) does not fit in {disk_mib} MiB disk")

    mbr = make_protective_mbr(total_lbas)
    entries = make_part_entries(ESP_START_LBA, esp_end_lba)
    entries_crc = zlib.crc32(entries) & 0xFFFFFFFF

    primary_hdr = make_gpt_header(1, total_lbas - 1, first_usable, last_usable, 2, entries_crc)
    backup_hdr = make_gpt_header(
        total_lbas - 1, 1, first_usable, last_usable, total_lbas - 33, entries_crc
    )

    with open(out_path, "wb") as f:
        f.truncate(total_bytes)
        # LBA 0: Protective MBR
        f.seek(0)
        f.write(mbr)
        # LBA 1: Primary GPT Header
        f.seek(1 * SECTOR_SIZE)
        f.write(primary_hdr)
        # LBA 2..33: Primary Partition Entries
        f.seek(2 * SECTOR_SIZE)
        f.write(entries)
        # LBA 2048..: FAT32 ESP
        f.seek(ESP_START_LBA * SECTOR_SIZE)
        f.write(esp_data)
        # Backup Partition Entries & Backup GPT Header
        f.seek((total_lbas - 33) * SECTOR_SIZE)
        f.write(entries)
        f.seek((total_lbas - 1) * SECTOR_SIZE)
        f.write(backup_hdr)


def main() -> None:
    if len(sys.argv) < 3 or len(sys.argv) > 4:
        print(f"Usage: {sys.argv[0]} <esp.img> <out-gpt.img> [disk-mib]", file=sys.stderr)
        sys.exit(2)
    esp_path = sys.argv[1]
    out_path = sys.argv[2]
    disk_mib = int(sys.argv[3]) if len(sys.argv) == 4 else DEFAULT_DISK_MIB
    build_gpt(esp_path, out_path, disk_mib)


if __name__ == "__main__":
    main()
