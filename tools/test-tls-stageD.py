#!/usr/bin/env python3
"""End-to-end Stage D test: Live TLS 1.3 handshakes between OpenSSL 3.5.7 s_client
and bare-metal OS 4.0 running on QEMU virt (AArch64):
  1. X25519MLKEM768 (0x11EC, post-quantum hybrid) + Ed25519 cert + ChaCha20-Poly1305
  2. X25519         (0x001D, classical fallback)  + Ed25519 cert + ChaCha20-Poly1305
  3. X25519MLKEM768 (0x11EC, post-quantum hybrid) + ML-DSA-65 (0x0905) cert (100% PQ!)
"""
import os
import re
import select
import socket
import subprocess
import sys
import tempfile
import time

UEFI_FIRMWARE = "/usr/share/AAVMF/AAVMF_CODE.fd"


def gen_ed25519_cert(td):
    key_pem = os.path.join(td, "ed_key.pem")
    key_der = os.path.join(td, "ed_key.der")
    cert_der = os.path.join(td, "ed_cert.der")
    subprocess.run(["openssl", "genpkey", "-algorithm", "ED25519", "-out", key_pem], check=True)
    subprocess.run(["openssl", "pkey", "-in", key_pem, "-outform", "DER", "-out", key_der], check=True)
    subprocess.run(
        ["openssl", "req", "-new", "-x509", "-key", key_pem, "-subj", "/CN=os4-ed25519",
         "-days", "1", "-outform", "DER", "-out", cert_der],
        check=True,
    )
    seed = open(key_der, "rb").read()[-32:]
    cert = open(cert_der, "rb").read()
    return seed, cert


def gen_mldsa65_cert(td):
    key_pem = os.path.join(td, "md_key.pem")
    cert_der = os.path.join(td, "md_cert.der")
    subprocess.run(["openssl", "genpkey", "-algorithm", "ML-DSA-65", "-out", key_pem], check=True)
    subprocess.run(
        ["openssl", "req", "-new", "-x509", "-key", key_pem, "-subj", "/CN=os4-mldsa65",
         "-days", "1", "-outform", "DER", "-out", cert_der],
        check=True,
    )
    txt = subprocess.check_output(["openssl", "pkey", "-in", key_pem, "-text", "-noout"]).decode()
    m = re.search(r"priv:\s*\n((?:\s+[0-9a-f:]+\n)+)", txt)
    assert m, "Failed to parse ML-DSA-65 priv"
    sk = bytes.fromhex(re.sub(r"[^0-9a-f]", "", m.group(1)))
    assert len(sk) == 4032
    cert = open(cert_der, "rb").read()
    return sk, cert


def hex_load_forth(name, data: bytes) -> str:
    lines = [f"create {name} {len(data)} allot  {name} hp !"]
    h = data.hex()
    # 64 hex chars (32 bytes) per line -> well under 256B Forth TIB
    for i in range(0, len(h), 64):
        lines.append(f's" {h[i:i+64]}" h-load')
    return "\n".join(lines)


def send_and_wait(proc, line, marker, timeout=30.0):
    if line is not None:
        proc.stdin.write((line + "\n").encode())
        proc.stdin.flush()
    buf = b""
    deadline = time.time() + timeout
    while time.time() < deadline:
        r, _, _ = select.select([proc.stdout], [], [], 0.2)
        if r:
            chunk = os.read(proc.stdout.fileno(), 4096)
            if not chunk:
                break
            buf += chunk
            if marker.encode() in buf:
                return buf.decode(errors="replace")
    raise RuntimeError(f"Timeout waiting for {marker!r}. Output so far:\n{buf.decode(errors='replace')[-2000:]}")


def run_s_client(groups, msg, port=4443, timeout=30):
    cmd = [
        "openssl", "s_client",
        "-connect", f"127.0.0.1:{port}",
        "-tls1_3",
        "-groups", groups,
        "-ciphersuites", "TLS_CHACHA20_POLY1305_SHA256",
        "-ign_eof",
    ]
    try:
        p = subprocess.run(
            cmd,
            input=(msg + "\n").encode(),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=timeout,
        )
        return p.stdout.decode(errors="replace")
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"").decode(errors="replace")
        raise RuntimeError(f"s_client timed out after {timeout}s. Partial output:\n{out}")


def main():
    port = 4443
    with tempfile.TemporaryDirectory() as td:
        ed_seed, ed_cert = gen_ed25519_cert(td)
        md_sk, md_cert = gen_mldsa65_cert(td)
        data_img = os.path.join(td, "data.img")
        app_img = os.path.join(td, "app.img")
        open(data_img, "wb").truncate(4 * 1024 * 1024)
        open(app_img, "wb").truncate(1 * 1024 * 1024)

        qemu_cmd = [
            "qemu-system-aarch64", "-machine", "virt,gic-version=2", "-cpu", "cortex-a72",
            "-m", "1G", "-nographic",
            "-bios", UEFI_FIRMWARE,
            "-drive", "file=build/boot.img,format=raw,if=virtio,readonly=on",
            "-drive", f"file={data_img},format=raw,if=none,id=data,cache=writeback",
            "-device", "virtio-blk-device,drive=data", "-global", "virtio-mmio.force-legacy=false",
            "-drive", f"file={app_img},format=raw,if=none,id=app,readonly=on",
            "-device", "virtio-blk-device,drive=app",
            "-netdev", f"user,id=net,hostfwd=tcp::{port}-:{port}",
            "-device", "virtio-net-device,netdev=net",
            "-device", "virtio-rng-device",
        ]
        proc = subprocess.Popen(
            qemu_cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        )
        try:
            print("Booting OS 4.0 bare-metal under QEMU...")
            send_and_wait(proc, None, "OS 4.0", timeout=45.0)
            # Wait for DHCP IP assignment
            send_and_wait(proc, "begin my-ip @ 0= while 100 ms repeat .net cr .\" NET-READY\" cr", "NET-READY", timeout=20.0)

            # Define compact hex loader & echo server on OS 4.0
            setup_lines = [
                "variable hp",
                ": hn  ( c -- n )  dup 58 < if 48 - else 87 - then ;",
                ": h-load  ( addr len -- )  0 ?do dup i + c@ hn 4 lshift over i 1 + + c@ hn or hp @ c! 1 hp +! 2 +loop drop ;",
                hex_load_forth("ed-seed", ed_seed),
                hex_load_forth("ed-cert", ed_cert),
                hex_load_forth("md-sk", md_sk),
                hex_load_forth("md-cert", md_cert),
                "create ebuf 512 allot",
                "create cbuf0 256 allot  create cbuf1 256 allot",
                ": serve-buf  ( conn buf -- )  swap dup tls-accept if  drop  dup 256 tls-recv dup 0> if  s\" ECHO: \" tls-send  tls-send  else 2drop then  tls-close  else  nip close-connection  then ;",
                ": serve-c0  ( conn -- )  cbuf0 serve-buf ;",
                ": serve-c1  ( conn -- )  cbuf1 serve-buf ;",
                ": serve-one  ( -- )  4443 accept-connection dup tls-accept if  drop  ebuf 512 tls-recv dup 0> if  s\" ECHO: \" tls-send  ebuf swap tls-send  else drop then  tls-close  else  close-connection  then ;",
                ": serve-conc  ( -- )  4443 accept-connection ['] serve-c0 spawn drop  4443 accept-connection ['] serve-c1 spawn drop ;",
                ": serve-hostile  ( -- )  5 0 do serve-one loop  .\" ACTIVE:\" tls-active . cr  serve-one ;",
                f"4443 listen",
                f"ed-seed ed-cert {len(ed_cert)} tls-set-ed25519",
                ': run-tls-tests  serve-one  serve-one  md-sk md-cert ' + str(len(md_cert)) + ' tls-set-mldsa65  serve-one  ed-seed ed-cert ' + str(len(ed_cert)) + ' tls-set-ed25519  serve-conc  serve-hostile  ." TLS-TESTS-DONE" cr ;',
                'task tls-task',
                "' run-tls-tests tls-task start",
                '." SERVER-READY" cr',
            ]
            for block in setup_lines:
                for line in block.splitlines():
                    proc.stdin.write((line + "\n").encode())
                    proc.stdin.flush()
                    time.sleep(0.01)
            send_and_wait(proc, None, "SERVER-READY", timeout=30.0)
            print("OS 4.0 TLS 1.3 server listening on 127.0.0.1:4443!")

            # ---- Test 1: X25519MLKEM768 + Ed25519 ----
            print("Test 1: OpenSSL s_client -tls1_3 -groups X25519MLKEM768 (Ed25519 cert)...")
            out1 = run_s_client("X25519MLKEM768", "Hello PQ Hybrid TLS 1.3!", port)
            assert "TLSv1.3" in out1, f"Test 1 no TLSv1.3:\n{out1}"
            assert "TLS_CHACHA20_POLY1305_SHA256" in out1, f"Test 1 wrong cipher:\n{out1}"
            assert "X25519MLKEM768" in out1, f"Test 1 no X25519MLKEM768:\n{out1}"
            assert "ECHO: Hello PQ Hybrid TLS 1.3!" in out1, f"Test 1 missing echo:\n{out1}"
            print("PASS Test 1: X25519MLKEM768 + Ed25519 + ChaCha20-Poly1305!")

            # ---- Test 2: X25519 classical fallback + Ed25519 ----
            print("Test 2: OpenSSL s_client -tls1_3 -groups X25519 (Ed25519 cert)...")
            out2 = run_s_client("X25519", "Hello Classical X25519 TLS 1.3!", port)
            assert "TLSv1.3" in out2, f"Test 2 no TLSv1.3:\n{out2}"
            assert "X25519" in out2, f"Test 2 no X25519:\n{out2}"
            assert "ECHO: Hello Classical X25519 TLS 1.3!" in out2, f"Test 2 missing echo:\n{out2}"
            print("PASS Test 2: X25519 classical fallback + Ed25519!")

            # ---- Test 3: X25519MLKEM768 + ML-DSA-65 (100% Post-Quantum!) ----
            print("Test 3: OpenSSL s_client -tls1_3 -groups X25519MLKEM768 (ML-DSA-65 cert, 100% PQ!)...")
            out3 = run_s_client("X25519MLKEM768", "Hello 100% Post-Quantum TLS 1.3!", port)
            assert "TLSv1.3" in out3, f"Test 3 no TLSv1.3:\n{out3}"
            assert "X25519MLKEM768" in out3, f"Test 3 no X25519MLKEM768:\n{out3}"
            assert "ML-DSA-65" in out3 or "mldsa65" in out3.lower(), f"Test 3 no ML-DSA-65:\n{out3}"
            assert "ECHO: Hello 100% Post-Quantum TLS 1.3!" in out3, f"Test 3 missing echo:\n{out3}"
            print("PASS Test 3: X25519MLKEM768 + ML-DSA-65 (100% End-to-End Post-Quantum TLS 1.3!)")

            # ---- Test 4: Two concurrent TLS 1.3 clients simultaneously ----
            print("Test 4: Two concurrent OpenSSL s_client connections simultaneously...")
            cmd_c = [
                "openssl", "s_client", "-connect", f"127.0.0.1:{port}",
                "-tls1_3", "-groups", "X25519MLKEM768",
                "-ciphersuites", "TLS_CHACHA20_POLY1305_SHA256", "-ign_eof",
            ]
            p1 = subprocess.Popen(cmd_c, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            p2 = subprocess.Popen(cmd_c, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            # Send to p2 first, then p1, while both sessions are simultaneously open
            o2, _ = p2.communicate(b"Concurrent Client B\n", timeout=30)
            o1, _ = p1.communicate(b"Concurrent Client A\n", timeout=30)
            s1, s2 = o1.decode(errors="replace"), o2.decode(errors="replace")
            assert "ECHO: Concurrent Client A" in s1, f"Test 4 Client A failed:\n{s1}"
            assert "ECHO: Concurrent Client B" in s2, f"Test 4 Client B failed:\n{s2}"
            print("PASS Test 4: Concurrent multi-client TLS 1.3 (zero cross-session interference)!")

            # ---- Test 5: Hostile / malformed TLS inputs + zero slot-leak check ----
            print("Test 5: Hostile malformed TLS payloads + zero pool-slot leak check...")
            hostile_payloads = [
                b"\x16\x03\x01",                                  # 1. truncated 3B record header
                b"GET / HTTP/1.1\r\n\r\n",                        # 2. plaintext HTTP garbage
                b"\x16\x03\x01\x7f\xff" + b"\x00" * 16,           # 3. oversize record len > 16640
                b"\x16\x03\x01\x00\x05\x02\x00\x00\x01\x00",      # 4. wrong handshake type (ServerHello)
            ]
            for payload in hostile_payloads:
                with socket.create_connection(("127.0.0.1", port), timeout=10) as sock:
                    sock.sendall(payload)
                    sock.shutdown(socket.SHUT_WR)
                    sock.recv(1024)
            # 5. Unsupported cipher suite (TLS_AES_128_GCM_SHA256 only)
            p_bad = subprocess.run(
                ["openssl", "s_client", "-connect", f"127.0.0.1:{port}",
                 "-tls1_3", "-ciphersuites", "TLS_AES_128_GCM_SHA256"],
                input=b"", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=15,
            )
            assert "ECHO:" not in p_bad.stdout.decode(errors="replace")
            # Confirm zero leaked TLS pool slots and server still serves a clean PQ handshake!
            active_out = send_and_wait(proc, None, "ACTIVE:0", timeout=15.0)
            assert "ACTIVE:0" in active_out
            out5 = run_s_client("X25519MLKEM768", "Healthy after hostile inputs!", port)
            assert "ECHO: Healthy after hostile inputs!" in out5, f"Test 5 recovery failed:\n{out5}"
            print("PASS Test 5: All 5 hostile inputs rejected cleanly, 0 leaked slots, healthy recovery!")

            send_and_wait(proc, None, "TLS-TESTS-DONE", timeout=15.0)
            print("\nALL STAGE D END-TO-END TLS 1.3 TESTS PASSED!")
        finally:
            try:
                r, _, _ = select.select([proc.stdout], [], [], 0.2)
                if r:
                    print("QEMU tail:", os.read(proc.stdout.fileno(), 8192).decode(errors="replace"))
            except Exception:
                pass
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()


if __name__ == "__main__":
    main()
