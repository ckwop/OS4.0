#!/usr/bin/env python3
"""Stage C verification: FIPS 180-4 SHA-512 + RFC 8032 Ed25519 (with OpenSSL 3.5.7 interop)."""
import hashlib
import os
import re
import subprocess
import sys
import tempfile


def run_forth(src: str) -> str:
    p = subprocess.run(
        ["qemu-aarch64", "build/forth-hosted"],
        input=(src + "\nbye\n").encode(),
        capture_output=True,
        timeout=60,
    )
    out = p.stdout.decode(errors="replace")
    if p.returncode != 0 or "Error" in out or "not found" in out or "underflow" in out or "exception:" in out or "watchdog" in out:
        print(out)
        print(p.stderr.decode(errors="replace"), file=sys.stderr)
        sys.exit(f"Forth failed (rc={p.returncode})")
    return out


def hex_create(name: str, data: bytes) -> str:
    lines = [f"create {name}"]
    for i in range(0, len(data), 16):
        lines.append("  " + " ".join(f"${b:02x} c," for b in data[i : i + 16]))
    return "\n".join(lines)


def extract_hex(out: str, label: str) -> bytes:
    prefix = f"{label}:"
    for line in out.splitlines():
        if prefix in line:
            hx = line.rsplit(prefix, 1)[1].strip().split()[0]
            if all(c in "0123456789abcdefABCDEF" for c in hx) and len(hx) >= 2:
                return bytes.fromhex(hx)
    print(out)
    sys.exit(f"Missing output label: {label}")


def main() -> None:
    # RFC 8032 §7.1 Test Vector 1 (empty message)
    tv1_sk = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
    tv1_pk = "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
    tv1_sig = (
        "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
        "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
    )

    # RFC 8032 §7.1 Test Vector 2 (1-byte message 0x72)
    tv2_sk = bytes.fromhex("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb")
    tv2_pk = "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"
    tv2_msg = bytes.fromhex("72")
    tv2_sig = (
        "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
        "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
    )

    with tempfile.TemporaryDirectory() as td:
        priv_pem = os.path.join(td, "ed_priv.pem")
        priv_der = os.path.join(td, "ed_priv.der")
        pub_pem = os.path.join(td, "ed_pub.pem")
        msg_bin = os.path.join(td, "msg.bin")
        sig_bin = os.path.join(td, "sig.bin")
        subprocess.run(["openssl", "genpkey", "-algorithm", "ED25519", "-out", priv_pem], check=True)
        subprocess.run(["openssl", "pkey", "-in", priv_pem, "-outform", "DER", "-out", priv_der], check=True)
        subprocess.run(["openssl", "pkey", "-in", priv_pem, "-pubout", "-out", pub_pem], check=True)
        ossl_seed = open(priv_der, "rb").read()[-32:]
        ossl_msg = b"Hello from OS 4.0 TLS 1.3 Ed25519!"
        open(msg_bin, "wb").write(ossl_msg)

        src = "\n".join([
            ": .h2  dup 4 rshift $f and dup 10 < if 48 + else 87 + then emit  $f and dup 10 < if 48 + else 87 + then emit ;",
            ": .hx  over + swap ?do i c@ .h2 loop ;",
            "create out64 64 allot",
            "create out32 32 allot",
            '." SHA512-ABC:" s" abc" out64 sha512 out64 64 .hx cr',
            hex_create("tv1-sk", tv1_sk),
            "tv1-sk out32 ed25519-pubkey",
            '." ED-TV1-PK:" out32 32 .hx cr',
            'tv1-sk s" " out64 ed25519-sign',
            '." ED-TV1-SIG:" out64 64 .hx cr',
            hex_create("tv2-sk", tv2_sk),
            hex_create("tv2-msg", tv2_msg),
            "tv2-sk out32 ed25519-pubkey",
            '." ED-TV2-PK:" out32 32 .hx cr',
            "tv2-sk tv2-msg 1 out64 ed25519-sign",
            '." ED-TV2-SIG:" out64 64 .hx cr',
            hex_create("ossl-sk", ossl_seed),
            hex_create("ossl-msg", ossl_msg),
            f"ossl-sk ossl-msg {len(ossl_msg)} out64 ed25519-sign",
            '." OSSL-SIG:" out64 64 .hx cr',
        ])

        out = run_forth(src)
        assert extract_hex(out, "SHA512-ABC").hex() == hashlib.sha512(b"abc").hexdigest()
        print("PASS: SHA-512 (FIPS 180-4)")
        assert extract_hex(out, "ED-TV1-PK").hex() == tv1_pk
        got = extract_hex(out, "ED-TV1-SIG").hex()
        assert got == tv1_sig, f"TV1 SIG mismatch:\n  got: {got}\n  exp: {tv1_sig}"
        print("PASS: Ed25519 Test Vector 1 (RFC 8032 §7.1)")
        assert extract_hex(out, "ED-TV2-PK").hex() == tv2_pk
        got2 = extract_hex(out, "ED-TV2-SIG").hex()
        assert got2 == tv2_sig, f"TV2 SIG mismatch:\n  got: {got2}\n  exp: {tv2_sig}"
        print("PASS: Ed25519 Test Vector 2 (RFC 8032 §7.1)")

        os4_sig = extract_hex(out, "OSSL-SIG")
        open(sig_bin, "wb").write(os4_sig)
        subprocess.run(
            ["openssl", "pkeyutl", "-verify", "-pubin", "-inkey", pub_pem, "-rawin", "-in", msg_bin, "-sigfile", sig_bin],
            check=True,
        )
        print("PASS: Ed25519 OpenSSL 3.5.7 cross-verification!")

        # ---- ML-DSA-65 OpenSSL 3.5.7 cross-verification ----
        md_priv_pem = os.path.join(td, "mldsa65.pem")
        md_pub_pem = os.path.join(td, "mldsa65-pub.pem")
        md_sig_bin = os.path.join(td, "mldsa65.sig")
        md_msg = b"Hello from OS 4.0 TLS 1.3 ML-DSA-65 post-quantum signature!"
        md_msg_bin = os.path.join(td, "mldsa65-msg.bin")
        open(md_msg_bin, "wb").write(md_msg)
        subprocess.run(["openssl", "genpkey", "-algorithm", "ML-DSA-65", "-out", md_priv_pem], check=True)
        subprocess.run(["openssl", "pkey", "-in", md_priv_pem, "-pubout", "-out", md_pub_pem], check=True)
        txt = subprocess.check_output(["openssl", "pkey", "-in", md_priv_pem, "-text", "-noout"]).decode()
        m = re.search(r"priv:\s*\n((?:\s+[0-9a-f:]+\n)+)", txt)
        assert m, f"Could not parse ML-DSA-65 priv from:\n{txt[:400]}"
        md_sk = bytes.fromhex(re.sub(r"[^0-9a-f]", "", m.group(1)))
        assert len(md_sk) == 4032, f"Expected 4032-byte ML-DSA-65 sk, got {len(md_sk)}"

        md_src = "\n".join([
            ": .h2  dup 4 rshift $f and dup 10 < if 48 + else 87 + then emit  $f and dup 10 < if 48 + else 87 + then emit ;",
            ": .hx  over + swap ?do i c@ .h2 loop ;",
            "create mdsig 3309 allot",
            hex_create("mdsk", md_sk),
            hex_create("mdmsg", md_msg),
            f"mdsk mdmsg {len(md_msg)} mdsig mldsa65-sign",
            '." MLDSA-SIG:" mdsig 3309 .hx cr',
        ])
        md_out = run_forth(md_src)
        os4_md_sig = extract_hex(md_out, "MLDSA-SIG")
        assert len(os4_md_sig) == 3309
        open(md_sig_bin, "wb").write(os4_md_sig)
        subprocess.run(
            ["openssl", "pkeyutl", "-verify", "-pubin", "-inkey", md_pub_pem, "-rawin", "-in", md_msg_bin, "-sigfile", md_sig_bin],
            check=True,
        )
        print("PASS: ML-DSA-65 OpenSSL 3.5.7 cross-verification!")
        print("ALL STAGE C (Ed25519 + ML-DSA-65) TESTS PASSED!")


if __name__ == "__main__":
    main()
