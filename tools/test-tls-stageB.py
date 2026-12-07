#!/usr/bin/env python3
"""Stage B verification: RFC 7748 X25519 + FIPS 203 ML-KEM-768 (including OpenSSL 3.5 interop)."""
import os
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
    # 1. RFC 7748 §5.2 & §6.1 X25519 test vectors
    x_k1 = bytes.fromhex("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4")
    x_u1 = bytes.fromhex("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c")
    x_e1 = "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"

    alice_sk = bytes.fromhex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a")
    alice_pk = "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
    bob_sk   = bytes.fromhex("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb")
    bob_pk   = "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
    dh_ss    = "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"

    # 2. Generate a real ML-KEM-768 keypair in OpenSSL 3.5.7 for cross-interop!
    with tempfile.TemporaryDirectory() as td:
        priv_pem = os.path.join(td, "mlkem_priv.pem")
        pub_der = os.path.join(td, "mlkem_pub.der")
        ct_bin = os.path.join(td, "ct.bin")
        ss_bin = os.path.join(td, "ss.bin")
        subprocess.run(["openssl", "genpkey", "-algorithm", "ML-KEM-768", "-out", priv_pem], check=True)
        subprocess.run(["openssl", "pkey", "-in", priv_pem, "-pubout", "-outform", "DER", "-out", pub_der], check=True)
        der = open(pub_der, "rb").read()
        # SubjectPublicKeyInfo for ML-KEM-768 ends with the raw 1184-byte encapsulation key
        assert len(der) >= 1184, f"unexpected DER len {len(der)}"
        ossl_ek = der[-1184:]

        d_seed = bytes(range(32))
        z_seed = bytes(range(32, 64))
        m_seed = bytes(range(64, 96))

        src = "\n".join([
            ": .h2  dup 4 rshift $f and dup 10 < if 48 + else 87 + then emit  $f and dup 10 < if 48 + else 87 + then emit ;",
            ": .hx  over + swap ?do i c@ .h2 loop ;",
            "create out32 32 allot",
            "create out32b 32 allot",
            hex_create("xk1", x_k1),
            hex_create("xu1", x_u1),
            "xk1 xu1 out32 x25519",
            '." X25519-V1:" out32 32 .hx cr',
            hex_create("ask", alice_sk),
            hex_create("bsk", bob_sk),
            "ask out32 x25519-base",
            '." X25519-APK:" out32 32 .hx cr',
            "bsk out32b x25519-base",
            '." X25519-BPK:" out32b 32 .hx cr',
            "ask out32b out32 x25519",
            '." X25519-DH:" out32 32 .hx cr',
            # ML-KEM-768 self round-trip + tamper rejection
            hex_create("mk-d", d_seed),
            hex_create("mk-z", z_seed),
            hex_create("mk-m", m_seed),
            "create t-ek 1184 allot",
            "create t-dk 2400 allot",
            "create t-ct 1088 allot",
            "create t-ss1 32 allot",
            "create t-ss2 32 allot",
            "create t-ss3 32 allot",
            "mk-d mk-z t-ek t-dk mlkem-keygen-derand",
            '." MLKEM-ENC-OK:" t-ek mk-m t-ct t-ss1 mlkem-encaps-derand . cr',
            "t-dk t-ct t-ss2 mlkem-decaps",
            '." MLKEM-RT-DIFF:" t-ss1 t-ss2 32 bytes-differ . cr',
            "t-ct c@ 1 xor t-ct c!",
            "t-dk t-ct t-ss3 mlkem-decaps",
            '." MLKEM-BAD-DIFF:" t-ss1 t-ss3 32 bytes-differ 0<> . cr',
            # OpenSSL 3.5.7 cross-interop: OS 4.0 encapsulates to OpenSSL's ek!
            hex_create("ossl-ek", ossl_ek),
            '." OSSL-ENC-OK:" ossl-ek mk-m t-ct t-ss1 mlkem-encaps-derand . cr',
            '." OSSL-CT:" t-ct 1088 .hx cr',
            '." OSSL-SS:" t-ss1 32 .hx cr',
        ])

        out = run_forth(src)
        assert extract_hex(out, "X25519-V1").hex() == x_e1, "X25519 V1 mismatch"
        print("PASS: X25519-V1 (RFC 7748)")
        assert extract_hex(out, "X25519-APK").hex() == alice_pk, "X25519 Alice PK mismatch"
        assert extract_hex(out, "X25519-BPK").hex() == bob_pk, "X25519 Bob PK mismatch"
        assert extract_hex(out, "X25519-DH").hex() == dh_ss, "X25519 DH mismatch"
        print("PASS: X25519 Alice/Bob DH (RFC 7748 §6.1)")

        assert "MLKEM-ENC-OK:-1 " in out
        assert "MLKEM-RT-DIFF:0 " in out
        print("PASS: ML-KEM-768 KeyGen -> Encaps -> Decaps round-trip")
        assert "MLKEM-BAD-DIFF:-1 " in out
        print("PASS: ML-KEM-768 implicit rejection on tampered ciphertext")

        assert "OSSL-ENC-OK:-1 " in out
        os4_ct = extract_hex(out, "OSSL-CT")
        os4_ss = extract_hex(out, "OSSL-SS")
        open(ct_bin, "wb").write(os4_ct)
        subprocess.run(
            ["openssl", "pkeyutl", "-decap", "-inkey", priv_pem, "-in", ct_bin, "-secret", ss_bin],
            check=True,
        )
        ossl_ss = open(ss_bin, "rb").read()
        if ossl_ss != os4_ss:
            sys.exit(f"FAIL: OpenSSL 3.5 ML-KEM-768 interop mismatch!\n  OS4:  {os4_ss.hex()}\n  OSSL: {ossl_ss.hex()}")
        print(f"PASS: ML-KEM-768 OpenSSL 3.5.7 cross-interop! (ss={ossl_ss.hex()[:16]}...)")
        print("ALL STAGE B TESTS PASSED!")


if __name__ == "__main__":
    main()
