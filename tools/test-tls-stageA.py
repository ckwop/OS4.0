#!/usr/bin/env python3
"""Stage A verification: FIPS 202 Keccak, RFC 8439 ChaCha20-Poly1305, RFC 5869 HKDF."""
import hashlib
import subprocess
import sys


def run_forth(src: str) -> str:
    p = subprocess.run(
        ["qemu-aarch64", "build/forth-hosted"],
        input=(src + "\nbye\n").encode(),
        capture_output=True,
        timeout=30,
    )
    out = p.stdout.decode(errors="replace")
    if p.returncode != 0 or "Error" in out or "not found" in out or "underflow" in out:
        print(out)
        print(p.stderr.decode(errors="replace"), file=sys.stderr)
        sys.exit(f"Forth failed (rc={p.returncode})")
    return out


def hex_to_forth_create(name: str, data: bytes) -> str:
    lines = [f"create {name}"]
    for i in range(0, len(data), 16):
        lines.append("  " + " ".join(f"${b:02x} c," for b in data[i : i + 16]))
    return "\n".join(lines)


def main() -> None:
    # RFC 8439 §2.8.2 AEAD test vector
    aead_key = bytes.fromhex(
        "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
    )
    aead_nonce = bytes.fromhex("070000004041424344454647")
    aead_aad = bytes.fromhex("50515253c0c1c2c3c4c5c6c7")
    aead_pt = (
        b"Ladies and Gentlemen of the class of '99: "
        b"If I could offer you only one tip for the future, sunscreen would be it."
    )
    aead_exp_ct = bytes.fromhex(
        "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6"
        "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36"
        "92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc"
        "3ff4def08e4b7a9de576d26586cec64b6116"
    )
    aead_exp_tag = bytes.fromhex("1ae10b594f09e26a7e902ecbd0600691")

    # RFC 5869 Appendix A.1 HKDF-SHA-256 test vector
    hk_ikm = bytes.fromhex("0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b")
    hk_salt = bytes.fromhex("000102030405060708090a0b0c")
    hk_info = bytes.fromhex("f0f1f2f3f4f5f6f7f8f9")
    hk_exp_prk = "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
    hk_exp_okm = (
        "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf"
        "34007208d5b887185865"
    )

    msg200 = bytes(range(200))

    src = "\n".join([
        ": .h2  dup 4 rshift $f and dup 10 < if 48 + else 87 + then emit  $f and dup 10 < if 48 + else 87 + then emit ;",
        ": .hx  over + swap ?do i c@ .h2 loop ;",
        "create out64 64 allot",
        hex_to_forth_create("t-msg200", msg200),
        '." SHA3-256-EMPTY:" s" " out64 sha3-256 out64 32 .hx cr',
        '." SHA3-256-ABC:" s" abc" out64 sha3-256 out64 32 .hx cr',
        '." SHA3-256-200:" t-msg200 200 out64 sha3-256 out64 32 .hx cr',
        '." SHA3-512-ABC:" s" abc" out64 sha3-512 out64 64 .hx cr',
        '." SHAKE128-ABC:" s" abc" out64 64 shake128 out64 64 .hx cr',
        '." SHAKE256-ABC:" s" abc" out64 64 shake256 out64 64 .hx cr',
        hex_to_forth_create("t-key", aead_key),
        hex_to_forth_create("t-nonce", aead_nonce),
        hex_to_forth_create("t-aad", aead_aad),
        hex_to_forth_create("t-pt", aead_pt),
        f"create t-ct {len(aead_pt)} allot",
        f"create t-dec {len(aead_pt)} allot",
        "create t-tag 16 allot",
        f"t-key t-nonce t-aad {len(aead_aad)} t-pt t-ct {len(aead_pt)} t-tag aead-encrypt",
        f'." AEAD-CT:" t-ct {len(aead_pt)} .hx cr',
        '." AEAD-TAG:" t-tag 16 .hx cr',
        f'." AEAD-DEC-OK:" t-key t-nonce t-aad {len(aead_aad)} t-ct t-dec {len(aead_pt)} t-tag aead-decrypt . cr',
        f'." AEAD-DEC-PT:" t-dec {len(aead_pt)} .hx cr',
        "t-tag c@ 1 xor t-tag c!",
        f'." AEAD-TAMPER:" t-key t-nonce t-aad {len(aead_aad)} t-ct t-dec {len(aead_pt)} t-tag aead-decrypt . cr',
        hex_to_forth_create("t-ikm", hk_ikm),
        hex_to_forth_create("t-salt", hk_salt),
        hex_to_forth_create("t-info", hk_info),
        "create t-prk 32 allot",
        "create t-okm 42 allot",
        f"t-salt {len(hk_salt)} t-ikm {len(hk_ikm)} t-prk hkdf-extract",
        '." HKDF-PRK:" t-prk 32 .hx cr',
        f"t-prk t-info {len(hk_info)} t-okm 42 hkdf-expand",
        '." HKDF-OKM:" t-okm 42 .hx cr',
    ])

    out = run_forth(src)
    checks = [
        ("SHA3-256-EMPTY", hashlib.sha3_256(b"").hexdigest()),
        ("SHA3-256-ABC", hashlib.sha3_256(b"abc").hexdigest()),
        ("SHA3-256-200", hashlib.sha3_256(msg200).hexdigest()),
        ("SHA3-512-ABC", hashlib.sha3_512(b"abc").hexdigest()),
        ("SHAKE128-ABC", hashlib.shake_128(b"abc").hexdigest(64)),
        ("SHAKE256-ABC", hashlib.shake_256(b"abc").hexdigest(64)),
        ("AEAD-CT", aead_exp_ct.hex()),
        ("AEAD-TAG", aead_exp_tag.hex()),
        ("AEAD-DEC-OK", "-1 "),
        ("AEAD-DEC-PT", aead_pt.hex()),
        ("AEAD-TAMPER", "0 "),
        ("HKDF-PRK", hk_exp_prk),
        ("HKDF-OKM", hk_exp_okm),
    ]
    for label, expected in checks:
        needle = f"{label}:{expected}"
        if needle not in out:
            print(out)
            sys.exit(f"FAIL: {label}\n  expected: {expected}")
        print(f"PASS: {label}")
    print("ALL STAGE A TESTS PASSED!")


if __name__ == "__main__":
    main()
