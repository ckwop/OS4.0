import OS4.Crypto

/-!
# V12: Hybrid Post-Quantum TLS 1.3 Cryptography KATs & Algebraic Invariants

Pure structurally-recursive Lean 4 specifications and kernel-checked (`decide`,
zero `sorry`, zero `native_decide`) Known-Answer Test (KAT) proofs for the
TLS 1.3 cryptographic primitives in `forth/tls/`:

1. **Keccak-f[1600] & SHA3-256 (FIPS 202)** (`forth/tls/keccak.fs`):
   - `sha3_256_empty` and `sha3_256_abc` verified against official NIST FIPS 202 vectors.
2. **ChaCha20 & Poly1305 (RFC 8439)** (`forth/tls/chacha.fs`):
   - `chacha20_block_rfc8439` verified against RFC 8439 §2.3.2.
   - `poly1305_rfc8439` verified against RFC 8439 §2.5.2.
3. **HKDF-SHA-256 (RFC 5869)** (`forth/tls/chacha.fs`):
   - `hkdf_rfc5869_a1_prk` and `hkdf_rfc5869_a1_okm` verified against RFC 5869 Appendix A.1.
4. **Post-Quantum NTT & Curve25519 Algebraic Invariants** (`forth/tls/mlkem.fs`, `mldsa.fs`, `x25519.fs`):
   - ML-KEM-768 (FIPS 203): `17^128 ≡ -1 (mod 3329)` and `128 * 3303 ≡ 1 (mod 3329)`.
   - ML-DSA-65 (FIPS 204): `1753^256 ≡ -1 (mod 8380417)` and `256 * 8347681 ≡ 1 (mod 8380417)`.
   - Curve25519 (X25519/Ed25519): `2^255 ≡ 19 (mod 2^255 - 19)`.
-/

namespace OS4.TlsCrypto

set_option maxRecDepth 4000

-- ============================================================================
-- 1. Keccak-f[1600] & SHA3-256 (FIPS 202)
-- ============================================================================

def rotl64 (x : BitVec 64) (n : Nat) : BitVec 64 :=
  if n == 0 then x else (x <<< n) ||| (x >>> (64 - n))

def keccakRC : List (BitVec 64) := [
  0x0000000000000001#64, 0x0000000000008082#64, 0x800000000000808a#64, 0x8000000080008000#64,
  0x000000000000808b#64, 0x0000000080000001#64, 0x8000000080008081#64, 0x8000000000008009#64,
  0x000000000000008a#64, 0x0000000000000088#64, 0x0000000080008009#64, 0x000000008000000a#64,
  0x000000008000808b#64, 0x800000000000008b#64, 0x8000000000008089#64, 0x8000000000008003#64,
  0x8000000000008002#64, 0x8000000000000080#64, 0x000000000000800a#64, 0x800000008000000a#64,
  0x8000000080008081#64, 0x8000000000008080#64, 0x0000000080000001#64, 0x8000000080008008#64
]

def keccakRotPi : List (Nat × Nat) := [
  (10,  1), ( 7,  3), (11,  6), (17, 10), (18, 15), ( 3, 21),
  ( 5, 28), (16, 36), ( 8, 45), (21, 55), (24,  2), ( 4, 14),
  (15, 27), (23, 41), (19, 56), (13,  8), (12, 25), ( 2, 43),
  (20, 62), (14, 18), (22, 39), ( 9, 61), ( 6, 20), ( 1, 44)
]

def get64 (s : List (BitVec 64)) (i : Nat) : BitVec 64 := s.getD i 0#64

def keccakTheta (s : List (BitVec 64)) : List (BitVec 64) :=
  let c (x : Nat) := get64 s x ^^^ get64 s (x + 5) ^^^ get64 s (x + 10) ^^^
                     get64 s (x + 15) ^^^ get64 s (x + 20)
  let d (x : Nat) := c ((x + 4) % 5) ^^^ rotl64 (c ((x + 1) % 5)) 1
  (List.range 25).map fun i => get64 s i ^^^ d (i % 5)

def keccakRhoPiAux (s : List (BitVec 64)) (t : BitVec 64) : List (Nat × Nat) → List (BitVec 64)
  | [] => s
  | (j, r) :: rest =>
    let tmp := get64 s j
    keccakRhoPiAux (s.set j (rotl64 t r)) tmp rest

def keccakChi (s : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun i =>
    let row := (i / 5) * 5
    let x := i % 5
    get64 s i ^^^ ((~~~ get64 s (row + (x + 1) % 5)) &&& get64 s (row + (x + 2) % 5))

def keccakRound (s : List (BitVec 64)) (rc : BitVec 64) : List (BitVec 64) :=
  let s1 := keccakTheta s
  let s2 := keccakRhoPiAux s1 (get64 s1 1) keccakRotPi
  let s3 := keccakChi s2
  s3.set 0 (get64 s3 0 ^^^ rc)

def keccakF1600 (s : List (BitVec 64)) : List (BitVec 64) :=
  keccakRC.foldl keccakRound s

def xorByteIntoState (s : List (BitVec 64)) (pos : Nat) (b : BitVec 8) : List (BitVec 64) :=
  let lane := pos / 8
  let shift := (pos % 8) * 8
  s.set lane (get64 s lane ^^^ (BitVec.zeroExtend 64 b <<< shift))

def absorbBytes (rate : Nat) : List (BitVec 64) → Nat → List (BitVec 8) → List (BitVec 64) × Nat
  | st, pos, [] => (st, pos)
  | st, pos, b :: rest =>
    let st' := xorByteIntoState st pos b
    let pos' := pos + 1
    if pos' == rate then absorbBytes rate (keccakF1600 st') 0 rest
    else absorbBytes rate st' pos' rest

def sha3_256Spec (msg : List (BitVec 8)) : List (BitVec 8) :=
  let rate := 136
  let (st, pos) := absorbBytes rate (List.replicate 25 0#64) 0 msg
  let st1 := xorByteIntoState st pos 0x06#8
  let st2 := xorByteIntoState st1 (rate - 1) 0x80#8
  let st3 := keccakF1600 st2
  (List.range 32).map fun i =>
    BitVec.truncate 8 (get64 st3 (i / 8) >>> ((i % 8) * 8))

/-- Official NIST FIPS 202 SHA3-256("") test vector. -/
theorem sha3_256_empty :
    sha3_256Spec [] =
      [0xa7#8, 0xff#8, 0xc6#8, 0xf8#8, 0xbf#8, 0x1e#8, 0xd7#8, 0x66#8,
       0x51#8, 0xc1#8, 0x47#8, 0x56#8, 0xa0#8, 0x61#8, 0xd6#8, 0x62#8,
       0xf5#8, 0x80#8, 0xff#8, 0x4d#8, 0xe4#8, 0x3b#8, 0x49#8, 0xfa#8,
       0x82#8, 0xd8#8, 0x0a#8, 0x4b#8, 0x80#8, 0xf8#8, 0x43#8, 0x4a#8] := by decide

/-- Official NIST FIPS 202 SHA3-256("abc") test vector. -/
theorem sha3_256_abc :
    sha3_256Spec [0x61#8, 0x62#8, 0x63#8] =
      [0x3a#8, 0x98#8, 0x5d#8, 0xa7#8, 0x4f#8, 0xe2#8, 0x25#8, 0xb2#8,
       0x04#8, 0x5c#8, 0x17#8, 0x2d#8, 0x6b#8, 0xd3#8, 0x90#8, 0xbd#8,
       0x85#8, 0x5f#8, 0x08#8, 0x6e#8, 0x3e#8, 0x9d#8, 0x52#8, 0x5b#8,
       0x46#8, 0xbf#8, 0xe2#8, 0x45#8, 0x11#8, 0x43#8, 0x15#8, 0x32#8] := by decide

-- ============================================================================
-- 2. ChaCha20 Block Function (RFC 8439 §2.3.2)
-- ============================================================================

def rotl32 (x : BitVec 32) (n : Nat) : BitVec 32 := (x <<< n) ||| (x >>> (32 - n))
def get32 (s : List (BitVec 32)) (i : Nat) : BitVec 32 := s.getD i 0#32

def ccQR (s : List (BitVec 32)) (a b c d : Nat) : List (BitVec 32) :=
  let sa := get32 s a + get32 s b;   let sd := rotl32 (get32 s d ^^^ sa) 16
  let sc := get32 s c + sd;          let sb := rotl32 (get32 s b ^^^ sc) 12
  let sa := sa + sb;                 let sd := rotl32 (sd ^^^ sa) 8
  let sc := sc + sd;                 let sb := rotl32 (sb ^^^ sc) 7
  (((s.set a sa).set b sb).set c sc).set d sd

def ccDoubleRound (w : List (BitVec 32)) : List (BitVec 32) :=
  let w := ccQR w 0 4  8 12
  let w := ccQR w 1 5  9 13
  let w := ccQR w 2 6 10 14
  let w := ccQR w 3 7 11 15
  let w := ccQR w 0 5 10 15
  let w := ccQR w 1 6 11 12
  let w := ccQR w 2 7  8 13
  ccQR w 3 4  9 14

def ccRounds : Nat → List (BitVec 32) → List (BitVec 32)
  | 0, w => w
  | n + 1, w => ccRounds n (ccDoubleRound w)

def chacha20BlockWords (key : List (BitVec 32)) (ctr : BitVec 32) (nonce : List (BitVec 32)) : List (BitVec 32) :=
  let init : List (BitVec 32) := [
    0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32,
    get32 key 0, get32 key 1, get32 key 2, get32 key 3,
    get32 key 4, get32 key 5, get32 key 6, get32 key 7,
    ctr, get32 nonce 0, get32 nonce 1, get32 nonce 2
  ]
  let w := ccRounds 10 init
  List.zipWith (· + ·) w init

/-- Official RFC 8439 §2.3.2 ChaCha20 block test vector. -/
theorem chacha20_block_rfc8439 :
    chacha20BlockWords
      [0x03020100#32, 0x07060504#32, 0x0b0a0908#32, 0x0f0e0d0c#32,
       0x13121110#32, 0x17161514#32, 0x1b1a1918#32, 0x1f1e1d1c#32]
      1#32
      [0x09000000#32, 0x4a000000#32, 0x00000000#32] =
      [0xe4e7f110#32, 0x15593bd1#32, 0x1fdd0f50#32, 0xc47120a3#32,
       0xc7f4d1c7#32, 0x0368c033#32, 0x9aaa2204#32, 0x4e6cd4c3#32,
       0x466482d2#32, 0x09aa9f07#32, 0x05d7c214#32, 0xa2028bd9#32,
       0xd19c12b5#32, 0xb94e16de#32, 0xe883d0cb#32, 0x4e3c50a2#32] := by decide

-- ============================================================================
-- 3. Poly1305 MAC (RFC 8439 §2.5.2)
-- ============================================================================

def leNat (bs : List (BitVec 8)) : Nat :=
  bs.foldr (fun b acc => b.toNat + 256 * acc) 0

def polyBlocks (r p : Nat) : Nat → Nat → List (BitVec 8) → Nat
  | 0, acc, _ => acc
  | _, acc, [] => acc
  | fuel + 1, acc, msg =>
    let blk := msg.take 16
    let n := leNat blk + (1 <<< (8 * blk.length))
    polyBlocks r p fuel (((acc + n) * r) % p) (msg.drop 16)

def poly1305Spec (key msg : List (BitVec 8)) : List (BitVec 8) :=
  let r := leNat (key.take 16) &&& 0x0ffffffc0ffffffc0ffffffc0fffffff
  let s := leNat (key.drop 16)
  let p := (1 <<< 130) - 5
  let acc := polyBlocks r p (msg.length + 1) 0 msg
  let tag := (acc + s) % (1 <<< 128)
  (List.range 16).map fun i => BitVec.ofNat 8 ((tag >>> (8 * i)) % 256)

/-- Official RFC 8439 §2.5.2 Poly1305 test vector ("Cryptographic Forum Research Group"). -/
theorem poly1305_rfc8439 :
    poly1305Spec
      [0x85#8, 0xd6#8, 0xbe#8, 0x78#8, 0x57#8, 0x55#8, 0x6d#8, 0x33#8,
       0x7f#8, 0x44#8, 0x52#8, 0xfe#8, 0x42#8, 0xd5#8, 0x06#8, 0xa8#8,
       0x01#8, 0x03#8, 0x80#8, 0x8a#8, 0xfb#8, 0x0d#8, 0xb2#8, 0xfd#8,
       0x4a#8, 0xbf#8, 0xf6#8, 0xaf#8, 0x41#8, 0x49#8, 0xf5#8, 0x1b#8]
      [0x43#8, 0x72#8, 0x79#8, 0x70#8, 0x74#8, 0x6f#8, 0x67#8, 0x72#8,
       0x61#8, 0x70#8, 0x68#8, 0x69#8, 0x63#8, 0x20#8, 0x46#8, 0x6f#8,
       0x72#8, 0x75#8, 0x6d#8, 0x20#8, 0x52#8, 0x65#8, 0x73#8, 0x65#8,
       0x61#8, 0x72#8, 0x63#8, 0x68#8, 0x20#8, 0x47#8, 0x72#8, 0x6f#8,
       0x75#8, 0x70#8] =
      [0xa8#8, 0x06#8, 0x1d#8, 0xc1#8, 0x30#8, 0x51#8, 0x36#8, 0xc6#8,
       0xc2#8, 0x2b#8, 0x8b#8, 0xaf#8, 0x0c#8, 0x01#8, 0x27#8, 0xa9#8] := by decide

-- ============================================================================
-- 4. HKDF-SHA-256 (RFC 5869 Appendix A.1)
-- ============================================================================

def hkdfExtract (salt ikm : List (BitVec 8)) : List (BitVec 8) :=
  let s := if salt.isEmpty then List.replicate 32 0#8 else salt
  OS4.Crypto.hmacSha256Spec s ikm

def hkdfExpandAux (prk info : List (BitVec 8)) : Nat → Nat → List (BitVec 8) → List (BitVec 8)
  | 0, _, _ => []
  | blocks + 1, ctr, prev =>
    let t := OS4.Crypto.hmacSha256Spec prk (prev ++ info ++ [BitVec.ofNat 8 ctr])
    t ++ hkdfExpandAux prk info blocks (ctr + 1) t

def hkdfExpand (prk info : List (BitVec 8)) (len : Nat) : List (BitVec 8) :=
  (hkdfExpandAux prk info ((len + 31) / 32) 1 []).take len

/-- Official RFC 5869 Appendix A.1 HKDF-Extract PRK test vector. -/
theorem hkdf_rfc5869_a1_prk :
    hkdfExtract
      [0x00#8, 0x01#8, 0x02#8, 0x03#8, 0x04#8, 0x05#8, 0x06#8, 0x07#8, 0x08#8, 0x09#8, 0x0a#8, 0x0b#8, 0x0c#8]
      (List.replicate 22 0x0b#8) =
      [0x07#8, 0x77#8, 0x09#8, 0x36#8, 0x2c#8, 0x2e#8, 0x32#8, 0xdf#8,
       0x0d#8, 0xdc#8, 0x3f#8, 0x0d#8, 0xc4#8, 0x7b#8, 0xba#8, 0x63#8,
       0x90#8, 0xb6#8, 0xc7#8, 0x3b#8, 0xb5#8, 0x0f#8, 0x9c#8, 0x31#8,
       0x22#8, 0xec#8, 0x84#8, 0x4a#8, 0xd7#8, 0xc2#8, 0xb3#8, 0xe5#8] := by decide

/-- Official RFC 5869 Appendix A.1 HKDF-Expand OKM (42 bytes) test vector. -/
theorem hkdf_rfc5869_a1_okm :
    hkdfExpand
      [0x07#8, 0x77#8, 0x09#8, 0x36#8, 0x2c#8, 0x2e#8, 0x32#8, 0xdf#8,
       0x0d#8, 0xdc#8, 0x3f#8, 0x0d#8, 0xc4#8, 0x7b#8, 0xba#8, 0x63#8,
       0x90#8, 0xb6#8, 0xc7#8, 0x3b#8, 0xb5#8, 0x0f#8, 0x9c#8, 0x31#8,
       0x22#8, 0xec#8, 0x84#8, 0x4a#8, 0xd7#8, 0xc2#8, 0xb3#8, 0xe5#8]
      [0xf0#8, 0xf1#8, 0xf2#8, 0xf3#8, 0xf4#8, 0xf5#8, 0xf6#8, 0xf7#8, 0xf8#8, 0xf9#8]
      42 =
      [0x3c#8, 0xb2#8, 0x5f#8, 0x25#8, 0xfa#8, 0xac#8, 0xd5#8, 0x7a#8,
       0x90#8, 0x43#8, 0x4f#8, 0x64#8, 0xd0#8, 0x36#8, 0x2f#8, 0x2a#8,
       0x2d#8, 0x2d#8, 0x0a#8, 0x90#8, 0xcf#8, 0x1a#8, 0x5a#8, 0x4c#8,
       0x5d#8, 0xb0#8, 0x2d#8, 0x56#8, 0xec#8, 0xc4#8, 0xc5#8, 0xbf#8,
       0x34#8, 0x00#8, 0x72#8, 0x08#8, 0xd5#8, 0xb8#8, 0x87#8, 0x18#8,
       0x58#8, 0x65#8] := by decide

-- ============================================================================
-- 5. Post-Quantum NTT & Curve25519 Algebraic Invariants
-- ============================================================================

def modPowAux (base m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => modPowAux base m n ((acc * base) % m)

def modPow (base exp m : Nat) : Nat := modPowAux base m exp (1 % m)

/-- FIPS 203 ML-KEM-768: ζ = 17 is a primitive 256th root of unity mod q = 3329. -/
theorem mlkem_zeta_primitive : modPow 17 128 3329 = 3328 := by decide

/-- FIPS 203 ML-KEM-768: InvNTT scaling factor 3303 = 128⁻¹ mod 3329. -/
theorem mlkem_ninv_correct : (128 * 3303) % 3329 = 1 := by decide

/-- FIPS 204 ML-DSA-65: ζ = 1753 is a primitive 512th root of unity mod q = 8380417. -/
theorem mldsa_zeta_primitive : modPow 1753 256 8380417 = 8380416 := by decide

/-- FIPS 204 ML-DSA-65: InvNTT scaling factor 8347681 = 256⁻¹ mod 8380417. -/
theorem mldsa_ninv_correct : (256 * 8347681) % 8380417 = 1 := by decide

/-- Curve25519 (X25519/Ed25519): 2^255 ≡ 19 (mod 2^255 - 19), validating 5-limb radix-2^51 reduction. -/
theorem curve25519_radix51_reduction :
    (2 ^ 255) % (2 ^ 255 - 19) = 19 := by decide

end OS4.TlsCrypto
