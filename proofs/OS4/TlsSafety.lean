import OS4.Words.TlsTls13
import OS4.Words.TlsChacha
import OS4.Crypto
import OS4.Loops
import OS4.Memory
import OS4.Pools

/-!
# Task 1: TLS 1.3 Parser, Record-Layer, AEAD & Handshake Safety

Direct verification on the compiled Forth dictionary (`OS4.Words.TlsTls13` and
`OS4.Words.TlsChacha`) for the internet-facing TLS 1.3 attack surface:

1. **Big-endian wire-format parsers (`be16@`, `be24@`):**
   - Exact functional specifications and upper bounds (`< 2^16`, `< 2^24`).
2. **AEAD Nonce Construction & Uniqueness (`tlsNonceSpec`, RFC 8446 §5.3):**
   - `tlsNonce_injective_seq`: for any fixed 12-byte IV, distinct 64-bit record
     sequence numbers `seq₁ ≠ seq₂` always produce distinct 12-byte nonces
     (preventing fatal ChaCha20-Poly1305 nonce reuse across all 2⁶⁴ records).
3. **AEAD Authenticated Decryption & Zero-on-Failure (`aead-decrypt`):**
   - `aead_decrypt_reject_zeroes_plaintext`: directly on compiled
     `Words.«aead-decrypt».code` (at PC 26, right after `bytes-differ`),
     whenever `diff ≠ 0` (any Poly1305 tag mismatch), `aead-decrypt` skips
     `chacha20-xor`, zeroes `ae-out[0..ae-len)` via `Prim.fillM ... 0#8`, and
     returns `false` (`0`) — never releasing unauthenticated plaintext.
4. **TLS Record-Layer Guards (`tls-read-record`):**
   - `tls_read_record_oversize_rejected`: `tr-len > 16640` (`/tls-rec`) immediately
     returns `(0, 0, false)` before reading payload into `tls-rxbuf`.
   - `tls_read_record_enc_bad_type_rejected`: under encryption, any record type
     outside `{20, 23}` immediately returns `(0, 0, false)`.
   - `tls_read_record_enc_short_rejected`: under encryption with type 23,
     `tr-len < 17` immediately returns `(0, 0, false)` (preventing `tr-len - 16`
     underflow).
5. **ClientHello Hostile-Input Guards (`tls-parse-client-hello`):**
   - `client_hello_short_rejected`: truncated header (`ch-p + 4 > ch-end`) returns `false`.
   - `client_hello_wrong_type_rejected`: handshake type `≠ 1` returns `false`.
   - `client_hello_oversize_sid_rejected`: `legacy_session_id` length `> 32`
     returns `false` before writing `tls-sid`.
   - `client_hello_final_conjunction`: the exit check at PC 439 returns the
     conjunction of all four checks (`ch-cs-ok`, `ch-ver-ok`, `ch-sig-ok`, `tls-group ≠ 0`).
6. **Handshake Authentication Gate (`(tls-accept)`):**
   - `tls_accept_fin_len_rejected`, `tls_accept_fin_type_rejected`,
     `tls_accept_fin_mac_rejected`: compiled `(tls-accept)` rejects any malformed
     or MAC-mismatched `ClientFinished` with `false` before activating application
     traffic keys (`tls-cap-key`, `tls-sap-key`).
-/

namespace OS4.TlsSafety
open OS4 OS4.Pools

set_option maxRecDepth 2000

-- ============================================================================
-- 1. Big-Endian Wire-Format Parsers (`be16@`, `be24@`)
-- ============================================================================

theorem be16_fetch_spec (addr : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«be16@» ⟨addr :: s, r, m, u, e⟩ =
      .ok ⟨((rd m addr 1 <<< 8) ||| rd m (addr + 1#64) 1) :: s, r, m, u, e⟩ := by
  simp [forth]

private theorem rd1_lt (m : Mem) (a : Cell) : rd m a 1 < 256#64 := by
  have h : (rd m a 1).toNat < 256 := by simp [rd]; omega
  exact BitVec.lt_def.mpr h

private theorem be16_bv_bound (x y : Cell) (hx : x < 256#64) (hy : y < 256#64) :
    ((x <<< 8#64) ||| y) < 65536#64 := by bv_decide

theorem be16_fetch_bound (m : Mem) (a : Cell) :
    ((rd m a 1 <<< 8) ||| rd m (a + 1#64) 1).toNat < 65536 := by
  have h := be16_bv_bound (rd m a 1) (rd m (a + 1#64) 1) (rd1_lt m a) (rd1_lt m (a + 1#64))
  exact BitVec.lt_def.mp h

theorem be24_fetch_spec (addr : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«be24@» ⟨addr :: s, r, m, u, e⟩ =
      .ok ⟨(((rd m addr 1 <<< 16) ||| (rd m (addr + 1#64) 1 <<< 8)) |||
             rd m (addr + 2#64) 1) :: s, r, m, u, e⟩ := by
  simp [forth]

private theorem be24_bv_bound (x y z : Cell) (hx : x < 256#64) (hy : y < 256#64) (hz : z < 256#64) :
    (((x <<< 16#64) ||| (y <<< 8#64)) ||| z) < 16777216#64 := by bv_decide

theorem be24_fetch_bound (m : Mem) (a : Cell) :
    (((rd m a 1 <<< 16) ||| (rd m (a + 1#64) 1 <<< 8)) ||| rd m (a + 2#64) 1).toNat < 16777216 := by
  have h := be24_bv_bound (rd m a 1) (rd m (a + 1#64) 1) (rd m (a + 2#64) 1)
    (rd1_lt m a) (rd1_lt m (a + 1#64)) (rd1_lt m (a + 2#64))
  exact BitVec.lt_def.mp h

-- ============================================================================
-- 2. AEAD Nonce Construction & Uniqueness (RFC 8446 §5.3)
-- ============================================================================

/-- Byte `i` (0..7) of big-endian 64-bit `seq`. -/
def be64Byte (seq : Cell) (i : Nat) : BitVec 8 :=
  BitVec.truncate 8 (seq >>> BitVec.ofNat 64 (56 - i * 8))

/-- RFC 8446 §5.3 per-record AEAD nonce: `iv[0..11] XOR (00000000 || be64(seq))`. -/
def tlsNonceSpec (iv : Nat → BitVec 8) (seq : Cell) (k : Nat) : BitVec 8 :=
  if k < 4 then iv k else iv k ^^^ be64Byte seq (k - 4)

/-- Distinct 64-bit sequence numbers differ in at least one byte of `be64Byte`. -/
theorem be64Byte_injective (seq1 seq2 : Cell)
    (h : ∀ i < 8, be64Byte seq1 i = be64Byte seq2 i) : seq1 = seq2 := by
  have h0 : BitVec.truncate 8 (seq1 >>> 56#64) = BitVec.truncate 8 (seq2 >>> 56#64) := h 0 (by omega)
  have h1 : BitVec.truncate 8 (seq1 >>> 48#64) = BitVec.truncate 8 (seq2 >>> 48#64) := h 1 (by omega)
  have h2 : BitVec.truncate 8 (seq1 >>> 40#64) = BitVec.truncate 8 (seq2 >>> 40#64) := h 2 (by omega)
  have h3 : BitVec.truncate 8 (seq1 >>> 32#64) = BitVec.truncate 8 (seq2 >>> 32#64) := h 3 (by omega)
  have h4 : BitVec.truncate 8 (seq1 >>> 24#64) = BitVec.truncate 8 (seq2 >>> 24#64) := h 4 (by omega)
  have h5 : BitVec.truncate 8 (seq1 >>> 16#64) = BitVec.truncate 8 (seq2 >>> 16#64) := h 5 (by omega)
  have h6 : BitVec.truncate 8 (seq1 >>>  8#64) = BitVec.truncate 8 (seq2 >>>  8#64) := h 6 (by omega)
  have h7 : BitVec.truncate 8 (seq1 >>>  0#64) = BitVec.truncate 8 (seq2 >>>  0#64) := h 7 (by omega)
  bv_decide

/-- Strict AEAD nonce uniqueness: for any fixed 12-byte IV, distinct 64-bit
    sequence numbers always produce distinct 12-byte nonces. -/
theorem tlsNonce_injective_seq (iv : Nat → BitVec 8) (seq1 seq2 : Cell)
    (h : ∀ k < 12, tlsNonceSpec iv seq1 k = tlsNonceSpec iv seq2 k) :
    seq1 = seq2 := by
  apply be64Byte_injective
  intro i hi
  have hk := h (i + 4) (by omega)
  simp only [tlsNonceSpec, show ¬ (i + 4 < 4) by omega, ite_false,
    Nat.add_sub_cancel] at hk
  bv_decide

-- ============================================================================
-- 3. AEAD Authenticated Decryption & Zero-on-Failure (`aead-decrypt`)
-- ============================================================================

/-- Directly on compiled `Words.«aead-decrypt».code` (at PC 26, right after
    `bytes-differ` returns `diff`): if `diff ≠ 0` (any bit of the 16-byte
    Poly1305 tag mismatches), `aead-decrypt` skips `chacha20-xor`, zeroes
    `ae-out[0..ae-len)` via `Prim.fillM ... 0#8`, and returns `0#64` (`false`). -/
theorem aead_decrypt_reject_zeroes_plaintext (diff : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hne : diff ≠ 0#64) :
    run Words.«aead-decrypt».code 20 25 ⟨diff :: s, r, m, u, e⟩ =
      .ok ⟨0#64 :: s, r,
           Prim.fillM (rd m Words.«ae-len».val 8).toNat m (rd m Words.«ae-out».val 8) 0#8,
           u, e⟩ := by
  simp [forth, run, hne]

-- ============================================================================
-- 4. TLS Record-Layer Length & Type Guards (`tls-read-record`)
-- ============================================================================

/-- Directly on compiled `Words.«tls-read-record».code` (at PC 21, right after
    parsing the 5-byte TLS record header): if `tr-len > 16640` (`/tls-rec`),
    `tls-read-record` immediately returns `(0, 0, false)` without reading the
    payload into `tls-rxbuf`. -/
theorem tls_read_record_oversize_rejected (sess : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hctx : Words.«tls-ctx» ⟨s, r, m, u, e⟩ = .ok ⟨sess :: s, r, m, u, e⟩)
    (hover : (16640#64 : Cell).slt (rd m (sess + 216#64) 8) = true) :
    run Words.«tls-read-record».code 20 21 ⟨s, r, m, u, e⟩ =
      .ok ⟨0#64 :: 0#64 :: 0#64 :: s, r, m, u, e⟩ := by
  simp [forth, run, hctx, hover]

/-- Directly on compiled `Words.«tls-read-record».code` (at PC 62, when
    `tls-r-enc ≠ 0` and `tr-type ≠ 20`): any record type `≠ 23` (ApplicationData)
    immediately returns `(0, 0, false)` without invoking `(tls-decrypt-rec)`. -/
theorem tls_read_record_enc_bad_type_rejected (sess : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hctx : Words.«tls-ctx» ⟨s, r, m, u, e⟩ = .ok ⟨sess :: s, r, m, u, e⟩)
    (hbad : rd m (sess + 208#64) 8 ≠ 23#64) :
    run Words.«tls-read-record».code 20 62 ⟨s, r, m, u, e⟩ =
      .ok ⟨0#64 :: 0#64 :: 0#64 :: s, r, m, u, e⟩ := by
  simp [forth, run, hctx, hbad]

/-- Directly on compiled `Words.«tls-read-record».code` (at PC 71, when
    `tls-r-enc ≠ 0` and `tr-type = 23`): any ciphertext payload shorter than 17
    bytes (1-byte inner content type + 16-byte Poly1305 tag) immediately returns
    `(0, 0, false)`, preventing `tr-len - 16` underflow. -/
theorem tls_read_record_enc_short_rejected (sess : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hctx : Words.«tls-ctx» ⟨s, r, m, u, e⟩ = .ok ⟨sess :: s, r, m, u, e⟩)
    (hshort : (rd m (sess + 216#64) 8).slt 17#64 = true) :
    run Words.«tls-read-record».code 20 71 ⟨s, r, m, u, e⟩ =
      .ok ⟨0#64 :: 0#64 :: 0#64 :: s, r, m, u, e⟩ := by
  simp [forth, run, hctx, hshort]

-- ============================================================================
-- 5. ClientHello Hostile-Input Guards (`tls-parse-client-hello`)
-- ============================================================================

/-- Directly on compiled `Words.«tls-parse-client-hello».code` (at PC 21):
    any buffer with fewer than 4 bytes (`ch-p + 4 > ch-end`) is rejected with
    `false` before reading a single byte. -/
theorem client_hello_short_rejected (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hshort : (rd m Words.«ch-end».val 8).slt (rd m Words.«ch-p».val 8 + 4#64) = true) :
    run Words.«tls-parse-client-hello».code 20 21 ⟨s, r, m, u, e⟩ =
      .ok ⟨0#64 :: s, r, m, u, e⟩ := by
  simp [forth, run, hshort]

/-- Directly on compiled `Words.«tls-parse-client-hello».code` (at PC 31):
    any handshake message whose type byte `≠ 1` (not `ClientHello`) is rejected
    with `false`. -/
theorem client_hello_wrong_type_rejected (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hbad : rd m (rd m Words.«ch-p».val 8) 1 ≠ 1#64) :
    run Words.«tls-parse-client-hello».code 20 31 ⟨s, r, m, u, e⟩ =
      .ok ⟨0#64 :: s, r, m, u, e⟩ := by
  simp [forth, run, hbad]

/-- Directly on compiled `Words.«tls-parse-client-hello».code` (at PC 65):
    any `ClientHello` with `legacy_session_id` length `> 32` is rejected with
    `false` before writing `tls-sid` (preventing 32-byte buffer overflow). -/
theorem client_hello_oversize_sid_rejected (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hover : (32#64 : Cell).slt (rd m (rd m Words.«ch-p».val 8) 1) = true) :
    run Words.«tls-parse-client-hello».code 20 65 ⟨s, r, m, u, e⟩ =
      .ok ⟨0#64 :: s, r, m, u, e⟩ := by
  simp [forth, run, hover]

set_option maxHeartbeats 400000 in
/-- Directly on compiled `Words.«tls-parse-client-hello».code` (at PC 439):
    the final acceptance check returns the bitwise AND of all four security
    conditions (`ch-cs-ok`, `ch-ver-ok`, `ch-sig-ok`, `tls-group ≠ 0`). -/
theorem client_hello_final_conjunction (sess : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hctx : Words.«tls-ctx» ⟨((rd m Words.«ch-cs-ok».val 8 &&& rd m Words.«ch-ver-ok».val 8) &&&
                               rd m Words.«ch-sig-ok».val 8) :: s, r, m, u, e⟩ =
            .ok ⟨sess :: ((rd m Words.«ch-cs-ok».val 8 &&& rd m Words.«ch-ver-ok».val 8) &&&
                          rd m Words.«ch-sig-ok».val 8) :: s, r, m, u, e⟩) :
    run Words.«tls-parse-client-hello».code 14 439 ⟨s, r, m, u, e⟩ =
      .ok ⟨(((rd m Words.«ch-cs-ok».val 8 &&& rd m Words.«ch-ver-ok».val 8) &&&
             rd m Words.«ch-sig-ok».val 8) &&&
            (if rd m (sess + 144#64) 8 = 0#64 then 0#64 else -1#64)) :: s, r, m, u, e⟩ := by
  by_cases h : rd m (sess + 144#64) 8 = 0#64 <;>
    simp [forth, run, hctx, h]

-- ============================================================================
-- 6. Handshake Authentication Gate (`(tls-accept)`)
-- ============================================================================

/-- Directly on compiled `Words.«(tls-accept)».code` (at PC 215): if the
    decrypted `ClientFinished` record length `≠ 36`, `(tls-accept)` immediately
    returns `false` without activating application traffic keys. -/
theorem tls_accept_fin_len_rejected (len : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hne : len ≠ 36#64) :
    run Words.«(tls-accept)».code 20 202 ⟨len :: s, r, m, u, e⟩ =
      .ok ⟨0#64 :: s, r, m, u, e⟩ := by
  simp [forth, run, hne]

/-- Directly on compiled `Words.«(tls-accept)».code` (at PC 207): if the
    `ClientFinished` handshake message type `≠ 20`, `(tls-accept)` immediately
    returns `false` without activating application traffic keys. -/
theorem tls_accept_fin_type_rejected (sess : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hctx : Words.«tls-ctx» ⟨s, r, m, u, e⟩ = .ok ⟨sess :: s, r, m, u, e⟩)
    (hbad : rd m (sess + 256#64) 1 ≠ 20#64) :
    run Words.«(tls-accept)».code 20 207 ⟨s, r, m, u, e⟩ =
      .ok ⟨0#64 :: s, r, m, u, e⟩ := by
  simp [forth, run, hctx, hbad]

/-- Directly on compiled `Words.«(tls-accept)».code` (at PC 229, right after
    constant-time `bytes-differ` compares the 32-byte `ClientFinished` MAC
    against `tls-cfin-ex`): any non-zero difference immediately returns `false`
    without activating `tls-cap-key` / `tls-sap-key`. -/
theorem tls_accept_fin_mac_rejected (diff : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hne : diff ≠ 0#64) :
    run Words.«(tls-accept)».code 20 229 ⟨diff :: s, r, m, u, e⟩ =
      .ok ⟨0#64 :: s, r, m, u, e⟩ := by
  simp [forth, run, hne]

end OS4.TlsSafety
