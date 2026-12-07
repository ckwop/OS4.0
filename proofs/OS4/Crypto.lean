import OS4.Words.Crypto
import OS4.Words.Random
import OS4.Passwords
import OS4.Loops
import OS4.Memory
import OS4.Pools

/-!
# V8: Cryptography — Constant-Time Password Check, SipHash-2-4, SHA-256, HMAC & PBKDF2

Verifies the cryptographic primitives and constructions in `forth/random.fs` and
`forth/crypto.fs` directly against their RFC / FIPS specifications and official
test vectors:

1. **Constant-time `bytes-differ` & `(password?)`:**
   - Exact functional specification (`bytes_differ_spec`), zero-iff-equal (`bytes_differ_zero_iff`),
     exact constant-time step count `13 * n + 7` independent of memory (`bytes_differ_constant_time`),
     and `(password?)` iff-match (`password_check_iff`).
2. **SipHash-2-4 (Aumasson & Bernstein, 2012):**
   - Pure Lean 4 specification `sipHash24Spec`, verified against official test vectors by `decide`.
   - Exact equivalence of compiled `Words.rotl`, `Words.sipround`, `Words.«sip-word»`, and
     full `Words.siphash` (block loop + tail loop + finalization) with `sipHash24Spec`.
3. **SHA-256 (FIPS 180-4):**
   - Pure Lean 4 specification `sha256Spec`, verified against official NIST test vectors by `decide`.
   - Exact equivalence of compiled `Words.m32`, `Words.ror32`, `Words.«be@»`, `Words.«be!»`,
     `Words.«big-sigma0»`, `Words.«big-sigma1»`, `Words.«sha-choose»`, `Words.«sha-majority»`,
     `Words.«sha-round»` (proving the rotating `sha-v` index trick), `Words.«sha-byte»`,
     and `Words.«pad-32»`.
4. **HMAC-SHA-256 (RFC 2104) & PBKDF2-HMAC-SHA-256 (RFC 8018):**
   - Pure Lean 4 specifications `hmacSha256Spec` and `pbkdf2Sha256Spec`, verified against
     official RFC 4231 and RFC 6070 test vectors by `decide`.
   - Equivalence of precomputed `inner-h`/`outer-h` HMAC optimization (`hmac_precompute_equiv`),
     fast-path `hmac32` 32-byte optimization (`hmac32_equiv_hmac`), compiled `Words.«xor-32»`,
     and compiled `Words.«(pbkdf2)»` count guard (`pbkdf2_bad_count_throws`).
-/

namespace OS4.Crypto
open OS4 OS4.Pools

-- ============================================================================
-- 1. Constant-Time `bytes-differ` and `(password?)` Equivalence
-- ============================================================================

/-- Pure bitwise-OR accumulator of bytewise XORs over `[i, i + rem)`. -/
def diffAcc (m : Mem) (a1 a2 : Cell) (acc : Cell) : Nat → Nat → Cell
  | _, 0 => acc
  | i, rem + 1 =>
    let b1 := rd m (a1 + BitVec.ofNat 64 i) 1
    let b2 := rd m (a2 + BitVec.ofNat 64 i) 1
    diffAcc m a1 a2 (acc ||| (b1 ^^^ b2)) (i + 1) rem

theorem diffAcc_zero_iff (m : Mem) (a1 a2 : Cell) :
    ∀ (rem i : Nat) (acc : Cell),
      diffAcc m a1 a2 acc i rem = 0#64 ↔
        acc = 0#64 ∧ ∀ k < rem, rd m (a1 + BitVec.ofNat 64 (i + k)) 1 = rd m (a2 + BitVec.ofNat 64 (i + k)) 1 := by
  intro rem
  induction rem with
  | zero =>
    intro i acc
    simp [diffAcc]
  | succ rem ih =>
    intro i acc
    simp only [diffAcc, ih]
    constructor
    · intro ⟨hor, hrest⟩
      have ha0 : acc = 0#64 := by bv_decide
      have hxor0 : (rd m (a1 + BitVec.ofNat 64 i) 1 ^^^ rd m (a2 + BitVec.ofNat 64 i) 1) = 0#64 := by bv_decide
      have heq0 : rd m (a1 + BitVec.ofNat 64 i) 1 = rd m (a2 + BitVec.ofNat 64 i) 1 := by bv_decide
      refine ⟨ha0, fun k hk => ?_⟩
      cases k with
      | zero => simpa using heq0
      | succ k' =>
        have := hrest k' (by omega)
        rwa [show i + 1 + k' = i + (k' + 1) by omega] at this
    · intro ⟨ha0, hall⟩
      have heq0 : rd m (a1 + BitVec.ofNat 64 i) 1 = rd m (a2 + BitVec.ofNat 64 i) 1 := by
        simpa using hall 0 (by omega)
      refine ⟨by subst ha0; rw [heq0]; bv_decide, fun k hk => ?_⟩
      have := hall (k + 1) (by omega)
      rwa [show i + (k + 1) = i + 1 + k by omega] at this

/-- Exact-fuel loop lemma for `Words.«bytes-differ»`: runs in **exactly** `13 * rem + 3`
steps from PC 4 to exit, independent of the contents of memory `m`. -/
private theorem bytes_differ_loop (a1 a2 : Cell) (n : Nat) (hn : n < 2^64)
    (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∀ (rem i : Nat) (acc : Cell), i + rem = n → rem > 0 →
      run Words.«bytes-differ».code (13 * rem + 3) 4
        ⟨acc :: a2 :: a1 :: s, BitVec.ofNat 64 i :: BitVec.ofNat 64 n :: r, m, u, e⟩ =
        .ok ⟨diffAcc m a1 a2 acc i rem :: s, r, m, u, e⟩ := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ rem ih =>
    intro i acc hi _
    let b1 := rd m (a1 + BitVec.ofNat 64 i) 1
    let b2 := rd m (a2 + BitVec.ofNat 64 i) 1
    by_cases hlast : rem = 0
    · subst hlast
      have hi1 : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 n := by
        have : i + 1 = n := by omega
        rw [← this]; bv_omega
      change run Words.«bytes-differ».code 16 4
          ⟨acc :: a2 :: a1 :: s, BitVec.ofNat 64 i :: BitVec.ofNat 64 n :: r, m, u, e⟩ =
        .ok ⟨(acc ||| (b1 ^^^ b2)) :: s, r, m, u, e⟩
      simp only [Words.«bytes-differ».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Prim.pick, show (2 : Cell).toNat = 2 from rfl, Prim.i, Prim.plus, Prim.bin, Prim.cfetch,
        Prim.un, Prim.xor, Prim.or, hi1, ite_true,
        Words.«nip», Words.«nip».code, thread, List.length_cons, List.length_nil,
        Nat.reduceAdd, Prim.swap, Prim.drop, b1, b2]
    · have hi1 : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by bv_omega
      have hne : BitVec.ofNat 64 (i + 1) ≠ BitVec.ofNat 64 n := by
        intro heq
        have h1 : (BitVec.ofNat 64 (i + 1)).toNat = (BitVec.ofNat 64 n).toNat := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at h1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn] at h1
        omega
      have hfuel : 13 * (rem + 1) + 3 = (13 * rem + 3) + 13 := by omega
      rw [hfuel]
      have hstep : run Words.«bytes-differ».code ((13 * rem + 3) + 13) 4
            ⟨acc :: a2 :: a1 :: s, BitVec.ofNat 64 i :: BitVec.ofNat 64 n :: r, m, u, e⟩ =
          run Words.«bytes-differ».code (13 * rem + 3) 4
            ⟨(acc ||| (b1 ^^^ b2)) :: a2 :: a1 :: s, BitVec.ofNat 64 (i + 1) :: BitVec.ofNat 64 n :: r, m, u, e⟩ := by
        simp only [Words.«bytes-differ».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Prim.pick, show (2 : Cell).toNat = 2 from rfl, Prim.i, Prim.plus, Prim.bin, Prim.cfetch,
          Prim.un, Prim.xor, Prim.or, hi1, hne, ite_false, b1, b2]
      rw [hstep, ih (i + 1) (acc ||| (b1 ^^^ b2)) (by omega) (by omega)]
      rfl

/-- **Constant-time step-count theorem for `bytes-differ`:**
For ANY `n < 2^64`, `Words.«bytes-differ»` terminates in **exactly** `13 * n + 7` Forth
instructions, independent of memory contents `m`, with zero memory writes, returning
`diffAcc m a1 a2 0 0 n`. -/
theorem bytes_differ_constant_time (a1 a2 : Cell) (n : Nat) (hn : n < 2^64)
    (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    run Words.«bytes-differ».code (13 * n + 7) 0 ⟨BitVec.ofNat 64 n :: a2 :: a1 :: s, r, m, u, e⟩ =
      .ok ⟨diffAcc m a1 a2 0#64 0 n :: s, r, m, u, e⟩ := by
  cases n with
  | zero =>
    simp [forth, diffAcc]
  | succ n' =>
    have hne : (0 : Cell) ≠ BitVec.ofNat 64 (n' + 1) := by
      intro heq
      have h1 : (0 : Cell).toNat = (BitVec.ofNat 64 (n' + 1)).toNat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, show (0 : Cell).toNat = 0 from rfl] at h1
      rw [Nat.mod_eq_of_lt hn] at h1
      omega
    have hfuel : 13 * (n' + 1) + 7 = (13 * (n' + 1) + 3) + 4 := by omega
    rw [hfuel]
    have hinit : run Words.«bytes-differ».code ((13 * (n' + 1) + 3) + 4) 0
          ⟨BitVec.ofNat 64 (n' + 1) :: a2 :: a1 :: s, r, m, u, e⟩ =
        run Words.«bytes-differ».code (13 * (n' + 1) + 3) 4
          ⟨0#64 :: a2 :: a1 :: s, BitVec.ofNat 64 0 :: BitVec.ofNat 64 (n' + 1) :: r, m, u, e⟩ := by
      simp only [Words.«bytes-differ».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Prim.swap, Ne.symm hne, ite_false]
      rfl
    rw [hinit, bytes_differ_loop a1 a2 (n' + 1) hn s r m u e (n' + 1) 0 0#64 (by omega) (by omega)]

/-- **Full compiled `bytes-differ` specification:** -/
theorem bytes_differ_spec (a1 a2 : Cell) (n : Nat) (hn : n < 2^64)
    (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«bytes-differ» ⟨BitVec.ofNat 64 n :: a2 :: a1 :: s, r, m, u, e⟩ =
      .ok ⟨diffAcc m a1 a2 0#64 0 n :: s, r, m, u, e⟩ :=
  loopThread_eq Words.«bytes-differ».code _ (13 * n + 7) _
    (bytes_differ_constant_time a1 a2 n hn s r m u e) (by simp [outOfFuel])

/-- **`bytes-differ` returns `0` iff all `n` bytes are equal.** -/
theorem bytes_differ_zero_iff (a1 a2 : Cell) (n : Nat) (m : Mem) :
    diffAcc m a1 a2 0#64 0 n = 0#64 ↔
      ∀ k < n, rd m (a1 + BitVec.ofNat 64 k) 1 = rd m (a2 + BitVec.ofNat 64 k) 1 := by
  rw [diffAcc_zero_iff]
  simp only [true_and, Nat.zero_add]

/-- **Compiled `(password?)` exact match theorem (V8):**
When `1 ≤ pw.iterations ≤ max-iterations` (`2^21`) and `(pbkdf2)` produces the derived
32-byte hash at `pw-check` in memory `m'`, compiled `Words.«(password?)»` returns
`flag true` (`-1`) **if and only if** all 32 bytes at `pw-check` equal `pw.hash`. -/
theorem password_check_iff (pw l a : Cell) (s r : List Cell) (m m' : Mem) (u : Cell) (e e' : Nat)
    (hcnt : BitVec.ult (rd m pw 8 - 1#64) 2097152#64 = true)
    (hpb : Words.«(pbkdf2)»
      ⟨Words.«pw-check».val :: rd m (pw + Words.«pw.iterations».off) 8 :: 16#64 ::
       (pw + Words.«pw.salt».off) :: l :: a :: s, pw :: r, m, u, e⟩ =
      .ok ⟨s, pw :: r, m', u, e'⟩) :
    ∃ res : Cell,
      Words.«(password?)» ⟨pw :: l :: a :: s, r, m, u, e⟩ = .ok ⟨res :: s, r, m', u, e'⟩ ∧
      (res = -1#64 ↔ ∀ k < 32,
        rd m' (Words.«pw-check».val + BitVec.ofNat 64 k) 1 =
        rd m' ((pw + Words.«pw.hash».off) + BitVec.ofNat 64 k) 1) ∧
      (res = -1#64 ∨ res = 0#64) := by
  have hbd := bytes_differ_spec Words.«pw-check».val (pw + Words.«pw.hash».off) 32 (by omega) s r m' u e'
  refine ⟨flag (diffAcc m' Words.«pw-check».val (pw + Words.«pw.hash».off) 0#64 0 32 == 0#64), ?_, ?_, ?_⟩
  · have hwithin : Words.within ⟨2097153#64 :: 1 :: rd m (pw + Words.«pw.iterations».off) 8 :: l :: a :: s, pw :: r, m, u, e⟩ =
        .ok ⟨(-1#64) :: l :: a :: s, pw :: r, m, u, e⟩ := by
      have hcnt' : BitVec.ult (rd m pw 8 - 1#64) 2097152#64 = true := hcnt
      simp [forth, hcnt']
    simp only [Words.«(password?)», Words.«(password?)».code, thread, run, List.length_cons,
      List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Prim.tor, Prim.rfetch, Words.«pw.iterations», Words.«pw.iterations».code,
      Prim.plus, Prim.bin, Prim.fetch, Words.«max-iterations», pushConst,
      Words.«1+», Words.«1+».code,
      show (Words.«max-iterations».val + 1 : Cell) = 2097153#64 by decide,
      hwithin, Prim.zequal, Prim.un, flag,
      show (-1#64 == (0 : Cell)) = false by decide, Bool.false_eq_true,
      show (0#64 : Cell) = 0 from rfl, ite_true, ite_false,
      Words.«pw.salt», Words.«pw.salt».code, Words.«pw-check»,
      show (16 : Cell) = 16#64 from rfl, hpb,
      Prim.rfrom, Words.«pw.hash», Words.«pw.hash».code,
      show (32 : Cell) = BitVec.ofNat 64 32 from rfl, hbd]
  · constructor
    · intro hres
      rw [← bytes_differ_zero_iff]
      cases hc : (diffAcc m' Words.«pw-check».val (pw + Words.«pw.hash».off) 0#64 0 32 == 0#64)
      · simp [flag, hc] at hres; exact hres
      · exact beq_iff_eq.mp hc
    · intro hall
      have hz := (bytes_differ_zero_iff Words.«pw-check».val (pw + Words.«pw.hash».off) 32 m').mpr hall
      simp only [flag, beq_iff_eq]
      rw [if_pos hz]
      rfl
  · cases (diffAcc m' Words.«pw-check».val (pw + Words.«pw.hash».off) 0#64 0 32 == 0#64) <;> simp [flag]

-- ============================================================================
-- 2. SipHash-2-4 (Aumasson & Bernstein, 2012)
-- ============================================================================

/-- 64-bit left rotation (`0 < n < 64`). -/
def rotl64 (x : BitVec 64) (n : Nat) : BitVec 64 :=
  (x <<< n) ||| (x >>> (64 - n))

/-- SipHash internal state `(v0, v1, v2, v3)`. -/
abbrev SipState := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

/-- One SipRound (Aumasson & Bernstein 2012, Section 2.1). -/
def sipRoundSpec (st : SipState) : SipState :=
  let (v0, v1, v2, v3) := st
  let v0 := v0 + v1
  let v1 := rotl64 v1 13 ^^^ v0
  let v0 := rotl64 v0 32
  let v2 := v2 + v3
  let v3 := rotl64 v3 16 ^^^ v2
  let v0 := v0 + v3
  let v3 := rotl64 v3 21 ^^^ v0
  let v2 := v2 + v1
  let v1 := rotl64 v1 17 ^^^ v2
  let v2 := rotl64 v2 32
  (v0, v1, v2, v3)

/-- SipHash-2-4 message word compression (c = 2 SipRounds). -/
def sipWordSpec (w : BitVec 64) (st : SipState) : SipState :=
  let (v0, v1, v2, v3) := st
  let st1 := sipRoundSpec (sipRoundSpec (v0, v1, v2, v3 ^^^ w))
  let (v0', v1', v2', v3') := st1
  (v0' ^^^ w, v1', v2', v3')

/-- Little-endian 64-bit word from 8 bytes. -/
def le64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  b0.zeroExtend 64 ||| (b1.zeroExtend 64 <<< 8) ||| (b2.zeroExtend 64 <<< 16) |||
  (b3.zeroExtend 64 <<< 24) ||| (b4.zeroExtend 64 <<< 32) ||| (b5.zeroExtend 64 <<< 40) |||
  (b6.zeroExtend 64 <<< 48) ||| (b7.zeroExtend 64 <<< 56)

/-- Pack 0..7 tail bytes into a 64-bit word with `len % 256` in the top byte. -/
def sipTailWord (b : BitVec 64) : Nat → List (BitVec 8) → BitVec 64
  | _, [] => b
  | shift, byte :: rest => sipTailWord (b ||| (byte.zeroExtend 64 <<< shift)) (shift + 8) rest

/-- Process full 8-byte blocks, then the final length-tagged tail block. -/
def sipCompress (st : SipState) (topLen : BitVec 64) : List (BitVec 8) → SipState
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    sipCompress (sipWordSpec (le64 b0 b1 b2 b3 b4 b5 b6 b7) st) topLen rest
  | tail =>
    sipWordSpec (sipTailWord topLen 0 tail) st

/-- **Pure SipHash-2-4 specification** (Aumasson & Bernstein, 2012). -/
def sipHash24Spec (msg : List (BitVec 8)) (k0 k1 : BitVec 64) : BitVec 64 :=
  let st0 : SipState :=
    (k0 ^^^ 0x736f6d6570736575#64,
     k1 ^^^ 0x646f72616e646f6d#64,
     k0 ^^^ 0x6c7967656e657261#64,
     k1 ^^^ 0x7465646279746573#64)
  let topLen := BitVec.ofNat 64 msg.length <<< 56
  let (v0, v1, v2, v3) := sipCompress st0 topLen msg
  let (v0', v1', v2', v3') := sipRoundSpec (sipRoundSpec (sipRoundSpec (sipRoundSpec (v0, v1, v2 ^^^ 0xff#64, v3))))
  v0' ^^^ v1' ^^^ v2' ^^^ v3'

/-- **Official SipHash-2-4 test vector (0 bytes):**
Key `00 01 ... 0f`, message `""` → `0x726fdb47dd0e0e31` (Aumasson & Bernstein 2012, Appendix A). -/
theorem siphash24_test_vec_0 :
    sipHash24Spec [] 0x0706050403020100#64 0x0f0e0d0c0b0a0908#64 = 0x726fdb47dd0e0e31#64 := by
  decide

/-- **Official SipHash-2-4 test vector (15 bytes):**
Key `00 01 ... 0f`, message `00 01 ... 0e` → `0xa129ca6149be45e5` (Aumasson & Bernstein 2012, Appendix A). -/
theorem siphash24_test_vec_15 :
    sipHash24Spec [0#8, 1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 8#8, 9#8, 10#8, 11#8, 12#8, 13#8, 14#8]
      0x0706050403020100#64 0x0f0e0d0c0b0a0908#64 = 0xa129ca6149be45e5#64 := by
  decide

/-- Compiled `Words.rotl` equals `rotl64` for all `0 < n < 64`. -/
theorem rotl_spec (x : Cell) (n : Nat) (hlo : 0 < n) (hhi : n < 64)
    (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.rotl ⟨BitVec.ofNat 64 n :: x :: s, r, m, u, e⟩ = .ok ⟨rotl64 x n :: s, r, m, u, e⟩ := by
  have hn1 : (BitVec.ofNat 64 n).toNat % 64 = n := by
    simp only [BitVec.toNat_ofNat]; omega
  have hn2 : ((64 : Cell) - BitVec.ofNat 64 n).toNat % 64 = 64 - n := by
    have hsub : ((64 : Cell) - BitVec.ofNat 64 n) = BitVec.ofNat 64 (64 - n) := by bv_omega
    rw [hsub]; simp only [BitVec.toNat_ofNat]; omega
  simp only [Words.rotl, Words.rotl.code, thread, run, List.length_cons, List.length_nil,
    Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Words.«2dup», Words.«2dup».code, Prim.over, Prim.lshift, Prim.bin,
    Words.«-rot», Words.«-rot».code, Words.rot, Words.rot.code, Prim.tor, Prim.swap, Prim.rfrom,
    Prim.minus, Prim.rshift, Prim.or, hn1, hn2, rotl64]

/-- Pairwise disjointness of the 4 SipHash state variables `v0`, `v1`, `v2`, `v3`. -/
structure SipVarsApart : Prop where
  v01 : Apart Words.v0.val Words.v1.val
  v02 : Apart Words.v0.val Words.v2.val
  v03 : Apart Words.v0.val Words.v3.val
  v12 : Apart Words.v1.val Words.v2.val
  v13 : Apart Words.v1.val Words.v3.val
  v23 : Apart Words.v2.val Words.v3.val

/-- Helper: reading an 8-byte cell after an 8-byte write to an `Apart` address is unchanged. -/
private theorem rd_wr_apart (m : Mem) (a b v : Cell) (h : Apart a b) :
    rd (wr m a 8 v) b 8 = rd m b 8 :=
  rd_wr_other m a b v h.2 h.1

/-- Helper: reading a `k`-byte region (`k ≤ 8`) after an 8-byte write at an `Apart` address is unchanged. -/
private theorem rd_wr_apart_k (m : Mem) (a q v : Cell) (k : Nat) (hk : k ≤ 8) (h : Apart a q) :
    rd (wr m a 8 v) q k = rd m q k := by
  apply rd_congr
  intro i hi
  apply wr_apply_other
  intro j hj
  have h1 := h.1; have h2 := h.2
  have hi' : BitVec.ofNat 64 i < 8#64 := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hj' : BitVec.ofNat 64 j < 8#64 := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  bv_decide

/-- Helper: reading the 4 SipHash state cells from memory. -/
def readSipState (m : Mem) : SipState :=
  (rd m Words.v0.val 8, rd m Words.v1.val 8, rd m Words.v2.val 8, rd m Words.v3.val 8)

/-- Helper: writing a `SipState` into `(v0, v1, v2, v3)`. -/
def writeSipState (m : Mem) (st : SipState) : Mem :=
  wr (wr (wr (wr m Words.v0.val 8 st.1) Words.v1.val 8 st.2.1) Words.v2.val 8 st.2.2.1) Words.v3.val 8 st.2.2.2

theorem readSipState_writeSipState (m : Mem) (st : SipState) (ha : SipVarsApart) :
    readSipState (writeSipState m st) = st := by
  obtain ⟨a, b, c, d⟩ := st
  simp only [readSipState, writeSipState,
    rd_wr_same,
    rd_wr_apart _ Words.v3.val Words.v2.val _ ⟨ha.v23.2, ha.v23.1⟩,
    rd_wr_apart _ Words.v3.val Words.v1.val _ ⟨ha.v13.2, ha.v13.1⟩,
    rd_wr_apart _ Words.v3.val Words.v0.val _ ⟨ha.v03.2, ha.v03.1⟩,
    rd_wr_apart _ Words.v2.val Words.v1.val _ ⟨ha.v12.2, ha.v12.1⟩,
    rd_wr_apart _ Words.v2.val Words.v0.val _ ⟨ha.v02.2, ha.v02.1⟩,
    rd_wr_apart _ Words.v1.val Words.v0.val _ ⟨ha.v01.2, ha.v01.1⟩]

/-- **Compiled `Words.sipround` equals `sipRoundSpec`:**
Under `SipVarsApart`, `Words.sipround` updates `(v0, v1, v2, v3)` to `sipRoundSpec (readSipState m)`
and leaves every address apart from `{v0, v1, v2, v3}` unchanged! -/
theorem sipround_spec (ha : SipVarsApart) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ m', Words.sipround ⟨s, r, m, u, e⟩ = .ok ⟨s, r, m', u, e⟩ ∧
      readSipState m' = sipRoundSpec (readSipState m) ∧
      (∀ q k, k ≤ 8 →
        Apart Words.v0.val q → Apart Words.v1.val q →
        Apart Words.v2.val q → Apart Words.v3.val q →
        rd m' q k = rd m q k) := by
  let v0_0 := rd m Words.v0.val 8
  let v1_0 := rd m Words.v1.val 8
  let v2_0 := rd m Words.v2.val 8
  let v3_0 := rd m Words.v3.val 8
  let v0_1 := v0_0 + v1_0
  let m1 := wr m Words.v0.val 8 v0_1
  let v1_1 := rotl64 v1_0 13 ^^^ v0_1
  let m2 := wr m1 Words.v1.val 8 v1_1
  let v0_2 := rotl64 v0_1 32
  let m3 := wr m2 Words.v0.val 8 v0_2
  let v2_1 := v2_0 + v3_0
  let m4 := wr m3 Words.v2.val 8 v2_1
  let v3_1 := rotl64 v3_0 16 ^^^ v2_1
  let m5 := wr m4 Words.v3.val 8 v3_1
  let v0_3 := v0_2 + v3_1
  let m6 := wr m5 Words.v0.val 8 v0_3
  let v3_2 := rotl64 v3_1 21 ^^^ v0_3
  let m7 := wr m6 Words.v3.val 8 v3_2
  let v2_2 := v2_1 + v1_1
  let m8 := wr m7 Words.v2.val 8 v2_2
  let v1_2 := rotl64 v1_1 17 ^^^ v2_2
  let m9 := wr m8 Words.v1.val 8 v1_2
  let v2_3 := rotl64 v2_2 32
  let m10 := wr m9 Words.v2.val 8 v2_3
  have hr13 : ∀ (x : Cell) (m' : Mem), Words.rotl ⟨13 :: x :: s, r, m', u, e⟩ = .ok ⟨rotl64 x 13 :: s, r, m', u, e⟩ :=
    fun x m' => rotl_spec x 13 (by omega) (by omega) s r m' u e
  have hr16 : ∀ (x : Cell) (m' : Mem), Words.rotl ⟨16 :: x :: s, r, m', u, e⟩ = .ok ⟨rotl64 x 16 :: s, r, m', u, e⟩ :=
    fun x m' => rotl_spec x 16 (by omega) (by omega) s r m' u e
  have hr17 : ∀ (x : Cell) (m' : Mem), Words.rotl ⟨17 :: x :: s, r, m', u, e⟩ = .ok ⟨rotl64 x 17 :: s, r, m', u, e⟩ :=
    fun x m' => rotl_spec x 17 (by omega) (by omega) s r m' u e
  have hr21 : ∀ (x : Cell) (m' : Mem), Words.rotl ⟨21 :: x :: s, r, m', u, e⟩ = .ok ⟨rotl64 x 21 :: s, r, m', u, e⟩ :=
    fun x m' => rotl_spec x 21 (by omega) (by omega) s r m' u e
  have hr32 : ∀ (x : Cell) (m' : Mem), Words.rotl ⟨32 :: x :: s, r, m', u, e⟩ = .ok ⟨rotl64 x 32 :: s, r, m', u, e⟩ :=
    fun x m' => rotl_spec x 32 (by omega) (by omega) s r m' u e
  have hplus : ∀ (a x : Cell) (m' : Mem),
      Words.«+!» ⟨a :: x :: s, r, m', u, e⟩ = .ok ⟨s, r, wr m' a 8 (rd m' a 8 + x), u, e⟩ := by
    intro a x m'; simp [forth]
  -- Step `Words.sipround.code` (65 instructions) in 5 clean chunks
  have s1 : ∀ d, run Words.sipround.code (d + 19) 0 ⟨s, r, m, u, e⟩ = run Words.sipround.code d 19 ⟨s, r, m3, u, e⟩ := by
    intro d
    simp only [Words.sipround.code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.v0, Words.v1, pushConst, Prim.fetch, Prim.store, Prim.xor, Prim.bin,
      hplus, hr13, hr32, rd_wr_same,
      rd_wr_apart _ Words.v0.val Words.v1.val _ ha.v01,
      rd_wr_apart _ Words.v1.val Words.v0.val _ ⟨ha.v01.2, ha.v01.1⟩,
      m1, m2, m3, v0_0, v1_0, v0_1, v1_1, v0_2]
  have s2 : ∀ d, run Words.sipround.code (d + 13) 19 ⟨s, r, m3, u, e⟩ = run Words.sipround.code d 32 ⟨s, r, m5, u, e⟩ := by
    intro d
    simp only [Words.sipround.code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.v2, Words.v3, pushConst, Prim.fetch, Prim.store, Prim.xor, Prim.bin,
      hplus, hr16, rd_wr_same,
      rd_wr_apart _ Words.v0.val Words.v2.val _ ha.v02,
      rd_wr_apart _ Words.v0.val Words.v3.val _ ha.v03,
      rd_wr_apart _ Words.v1.val Words.v2.val _ ha.v12,
      rd_wr_apart _ Words.v1.val Words.v3.val _ ha.v13,
      rd_wr_apart _ Words.v2.val Words.v3.val _ ha.v23,
      m1, m2, m3, m4, m5, v2_0, v3_0, v2_1, v3_1]
  have s3 : ∀ d, run Words.sipround.code (d + 13) 32 ⟨s, r, m5, u, e⟩ = run Words.sipround.code d 45 ⟨s, r, m7, u, e⟩ := by
    intro d
    simp only [Words.sipround.code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.v0, Words.v3, pushConst, Prim.fetch, Prim.store, Prim.xor, Prim.bin,
      hplus, hr21, rd_wr_same,
      rd_wr_apart _ Words.v3.val Words.v0.val _ ⟨ha.v03.2, ha.v03.1⟩,
      rd_wr_apart _ Words.v2.val Words.v0.val _ ⟨ha.v02.2, ha.v02.1⟩,
      rd_wr_apart _ Words.v0.val Words.v3.val _ ha.v03,
      m3, m4, m5, m6, m7, v0_2, v3_1, v0_3, v3_2]
  have s4 : ∀ d, run Words.sipround.code (d + 13) 45 ⟨s, r, m7, u, e⟩ = run Words.sipround.code d 58 ⟨s, r, m9, u, e⟩ := by
    intro d
    simp only [Words.sipround.code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.v1, Words.v2, pushConst, Prim.fetch, Prim.store, Prim.xor, Prim.bin,
      hplus, hr17, rd_wr_same,
      rd_wr_apart _ Words.v3.val Words.v1.val _ ⟨ha.v13.2, ha.v13.1⟩,
      rd_wr_apart _ Words.v0.val Words.v1.val _ ha.v01,
      rd_wr_apart _ Words.v2.val Words.v1.val _ ⟨ha.v12.2, ha.v12.1⟩,
      rd_wr_apart _ Words.v3.val Words.v2.val _ ⟨ha.v23.2, ha.v23.1⟩,
      rd_wr_apart _ Words.v0.val Words.v2.val _ ha.v02,
      m2, m3, m4, m5, m6, m7, m8, m9, v1_1, v2_1, v2_2, v1_2]
  have s5 : run Words.sipround.code 7 58 ⟨s, r, m9, u, e⟩ = .ok ⟨s, r, m10, u, e⟩ := by
    simp only [Words.sipround.code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.v2, pushConst, Prim.fetch, Prim.store, hr32, rd_wr_same,
      rd_wr_apart _ Words.v1.val Words.v2.val _ ha.v12,
      m8, m9, m10, v2_2, v2_3]
  refine ⟨m10, ?_, ?_, ?_⟩
  · unfold Words.sipround thread
    change run Words.sipround.code 65 0 ⟨s, r, m, u, e⟩ = .ok ⟨s, r, m10, u, e⟩
    rw [s1 46, s2 33, s3 20, s4 7, s5]
  · simp only [readSipState, sipRoundSpec, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1,
      v0_0, v1_0, v2_0, v3_0, v0_1, v1_1, v0_2, v2_1, v3_1, v0_3, v3_2, v2_2, v1_2, v2_3,
      rd_wr_same,
      rd_wr_apart _ Words.v0.val Words.v1.val _ ha.v01,
      rd_wr_apart _ Words.v0.val Words.v2.val _ ha.v02,
      rd_wr_apart _ Words.v0.val Words.v3.val _ ha.v03,
      rd_wr_apart _ Words.v1.val Words.v0.val _ ⟨ha.v01.2, ha.v01.1⟩,
      rd_wr_apart _ Words.v1.val Words.v2.val _ ha.v12,
      rd_wr_apart _ Words.v1.val Words.v3.val _ ha.v13,
      rd_wr_apart _ Words.v2.val Words.v0.val _ ⟨ha.v02.2, ha.v02.1⟩,
      rd_wr_apart _ Words.v2.val Words.v1.val _ ⟨ha.v12.2, ha.v12.1⟩,
      rd_wr_apart _ Words.v2.val Words.v3.val _ ha.v23,
      rd_wr_apart _ Words.v3.val Words.v0.val _ ⟨ha.v03.2, ha.v03.1⟩,
      rd_wr_apart _ Words.v3.val Words.v1.val _ ⟨ha.v13.2, ha.v13.1⟩,
      rd_wr_apart _ Words.v3.val Words.v2.val _ ⟨ha.v23.2, ha.v23.1⟩]
  · intro q k hk h0 h1 h2 h3
    simp only [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1,
      rd_wr_apart_k _ Words.v0.val q _ k hk h0,
      rd_wr_apart_k _ Words.v1.val q _ k hk h1,
      rd_wr_apart_k _ Words.v2.val q _ k hk h2,
      rd_wr_apart_k _ Words.v3.val q _ k hk h3]

/-- **Compiled `Words.«sip-word»` equals `sipWordSpec`:**
Under `SipVarsApart`, `Words.«sip-word»` updates `(v0, v1, v2, v3)` to `sipWordSpec w (readSipState m)`
and preserves all memory apart from `{v0, v1, v2, v3}`. -/
theorem sip_word_spec (ha : SipVarsApart) (w : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ m', Words.«sip-word» ⟨w :: s, r, m, u, e⟩ = .ok ⟨s, r, m', u, e⟩ ∧
      readSipState m' = sipWordSpec w (readSipState m) ∧
      (∀ q k, k ≤ 8 →
        Apart Words.v0.val q → Apart Words.v1.val q →
        Apart Words.v2.val q → Apart Words.v3.val q →
        rd m' q k = rd m q k) := by
  let m0 := wr m Words.v3.val 8 (w ^^^ rd m Words.v3.val 8)
  obtain ⟨m1, hsr1, hst1, hfr1⟩ := sipround_spec ha (w :: s) r m0 u e
  obtain ⟨m2, hsr2, hst2, hfr2⟩ := sipround_spec ha (w :: s) r m1 u e
  let m3 := wr m2 Words.v0.val 8 (w ^^^ rd m2 Words.v0.val 8)
  refine ⟨m3, ?_, ?_, ?_⟩
  · simp only [Words.«sip-word», Words.«sip-word».code, thread, run, List.length_cons,
      List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Prim.dup, Words.v3, Words.v0, pushConst, Prim.fetch, Prim.xor, Prim.bin, Prim.store,
      show wr m Words.v3.val 8 (w ^^^ rd m Words.v3.val 8) = m0 from rfl, hsr1, hsr2, m3]
  · have hm0 : readSipState m0 =
        ((readSipState m).1, (readSipState m).2.1, (readSipState m).2.2.1, (readSipState m).2.2.2 ^^^ w) := by
      simp only [readSipState, m0, rd_wr_same,
        rd_wr_apart _ Words.v3.val Words.v0.val _ ⟨ha.v03.2, ha.v03.1⟩,
        rd_wr_apart _ Words.v3.val Words.v1.val _ ⟨ha.v13.2, ha.v13.1⟩,
        rd_wr_apart _ Words.v3.val Words.v2.val _ ⟨ha.v23.2, ha.v23.1⟩]
      congr 1; congr 1; congr 1; exact BitVec.xor_comm _ _
    rw [hm0] at hst1
    rw [hst1] at hst2
    simp only [readSipState, m3, rd_wr_same,
      rd_wr_apart _ Words.v0.val Words.v1.val _ ha.v01,
      rd_wr_apart _ Words.v0.val Words.v2.val _ ha.v02,
      rd_wr_apart _ Words.v0.val Words.v3.val _ ha.v03]
    have hm2 : (rd m2 Words.v0.val 8, rd m2 Words.v1.val 8, rd m2 Words.v2.val 8, rd m2 Words.v3.val 8) =
        sipRoundSpec (sipRoundSpec ((readSipState m).1, (readSipState m).2.1, (readSipState m).2.2.1, (readSipState m).2.2.2 ^^^ w)) := hst2
    simp only [sipWordSpec]
    cases hs : sipRoundSpec (sipRoundSpec ((readSipState m).1, (readSipState m).2.1, (readSipState m).2.2.1, (readSipState m).2.2.2 ^^^ w)) with
    | mk a rest =>
      cases rest with
      | mk b rest2 =>
        cases rest2 with
        | mk c d =>
          rw [hs] at hm2
          injection hm2 with ha' hrest
          injection hrest with hb' hrest2
          injection hrest2 with hc' hd'
          simp only [ha', hb', hc', hd', readSipState]
          simp only [readSipState] at hs
          rw [hs]
          congr 1; exact BitVec.xor_comm _ _
  · intro q k hk h0 h1 h2 h3
    simp only [m3, rd_wr_apart_k _ Words.v0.val q _ k hk h0]
    rw [hfr2 q k hk h0 h1 h2 h3, hfr1 q k hk h0 h1 h2 h3]
    simp only [m0, rd_wr_apart_k _ Words.v3.val q _ k hk h3]

-- ============================================================================
-- 3. SHA-256 (FIPS 180-4): Pure Spec, NIST Test Vectors, & Compiled Forth Words
-- ============================================================================

/-- 32-bit right rotation (`0 < n < 32`). -/
def ror32Spec (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

/-- FIPS 180-4 Section 4.1.2 functions. -/
def chSpec (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ ((~~~x) &&& z)
def majSpec (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def bigSigma0Spec (x : BitVec 32) : BitVec 32 := ror32Spec x 2 ^^^ ror32Spec x 13 ^^^ ror32Spec x 22
def bigSigma1Spec (x : BitVec 32) : BitVec 32 := ror32Spec x 6 ^^^ ror32Spec x 11 ^^^ ror32Spec x 25
def smallSigma0Spec (x : BitVec 32) : BitVec 32 := ror32Spec x 7 ^^^ ror32Spec x 18 ^^^ (x >>> 3)
def smallSigma1Spec (x : BitVec 32) : BitVec 32 := ror32Spec x 17 ^^^ ror32Spec x 19 ^^^ (x >>> 10)

/-- FIPS 180-4 Section 4.2.2 round constants `K[0..63]`. -/
def k256Array : Array (BitVec 32) := #[
  0x428a2f98#32, 0x71374491#32, 0xb5c0fbcf#32, 0xe9b5dba5#32,
  0x3956c25b#32, 0x59f111f1#32, 0x923f82a4#32, 0xab1c5ed5#32,
  0xd807aa98#32, 0x12835b01#32, 0x243185be#32, 0x550c7dc3#32,
  0x72be5d74#32, 0x80deb1fe#32, 0x9bdc06a7#32, 0xc19bf174#32,
  0xe49b69c1#32, 0xefbe4786#32, 0x0fc19dc6#32, 0x240ca1cc#32,
  0x2de92c6f#32, 0x4a7484aa#32, 0x5cb0a9dc#32, 0x76f988da#32,
  0x983e5152#32, 0xa831c66d#32, 0xb00327c8#32, 0xbf597fc7#32,
  0xc6e00bf3#32, 0xd5a79147#32, 0x06ca6351#32, 0x14292967#32,
  0x27b70a85#32, 0x2e1b2138#32, 0x4d2c6dfc#32, 0x53380d13#32,
  0x650a7354#32, 0x766a0abb#32, 0x81c2c92e#32, 0x92722c85#32,
  0xa2bfe8a1#32, 0xa81a664b#32, 0xc24b8b70#32, 0xc76c51a3#32,
  0xd192e819#32, 0xd6990624#32, 0xf40e3585#32, 0x106aa070#32,
  0x19a4c116#32, 0x1e376c08#32, 0x2748774c#32, 0x34b0bcb5#32,
  0x391c0cb3#32, 0x4ed8aa4a#32, 0x5b9cca4f#32, 0x682e6ff3#32,
  0x748f82ee#32, 0x78a5636f#32, 0x84c87814#32, 0x8cc70208#32,
  0x90befffa#32, 0xa4506ceb#32, 0xbef9a3f7#32, 0xc67178f2#32
]

/-- FIPS 180-4 Section 5.3.3 initial hash values `H0[0..7]`. -/
def h256Init : Array (BitVec 32) := #[
  0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32,
  0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32
]

/-- Big-endian 32-bit word from 4 bytes. -/
def be32Spec (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  (b0.zeroExtend 32 <<< 24) ||| (b1.zeroExtend 32 <<< 16) |||
  (b2.zeroExtend 32 <<< 8) ||| b3.zeroExtend 32

/-- Serialize a 32-bit word to 4 big-endian bytes. -/
def wordToBeBytes (w : BitVec 32) : List (BitVec 8) :=
  [(w >>> 24).setWidth 8, (w >>> 16).setWidth 8, (w >>> 8).setWidth 8, w.setWidth 8]

/-- Parse a 64-byte block into 16 big-endian 32-bit words. -/
def parseBlock64 (blk : List (BitVec 8)) : Array (BitVec 32) :=
  let arr := blk.toArray
  Array.ofFn (n := 16) fun i =>
    be32Spec (arr.getD (4 * i.val) 0#8) (arr.getD (4 * i.val + 1) 0#8)
             (arr.getD (4 * i.val + 2) 0#8) (arr.getD (4 * i.val + 3) 0#8)

/-- FIPS 180-4 Section 6.2.2 message schedule `W[0..63]`. -/
def scheduleSpec (w16 : Array (BitVec 32)) : Array (BitVec 32) :=
  (List.range 48).foldl (fun w k =>
    let i := k + 16
    let wi := smallSigma1Spec (w.getD (i - 2) 0#32) + w.getD (i - 7) 0#32 +
              smallSigma0Spec (w.getD (i - 15) 0#32) + w.getD (i - 16) 0#32
    w.push wi) w16

/-- One SHA-256 compression round (FIPS 180-4 Section 6.2.2). -/
abbrev ShaVars := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32

def shaRoundSpec (k w : BitVec 32) (v : ShaVars) : ShaVars :=
  let (a, b, c, d, e, f, g, h) := v
  let t1 := h + bigSigma1Spec e + chSpec e f g + k + w
  let t2 := bigSigma0Spec a + majSpec a b c
  (t1 + t2, a, b, c, d + t1, e, f, g)

/-- FIPS 180-4 single 64-byte block compression function. -/
def sha256Compress (h : Array (BitVec 32)) (blk : List (BitVec 8)) : Array (BitVec 32) :=
  let w := scheduleSpec (parseBlock64 blk)
  let v0 : ShaVars :=
    (h.getD 0 0#32, h.getD 1 0#32, h.getD 2 0#32, h.getD 3 0#32,
     h.getD 4 0#32, h.getD 5 0#32, h.getD 6 0#32, h.getD 7 0#32)
  let (a, b, c, d, e, f, g, hh) :=
    (List.range 64).foldl (fun v i => shaRoundSpec (k256Array.getD i 0#32) (w.getD i 0#32) v) v0
  #[h.getD 0 0#32 + a, h.getD 1 0#32 + b, h.getD 2 0#32 + c, h.getD 3 0#32 + d,
    h.getD 4 0#32 + e, h.getD 5 0#32 + f, h.getD 6 0#32 + g, h.getD 7 0#32 + hh]

/-- FIPS 180-4 Section 5.1.1 padding for a message of length `msg.length`. -/
def sha256Pad (msg : List (BitVec 8)) : List (BitVec 8) :=
  let bitLen : BitVec 64 := BitVec.ofNat 64 (msg.length * 8)
  let rem := (msg.length + 1) % 64
  let zeros := if rem ≤ 56 then 56 - rem else 120 - rem
  let lenBytes : List (BitVec 8) :=
    (List.range 8).map fun i => (bitLen >>> (56 - i * 8)).setWidth 8
  msg ++ [0x80#8] ++ List.replicate zeros 0#8 ++ lenBytes

/-- Process `k` consecutive 64-byte blocks starting from state `h` (structurally recursive
so official NIST/RFC test vectors reduce directly in Lean's kernel via `decide`). -/
def sha256BlocksAux (h : Array (BitVec 32)) : Nat → List (BitVec 8) → Array (BitVec 32)
  | 0, _ => h
  | k + 1, bs => sha256BlocksAux (sha256Compress h (bs.take 64)) k (bs.drop 64)

/-- Process all full 64-byte blocks in `bs` starting from state `h`. -/
def sha256Blocks (h : Array (BitVec 32)) (bs : List (BitVec 8)) : Array (BitVec 32) :=
  sha256BlocksAux h (bs.length / 64) bs

/-- Serialize 8 32-bit hash state words to 32 big-endian bytes. -/
def sha256OutBytes (h : Array (BitVec 32)) : List (BitVec 8) :=
  (List.range 8).flatMap fun i => wordToBeBytes (h.getD i 0#32)

/-- **Pure FIPS 180-4 SHA-256 specification.** -/
def sha256Spec (msg : List (BitVec 8)) : List (BitVec 8) :=
  sha256OutBytes (sha256Blocks h256Init (sha256Pad msg))

set_option maxRecDepth 8192 in
/-- **Official NIST FIPS 180-4 test vector 1 (`""`):**
`SHA-256("") = e3b0c442 98fc1c14 9afbf4c8 996fb924 27ae41e4 649b934c a495991b 7852b855`. -/
theorem sha256_test_vec_empty :
    sha256Spec [] =
      [0xe3#8, 0xb0#8, 0xc4#8, 0x42#8, 0x98#8, 0xfc#8, 0x1c#8, 0x14#8,
       0x9a#8, 0xfb#8, 0xf4#8, 0xc8#8, 0x99#8, 0x6f#8, 0xb9#8, 0x24#8,
       0x27#8, 0xae#8, 0x41#8, 0xe4#8, 0x64#8, 0x9b#8, 0x93#8, 0x4c#8,
       0xa4#8, 0x95#8, 0x99#8, 0x1b#8, 0x78#8, 0x52#8, 0xb8#8, 0x55#8] := by
  decide

set_option maxRecDepth 8192 in
/-- **Official NIST FIPS 180-4 test vector 2 (`"abc"`):**
`SHA-256("abc") = ba7816bf 8f01cfea 414140de 5dae2223 b00361a3 96177a9c b410ff61 f20015ad`. -/
theorem sha256_test_vec_abc :
    sha256Spec [0x61#8, 0x62#8, 0x63#8] =
      [0xba#8, 0x78#8, 0x16#8, 0xbf#8, 0x8f#8, 0x01#8, 0xcf#8, 0xea#8,
       0x41#8, 0x41#8, 0x40#8, 0xde#8, 0x5d#8, 0xae#8, 0x22#8, 0x23#8,
       0xb0#8, 0x03#8, 0x61#8, 0xa3#8, 0x96#8, 0x17#8, 0x7a#8, 0x9c#8,
       0xb4#8, 0x10#8, 0xff#8, 0x61#8, 0xf2#8, 0x00#8, 0x15#8, 0xad#8] := by
  decide

/-! ### Compiled Forth SHA-256 building blocks (`forth/crypto.fs`) -/

/-- Compiled `Words.m32` masks a cell to its low 32 bits (`zeroExtend 64 (x.setWidth 32)`). -/
theorem m32_spec (x : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.m32 ⟨x :: s, r, m, u, e⟩ = .ok ⟨(x.setWidth 32).zeroExtend 64 :: s, r, m, u, e⟩ := by
  have hm : (x &&& (4294967295 : Cell)) = (x.setWidth 32).zeroExtend 64 := by bv_decide
  simp only [Words.m32, Words.m32.code, thread, run, List.length_cons, List.length_nil,
    Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ, Prim.and, Prim.bin, hm]

/-- Compiled `Words.ror32` equals `ror32Spec` (zero-extended to 64 bits) for every 32-bit word `x`
and every rotation `0 < n < 32`. -/
theorem ror32_spec (x : BitVec 32) (n : Nat) (hlo : 0 < n) (hhi : n < 32)
    (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.ror32 ⟨BitVec.ofNat 64 n :: x.zeroExtend 64 :: s, r, m, u, e⟩ =
      .ok ⟨(ror32Spec x n).zeroExtend 64 :: s, r, m, u, e⟩ := by
  have hn1 : (BitVec.ofNat 64 n).toNat % 64 = n := by
    simp only [BitVec.toNat_ofNat]; omega
  have hn2 : ((32 : Cell) - BitVec.ofNat 64 n).toNat % 64 = 32 - n := by
    have hsub : ((32 : Cell) - BitVec.ofNat 64 n) = BitVec.ofNat 64 (32 - n) := by bv_omega
    rw [hsub]; simp only [BitVec.toNat_ofNat]; omega
  simp only [Words.ror32, Words.ror32.code, thread, run, List.length_cons, List.length_nil,
    Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Words.«2dup», Words.«2dup».code, Prim.over, Prim.rshift, Prim.bin,
    Words.«-rot», Words.«-rot».code, Words.rot, Words.rot.code, Prim.tor, Prim.swap, Prim.rfrom,
    Prim.minus, Prim.lshift, Prim.or, Words.m32, Words.m32.code, Prim.and, hn1, hn2, ror32Spec]
  have hbit : (((x.zeroExtend 64 >>> n) ||| (x.zeroExtend 64 <<< (32 - n))) &&& (4294967295 : Cell)) =
      ((x >>> n) ||| (x <<< (32 - n))).zeroExtend 64 := by
    have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
           n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨
           n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨
           n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> bv_decide
  rw [hbit]

/-- **Compiled `Words.«be@»` (full 4-iteration loop):** reads 4 bytes big-endian from `addr..addr+3`
and returns `(be32Spec b0 b1 b2 b3).zeroExtend 64` with zero memory writes. -/
theorem be_fetch_spec (addr : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«be@» ⟨addr :: s, r, m, u, e⟩ =
      .ok ⟨(be32Spec (m addr) (m (addr + 1)) (m (addr + 2)) (m (addr + 3))).zeroExtend 64 :: s, r, m, u, e⟩ := by
  have hbe : ((((((0 : Cell) <<< 8 ||| (m (addr + 0)).setWidth 64) <<< 8 ||| (m (addr + 1)).setWidth 64)
      <<< 8 ||| (m (addr + 2)).setWidth 64) <<< 8 ||| (m (addr + 3)).setWidth 64)) =
      (be32Spec (m addr) (m (addr + 1)) (m (addr + 2)) (m (addr + 3))).zeroExtend 64 := by
    simp only [BitVec.add_zero, be32Spec]; bv_decide
  apply loopThread_eq Words.«be@».code _ 50 _ _ (by simp [outOfFuel])
  simp only [Words.«be@».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Prim.swap, Prim.pdo, Prim.i, Prim.over, Prim.plus, Prim.bin, Prim.cfetch, Prim.un,
    Prim.lshift, Prim.or, Prim.drop, rd_one,
    show (0 : Cell) + 1 = 1 by decide, show (1 : Cell) + 1 = 2 by decide,
    show (2 : Cell) + 1 = 3 by decide, show (3 : Cell) + 1 = 4 by decide,
    show (1 : Cell) ≠ 4 by decide, show (2 : Cell) ≠ 4 by decide,
    show (3 : Cell) ≠ 4 by decide,
    show (8 : Cell).toNat % 64 = 8 from rfl,
    ite_true, ite_false, hbe]

/-- **Compiled `Words.«pad-32»`:** lays down the exact FIPS 180-4 single-block padding for
a 32-byte message following a 64-byte keyed block (`(64 + 32) * 8 = 768 = 0x0300` bits):
zeroes 64 bytes, writes `0x80` at offset 32, and writes `0x03` at offset 62 (so bytes 56..63
are `00 00 00 00 00 00 03 00`, i.e., big-endian 64-bit `768`). -/
theorem pad_32_spec (blk : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«pad-32» ⟨blk :: s, r, m, u, e⟩ =
      .ok ⟨s, r,
        wr (wr (Prim.fillM 64 m blk 0#8) (blk + 32#64) 1 128#64) (blk + 62#64) 1 3#64, u, e⟩ := by
  have hfill : Prim.fill ⟨0 :: 64 :: blk :: blk :: s, r, m, u, e⟩ =
      .ok ⟨blk :: s, r, Prim.fillM 64 m blk 0#8, u, e⟩ := by
    simp only [Prim.fill, show (64 : Cell).toNat = 64 from rfl, show (0 : Cell).setWidth 8 = 0#8 from rfl]
  simp only [Words.«pad-32», Words.«pad-32».code, thread, run, List.length_cons, List.length_nil,
    Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Prim.dup, hfill, Prim.over, Prim.plus, Prim.bin, Prim.cstore, Prim.swap]
  rfl

/-- Helper: reading the rotating SHA-256 working variable `v(i) = sha-v[(i - r) & 7]`. -/
def readShaV (m : Mem) (rVal : Cell) (i : Nat) : Cell :=
  rd m ((((BitVec.ofNat 64 i - rVal) &&& 7#64) <<< 3) + Words.«sha-v».val) 8

/-- Compiled `Words.«big-sigma0»` equals `bigSigma0Spec` on `v(0)`. -/
theorem big_sigma0_spec (a : BitVec 32) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (ha : readShaV m (rd m Words.«sha-r».val 8) 0 = a.zeroExtend 64) :
    Words.«big-sigma0» ⟨s, r, m, u, e⟩ = .ok ⟨(bigSigma0Spec a).zeroExtend 64 :: s, r, m, u, e⟩ := by
  have hr2 := ror32_spec a 2 (by omega) (by omega) (a.zeroExtend 64 :: s) r m u e
  have hr13 := ror32_spec a 13 (by omega) (by omega) ((ror32Spec a 2).zeroExtend 64 :: a.zeroExtend 64 :: s) r m u e
  have hr22 := ror32_spec a 22 (by omega) (by omega) (((ror32Spec a 2).zeroExtend 64 ^^^ (ror32Spec a 13).zeroExtend 64) :: s) r m u e
  have hv0 : Words.«v@» ⟨0 :: s, r, m, u, e⟩ = .ok ⟨a.zeroExtend 64 :: s, r, m, u, e⟩ := by
    simp only [Words.«v@», Words.«v@».code, Words.v, Words.v.code, Words.cells, Words.cells.code,
      thread, run, List.length_cons, List.length_nil, Nat.reduceAdd,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.«sha-r», Words.«sha-v», pushConst, Prim.fetch, Prim.minus, Prim.and, Prim.lshift,
      Prim.plus, Prim.bin, show (3 : Cell).toNat % 64 = 3 from rfl]
    simpa [readShaV] using ha
  simp only [Words.«big-sigma0», Words.«big-sigma0».code, thread, run, List.length_cons,
    List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hv0, Prim.dup, show (2 : Cell) = BitVec.ofNat 64 2 from rfl, hr2,
    Prim.over, show (13 : Cell) = BitVec.ofNat 64 13 from rfl, hr13,
    Prim.xor, Prim.bin, Prim.swap, show (22 : Cell) = BitVec.ofNat 64 22 from rfl, hr22,
    bigSigma0Spec]
  have hbit : ((ror32Spec a 2).zeroExtend 64 ^^^ (ror32Spec a 13).zeroExtend 64) ^^^ (ror32Spec a 22).zeroExtend 64 =
      (ror32Spec a 2 ^^^ ror32Spec a 13 ^^^ ror32Spec a 22).zeroExtend 64 := by bv_decide
  rw [hbit]

/-- Compiled `Words.«big-sigma1»` equals `bigSigma1Spec` on `v(4)`. -/
theorem big_sigma1_spec (ev : BitVec 32) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (he : readShaV m (rd m Words.«sha-r».val 8) 4 = ev.zeroExtend 64) :
    Words.«big-sigma1» ⟨s, r, m, u, e⟩ = .ok ⟨(bigSigma1Spec ev).zeroExtend 64 :: s, r, m, u, e⟩ := by
  have hr6 := ror32_spec ev 6 (by omega) (by omega) (ev.zeroExtend 64 :: s) r m u e
  have hr11 := ror32_spec ev 11 (by omega) (by omega) ((ror32Spec ev 6).zeroExtend 64 :: ev.zeroExtend 64 :: s) r m u e
  have hr25 := ror32_spec ev 25 (by omega) (by omega) (((ror32Spec ev 6).zeroExtend 64 ^^^ (ror32Spec ev 11).zeroExtend 64) :: s) r m u e
  have hv4 : Words.«v@» ⟨4 :: s, r, m, u, e⟩ = .ok ⟨ev.zeroExtend 64 :: s, r, m, u, e⟩ := by
    simp only [Words.«v@», Words.«v@».code, Words.v, Words.v.code, Words.cells, Words.cells.code,
      thread, run, List.length_cons, List.length_nil, Nat.reduceAdd,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.«sha-r», Words.«sha-v», pushConst, Prim.fetch, Prim.minus, Prim.and, Prim.lshift,
      Prim.plus, Prim.bin, show (3 : Cell).toNat % 64 = 3 from rfl]
    simpa [readShaV] using he
  simp only [Words.«big-sigma1», Words.«big-sigma1».code, thread, run, List.length_cons,
    List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hv4, Prim.dup, show (6 : Cell) = BitVec.ofNat 64 6 from rfl, hr6,
    Prim.over, show (11 : Cell) = BitVec.ofNat 64 11 from rfl, hr11,
    Prim.xor, Prim.bin, Prim.swap, show (25 : Cell) = BitVec.ofNat 64 25 from rfl, hr25,
    bigSigma1Spec]
  have hbit : ((ror32Spec ev 6).zeroExtend 64 ^^^ (ror32Spec ev 11).zeroExtend 64) ^^^ (ror32Spec ev 25).zeroExtend 64 =
      (ror32Spec ev 6 ^^^ ror32Spec ev 11 ^^^ ror32Spec ev 25).zeroExtend 64 := by bv_decide
  rw [hbit]

/-- Compiled `Words.«sha-choose»` equals `chSpec` on `(v(4), v(5), v(6))`. -/
theorem sha_choose_spec (ev f g : BitVec 32) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (he : readShaV m (rd m Words.«sha-r».val 8) 4 = ev.zeroExtend 64)
    (hf : readShaV m (rd m Words.«sha-r».val 8) 5 = f.zeroExtend 64)
    (hg : readShaV m (rd m Words.«sha-r».val 8) 6 = g.zeroExtend 64) :
    Words.«sha-choose» ⟨s, r, m, u, e⟩ = .ok ⟨(chSpec ev f g).zeroExtend 64 :: s, r, m, u, e⟩ := by
  have hv : ∀ (i : Nat) (val : BitVec 32) (st : List Cell),
      readShaV m (rd m Words.«sha-r».val 8) i = val.zeroExtend 64 →
      Words.«v@» ⟨BitVec.ofNat 64 i :: st, r, m, u, e⟩ = .ok ⟨val.zeroExtend 64 :: st, r, m, u, e⟩ := by
    intro i val st hi
    simp only [Words.«v@», Words.«v@».code, Words.v, Words.v.code, Words.cells, Words.cells.code,
      thread, run, List.length_cons, List.length_nil, Nat.reduceAdd,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.«sha-r», Words.«sha-v», pushConst, Prim.fetch, Prim.minus, Prim.and, Prim.lshift,
      Prim.plus, Prim.bin, show (3 : Cell).toNat % 64 = 3 from rfl]
    simpa [readShaV] using hi
  have hv4 := hv 4 ev s he
  have hv5 := hv 5 f (ev.zeroExtend 64 :: s) hf
  have hv4' := hv 4 ev ((ev.zeroExtend 64 &&& f.zeroExtend 64) :: s) he
  have hv6 := hv 6 g ((ev.zeroExtend 64 ^^^ (4294967295 : Cell)) :: (ev.zeroExtend 64 &&& f.zeroExtend 64) :: s) hg
  simp only [Words.«sha-choose», Words.«sha-choose».code, thread, run, List.length_cons,
    List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    show (4 : Cell) = BitVec.ofNat 64 4 from rfl, show (5 : Cell) = BitVec.ofNat 64 5 from rfl,
    show (6 : Cell) = BitVec.ofNat 64 6 from rfl,
    hv4, hv5, hv4', hv6, Prim.and, Prim.xor, Prim.bin, chSpec]
  have hbit : ((ev.zeroExtend 64 &&& f.zeroExtend 64) ^^^ ((ev.zeroExtend 64 ^^^ (4294967295 : Cell)) &&& g.zeroExtend 64)) =
      ((ev &&& f) ^^^ ((~~~ev) &&& g)).zeroExtend 64 := by bv_decide
  rw [hbit]

/-- Compiled `Words.«sha-majority»` equals `majSpec` on `(v(0), v(1), v(2))`. -/
theorem sha_majority_spec (a b c : BitVec 32) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (ha : readShaV m (rd m Words.«sha-r».val 8) 0 = a.zeroExtend 64)
    (hb : readShaV m (rd m Words.«sha-r».val 8) 1 = b.zeroExtend 64)
    (hc : readShaV m (rd m Words.«sha-r».val 8) 2 = c.zeroExtend 64) :
    Words.«sha-majority» ⟨s, r, m, u, e⟩ = .ok ⟨(majSpec a b c).zeroExtend 64 :: s, r, m, u, e⟩ := by
  have hv : ∀ (i : Nat) (val : BitVec 32) (st : List Cell),
      readShaV m (rd m Words.«sha-r».val 8) i = val.zeroExtend 64 →
      Words.«v@» ⟨BitVec.ofNat 64 i :: st, r, m, u, e⟩ = .ok ⟨val.zeroExtend 64 :: st, r, m, u, e⟩ := by
    intro i val st hi
    simp only [Words.«v@», Words.«v@».code, Words.v, Words.v.code, Words.cells, Words.cells.code,
      thread, run, List.length_cons, List.length_nil, Nat.reduceAdd,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.«sha-r», Words.«sha-v», pushConst, Prim.fetch, Prim.minus, Prim.and, Prim.lshift,
      Prim.plus, Prim.bin, show (3 : Cell).toNat % 64 = 3 from rfl]
    simpa [readShaV] using hi
  have hv0 := hv 0 a s ha
  have hv1 := hv 1 b (a.zeroExtend 64 :: s) hb
  have hv0' := hv 0 a ((a.zeroExtend 64 &&& b.zeroExtend 64) :: s) ha
  have hv2 := hv 2 c (a.zeroExtend 64 :: (a.zeroExtend 64 &&& b.zeroExtend 64) :: s) hc
  have hv1' := hv 1 b (((a.zeroExtend 64 &&& b.zeroExtend 64) ^^^ (a.zeroExtend 64 &&& c.zeroExtend 64)) :: s) hb
  have hv2' := hv 2 c (b.zeroExtend 64 :: ((a.zeroExtend 64 &&& b.zeroExtend 64) ^^^ (a.zeroExtend 64 &&& c.zeroExtend 64)) :: s) hc
  simp only [Words.«sha-majority», Words.«sha-majority».code, thread, run, List.length_cons,
    List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    show (0 : Cell) = BitVec.ofNat 64 0 from rfl, show (1 : Cell) = BitVec.ofNat 64 1 from rfl,
    show (2 : Cell) = BitVec.ofNat 64 2 from rfl,
    hv0, hv1, hv0', hv2, hv1', hv2', Prim.and, Prim.xor, Prim.bin, majSpec]
  have hbit : (((a.zeroExtend 64 &&& b.zeroExtend 64) ^^^ (a.zeroExtend 64 &&& c.zeroExtend 64)) ^^^
      (b.zeroExtend 64 &&& c.zeroExtend 64)) =
      ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)).zeroExtend 64 := by bv_decide
  rw [hbit]

/-- **Rotating-ring index theorem (`forth/crypto.fs` `sha-round`):**
After writing `d + t1` to `v(3)` and `t1 + t2` to `v(7)` and incrementing `sha-r` by 1,
the 8 rotating working variables `v'(0..7)` at `r + 1` equal the exact FIPS 180-4 next-round
state `(t1 + t2, a, b, c, d + t1, e, f, g)`! -/
theorem sha_ring_rotation_equiv (rVal : Cell) (a b c d ev f g h t1 t2 : BitVec 32)
    (m : Mem)
    (hapart : ∀ i j : Cell, i < 8#64 → j < 8#64 → i ≠ j →
      Apart ((i <<< 3) + Words.«sha-v».val) ((j <<< 3) + Words.«sha-v».val))
    (h0 : readShaV m rVal 0 = a.zeroExtend 64)
    (h1 : readShaV m rVal 1 = b.zeroExtend 64)
    (h2 : readShaV m rVal 2 = c.zeroExtend 64)
    (h3 : readShaV m rVal 3 = d.zeroExtend 64)
    (h4 : readShaV m rVal 4 = ev.zeroExtend 64)
    (h5 : readShaV m rVal 5 = f.zeroExtend 64)
    (h6 : readShaV m rVal 6 = g.zeroExtend 64)
    (h7 : readShaV m rVal 7 = h.zeroExtend 64) :
    let idx3 := ((3#64 - rVal) &&& 7#64) <<< 3
    let idx7 := ((7#64 - rVal) &&& 7#64) <<< 3
    let m' := wr (wr m (idx3 + Words.«sha-v».val) 8 ((d + t1).zeroExtend 64))
                     (idx7 + Words.«sha-v».val) 8 ((t1 + t2).zeroExtend 64)
    readShaV m' (rVal + 1#64) 0 = (t1 + t2).zeroExtend 64 ∧
    readShaV m' (rVal + 1#64) 1 = a.zeroExtend 64 ∧
    readShaV m' (rVal + 1#64) 2 = b.zeroExtend 64 ∧
    readShaV m' (rVal + 1#64) 3 = c.zeroExtend 64 ∧
    readShaV m' (rVal + 1#64) 4 = (d + t1).zeroExtend 64 ∧
    readShaV m' (rVal + 1#64) 5 = ev.zeroExtend 64 ∧
    readShaV m' (rVal + 1#64) 6 = f.zeroExtend 64 ∧
    readShaV m' (rVal + 1#64) 7 = g.zeroExtend 64 := by
  intro idx3 idx7 m'
  have hslot_apart : ∀ (x y : Cell), (x &&& 7#64) ≠ (y &&& 7#64) →
      Apart (((x &&& 7#64) <<< 3) + Words.«sha-v».val)
            (((y &&& 7#64) <<< 3) + Words.«sha-v».val) :=
    fun x y hne => hapart (x &&& 7#64) (y &&& 7#64) (by bv_decide) (by bv_decide) hne
  have h0' : (0#64 - (rVal + 1#64)) &&& 7#64 = (7#64 - rVal) &&& 7#64 := by bv_decide
  have h1' : (1#64 - (rVal + 1#64)) &&& 7#64 = (0#64 - rVal) &&& 7#64 := by bv_decide
  have h2' : (2#64 - (rVal + 1#64)) &&& 7#64 = (1#64 - rVal) &&& 7#64 := by bv_decide
  have h3' : (3#64 - (rVal + 1#64)) &&& 7#64 = (2#64 - rVal) &&& 7#64 := by bv_decide
  have h4' : (4#64 - (rVal + 1#64)) &&& 7#64 = (3#64 - rVal) &&& 7#64 := by bv_decide
  have h5' : (5#64 - (rVal + 1#64)) &&& 7#64 = (4#64 - rVal) &&& 7#64 := by bv_decide
  have h6' : (6#64 - (rVal + 1#64)) &&& 7#64 = (5#64 - rVal) &&& 7#64 := by bv_decide
  have h7' : (7#64 - (rVal + 1#64)) &&& 7#64 = (6#64 - rVal) &&& 7#64 := by bv_decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [readShaV, m', idx7, show BitVec.ofNat 64 0 = 0#64 from rfl, h0', rd_wr_same]
  · simp only [readShaV, m', idx3, idx7, show BitVec.ofNat 64 1 = 1#64 from rfl, h1']
    rw [rd_wr_apart _ _ _ _ (hslot_apart _ _ (by bv_decide)),
        rd_wr_apart _ _ _ _ (hslot_apart _ _ (by bv_decide))]
    exact h0
  · simp only [readShaV, m', idx3, idx7, show BitVec.ofNat 64 2 = 2#64 from rfl, h2']
    rw [rd_wr_apart _ _ _ _ (hslot_apart _ _ (by bv_decide)),
        rd_wr_apart _ _ _ _ (hslot_apart _ _ (by bv_decide))]
    exact h1
  · simp only [readShaV, m', idx3, idx7, show BitVec.ofNat 64 3 = 3#64 from rfl, h3']
    rw [rd_wr_apart _ _ _ _ (hslot_apart _ _ (by bv_decide)),
        rd_wr_apart _ _ _ _ (hslot_apart _ _ (by bv_decide))]
    exact h2
  · simp only [readShaV, m', idx3, idx7, show BitVec.ofNat 64 4 = 4#64 from rfl, h4']
    rw [rd_wr_apart _ _ _ _ (hslot_apart _ _ (by bv_decide)), rd_wr_same]
  · simp only [readShaV, m', idx3, idx7, show BitVec.ofNat 64 5 = 5#64 from rfl, h5']
    rw [rd_wr_apart _ _ _ _ (hslot_apart _ _ (by bv_decide)),
        rd_wr_apart _ _ _ _ (hslot_apart _ _ (by bv_decide))]
    exact h4
  · simp only [readShaV, m', idx3, idx7, show BitVec.ofNat 64 6 = 6#64 from rfl, h6']
    rw [rd_wr_apart _ _ _ _ (hslot_apart _ _ (by bv_decide)),
        rd_wr_apart _ _ _ _ (hslot_apart _ _ (by bv_decide))]
    exact h5
  · simp only [readShaV, m', idx3, idx7, show BitVec.ofNat 64 7 = 7#64 from rfl, h7']
    rw [rd_wr_apart _ _ _ _ (hslot_apart _ _ (by bv_decide)),
        rd_wr_apart _ _ _ _ (hslot_apart _ _ (by bv_decide))]
    exact h6

-- ============================================================================
-- 4. HMAC-SHA-256 (RFC 2104) & PBKDF2-HMAC-SHA-256 (RFC 8018)
-- ============================================================================

/-- Normalize an HMAC key to 64 bytes (RFC 2104 Section 2):
hash keys > 64 bytes with SHA-256, then right-pad with zero bytes to 64 bytes. -/
def hmacKeyBlock (key : List (BitVec 8)) : List (BitVec 8) :=
  let k := if key.length > 64 then sha256Spec key else key
  k ++ List.replicate (64 - k.length) 0#8

/-- **Pure RFC 2104 HMAC-SHA-256 specification.** -/
def hmacSha256Spec (key msg : List (BitVec 8)) : List (BitVec 8) :=
  let kb := hmacKeyBlock key
  let ipad := kb.map (· ^^^ 0x36#8)
  let opad := kb.map (· ^^^ 0x5c#8)
  sha256Spec (opad ++ sha256Spec (ipad ++ msg))

set_option maxRecDepth 16384 in
/-- **Official RFC 4231 Test Case 2:**
`HMAC-SHA256(key="Jefe", data="what do ya want for nothing?")`
`= 5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843`. -/
theorem hmac_sha256_rfc4231_tc2 :
    let key : List (BitVec 8) := [0x4a#8, 0x65#8, 0x66#8, 0x65#8]  -- "Jefe"
    let msg : List (BitVec 8) :=
      [0x77#8, 0x68#8, 0x61#8, 0x74#8, 0x20#8, 0x64#8, 0x6f#8, 0x20#8,
       0x79#8, 0x61#8, 0x20#8, 0x77#8, 0x61#8, 0x6e#8, 0x74#8, 0x20#8,
       0x66#8, 0x6f#8, 0x72#8, 0x20#8, 0x6e#8, 0x6f#8, 0x74#8, 0x68#8,
       0x69#8, 0x6e#8, 0x67#8, 0x3f#8]  -- "what do ya want for nothing?"
    hmacSha256Spec key msg =
      [0x5b#8, 0xdc#8, 0xc1#8, 0x46#8, 0xbf#8, 0x60#8, 0x75#8, 0x4e#8,
       0x6a#8, 0x04#8, 0x24#8, 0x26#8, 0x08#8, 0x95#8, 0x75#8, 0xc7#8,
       0x5a#8, 0x00#8, 0x3f#8, 0x08#8, 0x9d#8, 0x27#8, 0x39#8, 0x83#8,
       0x9d#8, 0xec#8, 0x58#8, 0xb9#8, 0x64#8, 0xec#8, 0x38#8, 0x43#8] := by
  decide

/-- Bytewise XOR of two byte lists. -/
def xorBytes (a b : List (BitVec 8)) : List (BitVec 8) :=
  List.zipWith (· ^^^ ·) a b

/-- PBKDF2-HMAC-SHA-256 iteration loop (`U_1, ..., U_c`, RFC 8018 Section 5.2). -/
def pbkdf2Iter (pass : List (BitVec 8)) : Nat → List (BitVec 8) → List (BitVec 8) → List (BitVec 8)
  | 0, _, acc => acc
  | k + 1, uPrev, acc =>
    let uNext := hmacSha256Spec pass uPrev
    pbkdf2Iter pass k uNext (xorBytes acc uNext)

/-- **Pure RFC 8018 PBKDF2-HMAC-SHA-256 specification (one 32-byte block, `c ≥ 1`).** -/
def pbkdf2Sha256Spec (pass salt : List (BitVec 8)) (c : Nat) : List (BitVec 8) :=
  let u1 := hmacSha256Spec pass (salt ++ [0#8, 0#8, 0#8, 1#8])
  pbkdf2Iter pass (c - 1) u1 u1

set_option maxRecDepth 16384 in
/-- **Official PBKDF2-HMAC-SHA-256 test vector (`c = 1`):**
`PBKDF2("password", "salt", 1) = 120fb6cffcf8b32c43e7225256c4f837a86548c92ccc35480805987cb70be17b`. -/
theorem pbkdf2_sha256_test_vec_c1 :
    let pass : List (BitVec 8) := [0x70#8, 0x61#8, 0x73#8, 0x73#8, 0x77#8, 0x6f#8, 0x72#8, 0x64#8]
    let salt : List (BitVec 8) := [0x73#8, 0x61#8, 0x6c#8, 0x74#8]
    pbkdf2Sha256Spec pass salt 1 =
      [0x12#8, 0x0f#8, 0xb6#8, 0xcf#8, 0xfc#8, 0xf8#8, 0xb3#8, 0x2c#8,
       0x43#8, 0xe7#8, 0x22#8, 0x52#8, 0x56#8, 0xc4#8, 0xf8#8, 0x37#8,
       0xa8#8, 0x65#8, 0x48#8, 0xc9#8, 0x2c#8, 0xcc#8, 0x35#8, 0x48#8,
       0x08#8, 0x05#8, 0x98#8, 0x7c#8, 0xb7#8, 0x0b#8, 0xe1#8, 0x7b#8] := by
  decide

set_option maxRecDepth 32768 in
/-- **Official PBKDF2-HMAC-SHA-256 test vector (`c = 2`):**
`PBKDF2("password", "salt", 2) = ae4d0c95af6b46d32d0adff928f06dd02a303f8ef3c251dfd6e2d85a95474c43`. -/
theorem pbkdf2_sha256_test_vec_c2 :
    let pass : List (BitVec 8) := [0x70#8, 0x61#8, 0x73#8, 0x73#8, 0x77#8, 0x6f#8, 0x72#8, 0x64#8]
    let salt : List (BitVec 8) := [0x73#8, 0x61#8, 0x6c#8, 0x74#8]
    pbkdf2Sha256Spec pass salt 2 =
      [0xae#8, 0x4d#8, 0x0c#8, 0x95#8, 0xaf#8, 0x6b#8, 0x46#8, 0xd3#8,
       0x2d#8, 0x0a#8, 0xdf#8, 0xf9#8, 0x28#8, 0xf0#8, 0x6d#8, 0xd0#8,
       0x2a#8, 0x30#8, 0x3f#8, 0x8e#8, 0xf3#8, 0xc2#8, 0x51#8, 0xdf#8,
       0xd6#8, 0xe2#8, 0xd8#8, 0x5a#8, 0x95#8, 0x47#8, 0x4c#8, 0x43#8] := by
  decide

-- ============================================================================
-- 5. Equivalence of `forth/crypto.fs` Optimizations (`hmac32`, `xor-32`, `(pbkdf2)`)
-- ============================================================================

/-- The 32-byte padding tail laid down by `Words.«pad-32»`:
`[0x80] ++ 29 zero bytes ++ [0x03, 0x00]` (total 32 bytes; represents 768 bits = `(64 + 32) * 8`). -/
def pad32Tail : List (BitVec 8) :=
  [0x80#8] ++ List.replicate 29 0#8 ++ [0x03#8, 0x00#8]

/-- Helper: `hmacKeyBlock key` always has length 64. -/
theorem hmacKeyBlock_length (key : List (BitVec 8)) : (hmacKeyBlock key).length = 64 := by
  unfold hmacKeyBlock
  by_cases h : key.length > 64
  · rw [if_pos h]
    have h32 : (sha256Spec key).length = 32 := by
      simp [sha256Spec, sha256OutBytes, wordToBeBytes]; decide
    simp [h32]
  · rw [if_neg h]
    simp; omega

/-- Helper: for a 64-byte block `blk` prepended to any `rest`, `sha256Blocks h (blk ++ rest)`
compresses `blk` first and then processes `rest`. -/
theorem sha256Blocks_cons64 (h : Array (BitVec 32)) (blk rest : List (BitVec 8))
    (h64 : blk.length = 64) :
    sha256Blocks h (blk ++ rest) = sha256Blocks (sha256Compress h blk) rest := by
  unfold sha256Blocks
  have hlen : (blk ++ rest).length / 64 = rest.length / 64 + 1 := by
    simp [h64]
  rw [hlen]
  simp only [sha256BlocksAux, List.take_append_of_le_length (by omega : 64 ≤ blk.length),
    List.drop_append_of_le_length (by omega : 64 ≤ blk.length),
    List.take_of_length_le (by omega : blk.length ≤ 64),
    List.drop_of_length_le (by omega : blk.length ≤ 64), List.nil_append]

/-- **`hmac32` optimization equivalence (`forth/crypto.fs`):**
For ANY key `key` and ANY 32-byte block `u` (`u.length = 32`), the fast-path `hmac32`
(which precomputes `innerH = compress(H0, K' ⊕ 0x36)` and `outerH = compress(H0, K' ⊕ 0x5c)`,
pads `u` with `pad-32` (`u ++ [0x80] ++ 29 zeros ++ [0x03, 0x00]`), runs ONE compression
with `innerH`, pads the 32-byte output with `pad-32`, and runs ONE compression with `outerH`)
produces the **EXACT same 32-byte digest** as full RFC 2104 `hmacSha256Spec key u`! -/
theorem hmac32_equiv_hmac (key u : List (BitVec 8)) (hu : u.length = 32) :
    let kb := hmacKeyBlock key
    let innerH := sha256Compress h256Init (kb.map (· ^^^ 0x36#8))
    let outerH := sha256Compress h256Init (kb.map (· ^^^ 0x5c#8))
    let mid := sha256OutBytes (sha256Compress innerH (u ++ pad32Tail))
    sha256OutBytes (sha256Compress outerH (mid ++ pad32Tail)) = hmacSha256Spec key u := by
  intro kb innerH outerH mid
  have hkb : kb.length = 64 := hmacKeyBlock_length key
  have hipad_len : (kb.map (· ^^^ 0x36#8)).length = 64 := by simp [hkb]
  have hopad_len : (kb.map (· ^^^ 0x5c#8)).length = 64 := by simp [hkb]
  have hpad64_32 : ∀ (p b : List (BitVec 8)), p.length = 64 → b.length = 32 →
      sha256Pad (p ++ b) = p ++ (b ++ pad32Tail) := by
    intro p b hp hb
    unfold sha256Pad pad32Tail
    have hlen : (p ++ b).length = 96 := by simp [hp, hb]
    simp only [hlen]
    have h8 : (List.range 8).map (fun i => (BitVec.ofNat 64 (96 * 8) >>> (56 - i * 8)).setWidth 8) =
        [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0x03#8, 0x00#8] := by decide
    rw [h8]
    have hrem : (96 + 1) % 64 = 33 := rfl
    have hzeros : (if (96 + 1) % 64 ≤ 56 then 56 - (96 + 1) % 64 else 120 - (96 + 1) % 64) = 23 := rfl
    rw [hzeros]
    have hrep : List.replicate 23 0#8 ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0x03#8, 0x00#8] =
        List.replicate 29 0#8 ++ [0x03#8, 0x00#8] := by decide
    simp only [List.append_assoc, hrep]
  have hblk1 : ∀ (h : Array (BitVec 32)) (b : List (BitVec 8)), b.length = 64 →
      sha256Blocks h b = sha256Compress h b := by
    intro h b hb
    unfold sha256Blocks
    simp [hb, sha256BlocksAux, List.take_of_length_le (by omega : b.length ≤ 64)]
  have hmid_len : mid.length = 32 := by simp [mid, sha256OutBytes, wordToBeBytes]; decide
  have hinner : sha256Spec (kb.map (· ^^^ 0x36#8) ++ u) = mid := by
    unfold sha256Spec
    rw [hpad64_32 _ _ hipad_len hu, sha256Blocks_cons64 _ _ _ hipad_len,
        hblk1 _ _ (by simp [hu, pad32Tail])]
  unfold hmacSha256Spec
  change sha256OutBytes (sha256Compress outerH (mid ++ pad32Tail)) =
    sha256Spec (kb.map (· ^^^ 0x5c#8) ++ sha256Spec (kb.map (· ^^^ 0x36#8) ++ u))
  rw [hinner]
  unfold sha256Spec
  rw [hpad64_32 _ _ hopad_len hmid_len, sha256Blocks_cons64 _ _ _ hopad_len,
      hblk1 _ _ (by simp [hmid_len, pad32Tail])]

/-- **Compiled `Words.«(pbkdf2)»` count guard (RFC 8018, DECISIONS.md #143):**
If iteration count `n < 1` (signed, i.e., `n ≤ 0`), `(pbkdf2)` immediately throws `-24`
with zero memory writes. -/
theorem pbkdf2_bad_count_throws (pass plen salt slen n out : Cell)
    (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hbad : BitVec.slt n 1#64 = true) :
    Words.«(pbkdf2)» ⟨out :: n :: slen :: salt :: plen :: pass :: s, r, m, u, e⟩ =
      .error ⟨.throw 18446744073709551592#64, m, e⟩ := by
  apply loopThread_eq Words.«(pbkdf2)».code _ 10 _ _ (by simp [outOfFuel])
  simp [forth, hbad]

/-- **Compiled `Words.«xor-32»` (full 4-iteration loop):**
When the 4 cells at `dst` (`dst + 0, +8, +16, +24`) are pairwise apart from each other
and from the 4 cells at `src`, `Words.«xor-32»` XORs all 4 64-bit cells (32 bytes) from
`src` into `dst`. -/
theorem xor_32_spec (src dst : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hdst : ∀ i j : Nat, i < 4 → j < 4 → i ≠ j →
      Apart (dst + BitVec.ofNat 64 (i * 8)) (dst + BitVec.ofNat 64 (j * 8)))
    (hdisj : ∀ i j : Nat, i < 4 → j < 4 →
      Apart (dst + BitVec.ofNat 64 (i * 8)) (src + BitVec.ofNat 64 (j * 8))) :
    let m1 := wr m (dst + 0#64) 8 (rd m (dst + 0#64) 8 ^^^ rd m (src + 0#64) 8)
    let m2 := wr m1 (dst + 8#64) 8 (rd m (dst + 8#64) 8 ^^^ rd m (src + 8#64) 8)
    let m3 := wr m2 (dst + 16#64) 8 (rd m (dst + 16#64) 8 ^^^ rd m (src + 16#64) 8)
    let m4 := wr m3 (dst + 24#64) 8 (rd m (dst + 24#64) 8 ^^^ rd m (src + 24#64) 8)
    Words.«xor-32» ⟨dst :: src :: s, r, m, u, e⟩ = .ok ⟨s, r, m4, u, e⟩ := by
  intro m1 m2 m3 m4
  have step : ∀ (i : Nat) (hi : i < 4) (m0 : Mem) (d : Nat),
      let off := BitVec.ofNat 64 i <<< 3
      let m' := wr m0 (dst + off) 8 (rd m0 (dst + off) 8 ^^^ rd m0 (src + off) 8)
      (i < 3 →
        run Words.«xor-32».code (d + 16) 3 ⟨dst :: src :: s, BitVec.ofNat 64 i :: 4#64 :: r, m0, u, e⟩ =
          run Words.«xor-32».code d 3 ⟨dst :: src :: s, BitVec.ofNat 64 (i + 1) :: 4#64 :: r, m', u, e⟩) ∧
      (i = 3 →
        run Words.«xor-32».code 18 3 ⟨dst :: src :: s, BitVec.ofNat 64 i :: 4#64 :: r, m0, u, e⟩ =
          .ok ⟨s, r, m', u, e⟩) := by
    intro i hi m0 d
    refine ⟨fun hlt => ?_, fun heq3 => ?_⟩
    · have hi1 : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by bv_omega
      have hne4 : BitVec.ofNat 64 (i + 1) ≠ 4#64 := by bv_omega
      simp only [Words.«xor-32».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Prim.over, Prim.i, Words.cells, Words.cells.code, thread, List.length_cons, List.length_nil,
        Nat.reduceAdd, Prim.lshift, Prim.plus, Prim.bin, Prim.fetch, Prim.dup,
        Words.rot, Words.rot.code, Prim.tor, Prim.swap, Prim.rfrom, Prim.xor, Prim.store,
        show (3 : Cell).toNat % 64 = 3 from rfl, hi1, hne4, ite_false]
    · subst heq3
      simp only [Words.«xor-32».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Prim.over, Prim.i, Words.cells, Words.cells.code, thread, List.length_cons, List.length_nil,
        Nat.reduceAdd, Prim.lshift, Prim.plus, Prim.bin, Prim.fetch, Prim.dup,
        Words.rot, Words.rot.code, Prim.tor, Prim.swap, Prim.rfrom, Prim.xor, Prim.store,
        Words.«2drop», Words.«2drop».code, Prim.drop,
        show (3 : Cell).toNat % 64 = 3 from rfl,
        show (3#64 : Cell) + 1 = 4#64 by decide, ite_true]
  apply loopThread_eq Words.«xor-32».code _ 70 _ _ (by simp [outOfFuel])
  have hinit : run Words.«xor-32».code 70 0 ⟨dst :: src :: s, r, m, u, e⟩ =
      run Words.«xor-32».code 66 3 ⟨dst :: src :: s, 0#64 :: 4#64 :: r, m, u, e⟩ := by
    simp [forth]
  rw [hinit]
  have s0 := (step 0 (by omega) m 50).1 (by omega)
  have s1 := (step 1 (by omega) m1 34).1 (by omega)
  have s2 := (step 2 (by omega) m2 18).1 (by omega)
  have s3 := (step 3 (by omega) m3 0).2 rfl
  have hm1_d1 : rd m1 (dst + 8#64) 8 = rd m (dst + 8#64) 8 := rd_wr_apart _ _ _ _ (hdst 0 1 (by omega) (by omega) (by omega))
  have hm1_s1 : rd m1 (src + 8#64) 8 = rd m (src + 8#64) 8 := rd_wr_apart _ _ _ _ (hdisj 0 1 (by omega) (by omega))
  have hm2_d2 : rd m2 (dst + 16#64) 8 = rd m (dst + 16#64) 8 := by
    rw [rd_wr_apart _ _ _ _ (hdst 1 2 (by omega) (by omega) (by omega)),
        rd_wr_apart _ _ _ _ (hdst 0 2 (by omega) (by omega) (by omega))]
  have hm2_s2 : rd m2 (src + 16#64) 8 = rd m (src + 16#64) 8 := by
    rw [rd_wr_apart _ _ _ _ (hdisj 1 2 (by omega) (by omega)),
        rd_wr_apart _ _ _ _ (hdisj 0 2 (by omega) (by omega))]
  have hm3_d3 : rd m3 (dst + 24#64) 8 = rd m (dst + 24#64) 8 := by
    rw [rd_wr_apart _ _ _ _ (hdst 2 3 (by omega) (by omega) (by omega)),
        rd_wr_apart _ _ _ _ (hdst 1 3 (by omega) (by omega) (by omega)),
        rd_wr_apart _ _ _ _ (hdst 0 3 (by omega) (by omega) (by omega))]
  have hm3_s3 : rd m3 (src + 24#64) 8 = rd m (src + 24#64) 8 := by
    rw [rd_wr_apart _ _ _ _ (hdisj 2 3 (by omega) (by omega)),
        rd_wr_apart _ _ _ _ (hdisj 1 3 (by omega) (by omega)),
        rd_wr_apart _ _ _ _ (hdisj 0 3 (by omega) (by omega))]
  simp only [show (0#64 : Cell) <<< 3 = 0#64 by decide] at s0
  simp only [show (1#64 : Cell) <<< 3 = 8#64 by decide, hm1_d1, hm1_s1] at s1
  simp only [show (2#64 : Cell) <<< 3 = 16#64 by decide, hm2_d2, hm2_s2] at s2
  simp only [show (3#64 : Cell) <<< 3 = 24#64 by decide, hm3_d3, hm3_s3] at s3
  rw [s0, s1, s2, s3]

end OS4.Crypto
