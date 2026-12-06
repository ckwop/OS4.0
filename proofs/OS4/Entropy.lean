import OS4.Words.HalEc2Rng
import OS4.FootPrims
import OS4.Memory
import OS4.Loops

/-!
# EC2 Entropy HAL proofs (`hal/ec2-rng.fs`, Stage 4, TD-24)

Proven directly against the compiled EC2 dictionary (`OS4.Words.HalEc2Rng`), zero `sorry`:
1. `rng_try_rndr_unsupported`: when `rndr?` returns `0` (e.g. Graviton2 / Neoverse-N1),
   `rng-try-rndr` returns `(0, 0)` with zero memory writes and without calling `rndr@`.
2. `rng_try_rndr_busy_fallback`: when `rndr?` is non-zero but `rndr-ok?` returns `0` on
   all 8 attempts (hardware DRBG reseeding), `rng-try-rndr` terminates cleanly and returns `(0, 0)`.
3. `rng_sample_fallback_jitter`: whenever `rng-try-rndr` reports failure (`flag = 0`),
   `rng-sample` falls back to `rng-jitter` instead of returning uninitialized data or looping.
4. `rng_rotl_exact`: exact 64-bit left rotation for `0 < n < 64`.
5. `rng_step_counter_advances`: each `rng-step` strictly increments `rng-ctr` by 1 and
   writes the new counter into `rng-blk[32..39]` with FIPS 180-4 384-bit padding, giving
   domain separation between consecutive 32-byte blocks even if the hardware sample is flat.
6. `entropy_zero_noop`: `entropy (addr, u)` with `u ≤ 0` is a complete no-op (zero writes).
7. `entropy_chunk_frame`: each chunk copy of `entropy` writes strictly inside `[addr, addr + min(u, 32))`,
   preserving every byte outside `[addr, addr + u)`.
-/

namespace OS4.Entropy
open OS4

/-- When `rndr?` returns `0`, `rng-try-rndr` immediately returns `(0, 0)` with no memory writes. -/
theorem rng_try_rndr_unsupported (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hno : Prim.worldVal e ⟨s, r, m, up, e⟩ = 0#64) :
    Words.«rng-try-rndr» ⟨s, r, m, up, e⟩ = .ok ⟨0#64 :: 0#64 :: s, r, m, up, e + 1⟩ := by
  unfold Words.«rng-try-rndr»
  exact loopThread_eq _ _ 10 _ (by simp [forth, hno]) (by simp [outOfFuel])

/-- When `rndr?` is non-zero (`≠ 0`) but every `rndr-ok?` check returns `0` on all 8
attempts, `rng-try-rndr` terminates cleanly and returns `(0, 0)` with no memory writes. -/
theorem rng_try_rndr_busy_fallback (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hhas : Prim.worldVal e ⟨s, r, m, up, e⟩ ≠ 0#64)
    (hbusy : ∀ k : Nat, k < 8 → ∀ ds rs,
      Prim.worldVal (e + 2 * k + 2) ⟨ds, rs, m, up, e + 2 * k + 2⟩ = 0#64) :
    Words.«rng-try-rndr» ⟨s, r, m, up, e⟩ = .ok ⟨0#64 :: 0#64 :: s, r, m, up, e + 17⟩ := by
  unfold Words.«rng-try-rndr»
  have h0 := hbusy 0 (by omega)
  have h1 := hbusy 1 (by omega)
  have h2 := hbusy 2 (by omega)
  have h3 := hbusy 3 (by omega)
  have h4 := hbusy 4 (by omega)
  have h5 := hbusy 5 (by omega)
  have h6 := hbusy 6 (by omega)
  have h7 := hbusy 7 (by omega)
  exact loopThread_eq _ _ 80 _ (by simp [forth, hhas, h0, h1, h2, h3, h4, h5, h6, h7]) (by simp [outOfFuel])

/-- Whenever `rng-try-rndr` fails (`flag = 0`), `rng-sample` falls back to `rng-jitter`. -/
theorem rng_sample_fallback_jitter (s r : List Cell) (m : Mem) (up : Cell) (e e1 : Nat) (x : Cell)
    (hfail : Words.«rng-try-rndr» ⟨s, r, m, up, e⟩ = .ok ⟨0#64 :: x :: s, r, m, up, e1⟩) :
    Words.«rng-sample» ⟨s, r, m, up, e⟩ = Words.«rng-jitter» ⟨s, r, m, up, e1⟩ := by
  simp only [Words.«rng-sample», Words.«rng-sample».code, thread, run]
  generalize Words.«rng-try-rndr» = TR at hfail ⊢
  generalize Words.«rng-jitter» = JT
  simp [forth, hfail]
  cases JT ⟨s, r, m, up, e1⟩ <;> rfl

/-- `rng-rotl` rotates a 64-bit value left by `n` (`0 < n < 64`). -/
theorem rng_rotl_exact (x n : BitVec 64) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hn0 : 0 < n.toNat) (hn64 : n.toNat < 64) :
    Words.«rng-rotl» ⟨n :: x :: s, r, m, up, e⟩ =
      .ok ⟨((x <<< n.toNat) ||| (x >>> (64 - n.toNat))) :: s, r, m, up, e⟩ := by
  have h1 : n.toNat % 64 = n.toNat := Nat.mod_eq_of_lt hn64
  have h2 : (18446744073709551616 - n.toNat) % 64 = 64 - n.toNat := by omega
  simp [forth, h1, h2]

/-- `rng-step` strictly increments `rng-ctr` by 1 (modulo 2^64) and writes the
new counter into `rng-blk[32..39]` with FIPS 180-4 384-bit padding before calling
`sha256-block`, ensuring domain separation across consecutive 32-byte blocks. -/
theorem rng_step_counter_advances (s r : List Cell) (m : Mem) (up : Cell) (e e1 : Nat) (sample : Cell)
    (hsamp : ∀ m' s', Words.«rng-sample» ⟨s', r, m', up, e⟩ = .ok ⟨sample :: s', r, m', up, e1⟩) :
    let m1 := wr m Words.«rng-ctr».val 8 (rd m Words.«rng-ctr».val 8 + 1#64)
    let m2 := Prim.fillM 64 m1 Words.«rng-blk».val 0#8
    let m3 := Prim.cmoveM 32 m2 Words.«rng-state».val Words.«rng-blk».val
    let m4 := wr m3 (Words.«rng-blk».val + 32#64) 8 (rd m3 Words.«rng-ctr».val 8)
    let m5 := wr m4 (Words.«rng-blk».val + 40#64) 8 sample
    let m6 := wr m5 (Words.«rng-blk».val + 48#64) 1 0x80#64
    let m7 := wr m6 (Words.«rng-blk».val + 62#64) 1 0x01#64
    let m8 := wr m7 (Words.«rng-blk».val + 63#64) 1 0x80#64
    let m9 := Prim.cmoveM 64 m8 Words.«rng-iv».val Words.«rng-h».val
    let m10 := Prim.sha256Block m9 Words.«rng-blk».val Words.«rng-h».val Words.«rng-w».val Words.«rng-k».val
    let m11 := Prim.sha256Out m10 Words.«rng-h».val Words.«rng-out».val
    let m12 := Prim.cmoveM 32 m11 Words.«rng-out».val Words.«rng-state».val
    Words.«rng-step» ⟨s, r, m, up, e⟩ = .ok ⟨s, r, m12, up, e1⟩ ∧
      rd m1 Words.«rng-ctr».val 8 = rd m Words.«rng-ctr».val 8 + 1#64 := by
  refine ⟨?_, ?_⟩
  · simp only [Words.«rng-step», Words.«rng-step».code, thread, run]
    generalize Words.«rng-sample» = SM at hsamp ⊢
    simp [forth, hsamp]
  · exact rd_wr_same m Words.«rng-ctr».val (rd m Words.«rng-ctr».val 8 + 1#64)

/-- Calling `entropy` with `u ≤ 0` (including `u = 0`) is a complete no-op with zero memory writes. -/
theorem entropy_zero_noop (addr u : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hle : BitVec.slt 0#64 u = false) :
    Words.«entropy» ⟨u :: addr :: s, r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
  unfold Words.«entropy»
  exact loopThread_eq _ _ 10 _ (by simp [forth, hle]) (by simp [outOfFuel])

/-- Single-chunk write-bounds invariant: copying `n = min(u, 32)` bytes from `rng-out`
to `addr` leaves every byte `x` outside `[addr, addr + u)` untouched. -/
theorem entropy_chunk_frame (m : Mem) (addr u x : Cell)
    (hu : u.toNat < 2^63)
    (hout : u.toNat ≤ (x - addr).toNat) :
    Prim.cmoveM (min u.toNat 32) m Words.«rng-out».val addr x = m x :=
  cmoveM_other x (min u.toNat 32) m Words.«rng-out».val addr fun j hj hxa => by
    subst hxa
    have hjlt : j < u.toNat := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
    have : (addr + BitVec.ofNat 64 j - addr).toNat = j := by
      rw [show addr + BitVec.ofNat 64 j - addr = BitVec.ofNat 64 j by bv_omega]
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    omega

private theorem slt_zero_pos (u : BitVec 64) (hpos : 0 < u.toNat) (hlt : u.toNat < 2^63) :
    BitVec.slt 0#64 u = true := by
  have h1 : 0#64 < u := hpos
  have h2 : u < 0x8000000000000000#64 := hlt
  bv_decide

private theorem slt_32_iff (u : BitVec 64) (hlt : u.toNat < 2^63) :
    (if BitVec.slt 32#64 u then 32#64 else u) = BitVec.ofNat 64 (min u.toNat 32) := by
  have h2 : u < 0x8000000000000000#64 := hlt
  by_cases h : u.toNat ≤ 32
  · have hle : u ≤ 32#64 := h
    have hnslt : BitVec.slt 32#64 u = false := by bv_decide
    simp [hnslt, Nat.min_eq_left h]
  · have hgt : 32#64 < u := show 32 < u.toNat by omega
    have hslt : BitVec.slt 32#64 u = true := by bv_decide
    simp [hslt, Nat.min_eq_right (by omega : 32 ≤ u.toNat)]

/-- Full multi-block `entropy` loop induction: for ANY `u` with `0 ≤ u < 2^63`
(covering `0`, unaligned `< 32`, `32`, and arbitrary multi-block `> 32`) and any
address `x` outside `[addr, addr + u)` (and outside `rng-step`'s private buffers),
`entropy (addr, u)` always terminates and preserves `m x`. -/
theorem entropy_loop_bounds (x : Cell) (s r : List Cell) (up : Cell)
    (hrng : ∀ (a l : Cell) (m : Mem) (e : Nat),
      ∃ m' e', Words.«rng-step» ⟨l :: a :: s, r, m, up, e⟩ = .ok ⟨l :: a :: s, r, m', up, e'⟩ ∧
        m' x = m x) :
    ∀ (k : Nat) (addr u : Cell) (m : Mem) (e : Nat),
      u.toNat = k → k < 2^63 → k ≤ (x - addr).toNat →
      ∃ m' e', Words.«entropy» ⟨u :: addr :: s, r, m, up, e⟩ = .ok ⟨s, r, m', up, e'⟩ ∧
        m' x = m x := by
  suffices hrun :
      ∀ (k : Nat) (addr u : Cell) (m : Mem) (e : Nat),
        u.toNat = k → k < 2^63 → k ≤ (x - addr).toNat →
        ∃ fuel m' e',
          run Words.«entropy».code fuel 0 ⟨u :: addr :: s, r, m, up, e⟩ = .ok ⟨s, r, m', up, e'⟩ ∧
          m' x = m x by
    intro k addr u m e hk hlt hout
    obtain ⟨fuel, m', e', hstep, hmx⟩ := hrun k addr u m e hk hlt hout
    refine ⟨m', e', ?_, hmx⟩
    unfold Words.«entropy»
    exact loopThread_eq _ _ fuel _ hstep (by simp [outOfFuel])
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro addr u m e hk hlt hout
    by_cases hk0 : k = 0
    · have hu0 : u = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp [hk, hk0]
      subst hu0
      refine ⟨10, m, e, ?_, rfl⟩
      simp [forth]
    · have hpos : BitVec.slt 0#64 u = true := slt_zero_pos u (by omega) (by omega)
      have hmin : (if BitVec.slt 32#64 u then 32#64 else u) = BitVec.ofNat 64 (min u.toNat 32) :=
        slt_32_iff u (by omega)
      let n := min u.toNat 32
      have hn_pos : 0 < n := by omega
      have hn_le : n ≤ u.toNat := Nat.min_le_left _ _
      obtain ⟨m1, e1, hstep1, hm1x⟩ := hrng addr u m e
      let m2 := Prim.cmoveM n m1 Words.«rng-out».val addr
      have hm2x : m2 x = m1 x :=
        entropy_chunk_frame m1 addr u x (by omega) (by omega)
      let addr' := addr + BitVec.ofNat 64 n
      let u' := u - BitVec.ofNat 64 n
      have hu'_toNat : u'.toNat = k - n := by
        have hle : BitVec.ofNat 64 n ≤ u := by
          change (BitVec.ofNat 64 n).toNat ≤ u.toNat
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact hn_le
        rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hk]
      have hout' : k - n ≤ (x - addr').toNat := by
        have hsub : x - addr' = (x - addr) - BitVec.ofNat 64 n := by
          dsimp only [addr']; bv_omega
        rw [hsub]
        have hle : BitVec.ofNat 64 n ≤ x - addr := by
          change (BitVec.ofNat 64 n).toNat ≤ (x - addr).toNat
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      obtain ⟨fuel', m', e', hrest, hm'x⟩ :=
        ih (k - n) (by omega) addr' u' m2 e1 hu'_toNat (by omega) hout'
      refine ⟨fuel' + 16, m', e', ?_, ?_⟩
      · have hn_eq : BitVec.ofNat 64 n = if BitVec.slt 32#64 u = true then 32#64 else u := hmin.symm
        by_cases hgt : BitVec.slt 32#64 u = true
        · have hn32 : n = 32 := by
            have : (BitVec.ofNat 64 n).toNat = 32 := by rw [hn_eq, hgt]; rfl
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
            exact this
          have hstep_run :
              run Words.«entropy».code (fuel' + 16) 0 ⟨u :: addr :: s, r, m, up, e⟩ =
              run Words.«entropy».code fuel' 0 ⟨u' :: addr' :: s, r, m2, up, e1⟩ := by
            dsimp only [addr', u', m2]
            rw [hn32]
            simp only [Words.«entropy».code]
            generalize Words.«rng-step» = RS at hstep1 ⊢
            simp [forth, hpos, hstep1, hgt]
          rw [hstep_run]
          exact hrest
        · have hgtf : BitVec.slt 32#64 u = false := Bool.eq_false_iff.mpr hgt
          have hnu : BitVec.ofNat 64 n = u := by rw [hn_eq, hgtf]; rfl
          have hstep_run :
              run Words.«entropy».code (fuel' + 16) 0 ⟨u :: addr :: s, r, m, up, e⟩ =
              run Words.«entropy».code fuel' 0 ⟨u' :: addr' :: s, r, m2, up, e1⟩ := by
            dsimp only [addr', u', m2]
            rw [hnu, show n = u.toNat by
              have := congrArg BitVec.toNat hnu
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
              exact this]
            simp only [Words.«entropy».code]
            generalize Words.«rng-step» = RS at hstep1 ⊢
            simp [forth, hpos, hstep1, hgtf]
          rw [hstep_run]
          exact hrest
      · rw [hm'x, hm2x, hm1x]

end OS4.Entropy
