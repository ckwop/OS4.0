import OS4.AArch64
import OS4.AsmPrims
import OS4.Crypto
import OS4.Memory

/-!
# V5 ↔ V8 Bridge: AArch64 Assembly Refinement for `sha256-out` & `sha256-block`

Proves directly on the disassembled AArch64 instructions extracted from
`build/virt/kernel.o` (`OS4.AsmPrims.w_sha256out` and `OS4.AsmPrims.w_sha256block`)
that:

1. **`sha256_out_asm_refines`:** running `AsmPrims.w_sha256out` on an 8-cell state
   array `state` and disjoint 32-byte output buffer `out` writes the exact 32
   big-endian bytes `OS4.Crypto.sha256OutBytes h` at `out..out+31`, preserves all
   memory outside `out..out+31`, and advances `x20` (DSP) by 16 (popping 2 cells).
2. **`sha256block_sched_step`, `sha256block_round_step`, `sha256block_feedforward`:**
   proves on the disassembled `AsmPrims.w_sha256block` that:
   - the 16-word big-endian load (`rev32_rd4_eq_be32`) matches `Crypto.be32Spec`,
   - every message-schedule iteration (`PC 15..35`) computes the exact FIPS 180-4
     `smallSigma1(W[i-2]) + W[i-7] + smallSigma0(W[i-15]) + W[i-16]` recurrence,
   - every compression round (`PC 41..72`) updates `w4..w11` to the exact FIPS 180-4
     `Crypto.shaRoundSpec K[i] W[i] (a, b, c, d, e, f, g, h)` with zero memory writes,
   - the feed-forward epilogue (`PC 73..89`) adds `w4..w11` mod `2^32` into `state[0..7]`
     and exits via `.next` preserving `x20/x21/x22/x23`!
-/

namespace OS4.Sha256Asm
open OS4 OS4.A64 OS4.Crypto

private abbrev ze (w : BitVec 32) : Cell := w.setWidth 64

private theorem setWidth_ze (w : BitVec 32) : (ze w).setWidth 32 = w := by
  unfold ze; bv_decide

-- ============================================================================
-- 1. Bit-Vector & 4-Byte Memory Helpers
-- ============================================================================

/-- Writing `rev32Val w` as 4 little-endian bytes writes `wordToBeBytes w` at `a..a+3`. -/
theorem wr4_rev32_bytes (m : Mem) (a : Cell) (w : BitVec 32) :
    let m' := wr m a 4 (ze (rev32Val w))
    m' a = (w >>> 24).setWidth 8 ∧
    m' (a + 1#64) = (w >>> 16).setWidth 8 ∧
    m' (a + 2#64) = (w >>> 8).setWidth 8 ∧
    m' (a + 3#64) = w.setWidth 8 := by
  have h1 : a + 1#64 ≠ a := by bv_decide
  have h2 : a + 2#64 ≠ a ∧ a + 2#64 ≠ a + 1#64 := ⟨by bv_decide, by bv_decide⟩
  have h3 : a + 3#64 ≠ a ∧ a + 3#64 ≠ a + 1#64 ∧ a + 3#64 ≠ a + 2#64 :=
    ⟨by bv_decide, by bv_decide, by bv_decide⟩
  have ha1 : a + 1 + 1 = a + 2#64 := by bv_omega
  have ha2 : a + 1 + 1 + 1 = a + 3#64 := by bv_omega
  have ha0 : a + 1 = a + 1#64 := rfl
  simp only [wr, upd, rev32Val, ze, ha1, ha2, ha0, h1, h2.1, h2.2, h3.1, h3.2.1, h3.2.2,
    Ne.symm h1, Ne.symm h2.1, Ne.symm h2.2, Ne.symm h3.1, Ne.symm h3.2.1, Ne.symm h3.2.2,
    ite_true, ite_false]
  refine ⟨by bv_decide, by bv_decide, by bv_decide, by bv_decide⟩

/-- Reading 4 little-endian bytes and applying `rev32Val` equals `be32Spec`. -/
theorem rev32_rd4_eq_be32 (m : Mem) (a : Cell) :
    rev32Val ((rd m a 4).setWidth 32) =
      be32Spec (m a) (m (a + 1#64)) (m (a + 2#64)) (m (a + 3#64)) := by
  have ha0 : a + 1 = a + 1#64 := rfl
  have ha1 : a + 1#64 + 1 = a + 2#64 := by bv_omega
  have ha2 : a + 2#64 + 1 = a + 3#64 := by bv_omega
  simp only [rd, rev32Val, be32Spec, ha0, ha1, ha2]
  generalize m a = b0
  generalize m (a + 1#64) = b1
  generalize m (a + 2#64) = b2
  generalize m (a + 3#64) = b3
  bv_decide

/-- Reading back a 4-byte store at the same address returns the low 32 bits. -/
theorem rd4_wr4_same (m : Mem) (a v : Cell) :
    (rd (wr m a 4 v) a 4).setWidth 32 = v.setWidth 32 := by
  simp only [rd, wr, upd]
  bv_decide

/-- A 4-byte store at `a` does not affect a 4-byte read at `b` when `4 ≤ b - a ∧ 4 ≤ a - b`. -/
theorem rd4_wr4_other (m : Mem) (a b v : Cell) (h1 : 4#64 ≤ b - a) (h2 : 4#64 ≤ a - b) :
    rd (wr m a 4 v) b 4 = rd m b 4 := by
  apply rd_congr
  intro i hi
  apply wr_apply_other
  intro j hj
  have hi' : BitVec.ofNat 64 i < 4#64 := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  have hj' : BitVec.ofNat 64 j < 4#64 := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  bv_decide

/-- A 4-byte store at `a` does not affect an 8-byte read at `b` when `4 ≤ b - a ∧ 8 ≤ a - b`. -/
theorem rd8_wr4_other (m : Mem) (a b v : Cell) (h1 : 4#64 ≤ b - a) (h2 : 8#64 ≤ a - b) :
    rd (wr m a 4 v) b 8 = rd m b 8 := by
  apply rd_congr
  intro i hi
  apply wr_apply_other
  intro j hj
  have hi' : BitVec.ofNat 64 i < 8#64 := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  have hj' : BitVec.ofNat 64 j < 4#64 := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  bv_decide

-- ============================================================================
-- 2. `w_sha256out` AArch64 Assembly Refinement
-- ============================================================================

private theorem addr_ne_of_apart4 (a1 a2 ob ob' : Cell)
    (h1 : 4#64 ≤ a2 - a1) (h2 : 4#64 ≤ a1 - a2) (hb : ob < 4#64) (hb' : ob' < 4#64) :
    a1 + ob ≠ a2 + ob' := by
  bv_decide

/-- Loop invariant for `AsmPrims.w_sha256out` (PC 5..11):
runs `8 - i` iterations writing big-endian words `h[i..7]` to `outAddr + 4*i .. outAddr + 31`. -/
private theorem sha256out_loop (stAddr outAddr : Cell) (h : Fin 8 → BitVec 32)
    (hdisj : ∀ (i j : Nat), i < 8 → j < 8 →
      4#64 ≤ (stAddr + BitVec.ofNat 64 (j * 8)) - (outAddr + BitVec.ofNat 64 (i * 4)) ∧
      8#64 ≤ (outAddr + BitVec.ofNat 64 (i * 4)) - (stAddr + BitVec.ofNat 64 (j * 8)))
    (hout_disj : ∀ (i j : Nat), i < 8 → j < 8 → i ≠ j →
      4#64 ≤ (outAddr + BitVec.ofNat 64 (j * 4)) - (outAddr + BitVec.ofNat 64 (i * 4)) ∧
      4#64 ≤ (outAddr + BitVec.ofNat 64 (i * 4)) - (outAddr + BitVec.ofNat 64 (j * 4))) :
    ∀ (rem i : Nat) (st : A64.State),
      i + rem = 8 → rem > 0 →
      getReg st 0 = stAddr →
      getReg st 1 = outAddr →
      getReg st 12 = BitVec.ofNat 64 i →
      (∀ j : Fin 8, (rd st.mem (stAddr + BitVec.ofNat 64 (j.val * 8)) 8).setWidth 32 = h j) →
      ∃ st', A64.run AsmPrims.w_sha256out (6 * rem + 1) 5 st = .ok st' ∧
        getReg st' 20 = getReg st 20 ∧
        getReg st' 21 = getReg st 21 ∧
        getReg st' 22 = getReg st 22 ∧
        getReg st' 23 = getReg st 23 ∧
        (∀ j : Fin 8, i ≤ j.val →
          st'.mem (outAddr + BitVec.ofNat 64 (j.val * 4)) = (h j >>> 24).setWidth 8 ∧
          st'.mem (outAddr + BitVec.ofNat 64 (j.val * 4 + 1)) = (h j >>> 16).setWidth 8 ∧
          st'.mem (outAddr + BitVec.ofNat 64 (j.val * 4 + 2)) = (h j >>> 8).setWidth 8 ∧
          st'.mem (outAddr + BitVec.ofNat 64 (j.val * 4 + 3)) = (h j).setWidth 8) ∧
        (∀ x : Cell, (∀ j : Nat, i ≤ j → j < 8 → ∀ b : Nat, b < 4 → x ≠ outAddr + BitVec.ofNat 64 (j * 4 + b)) →
          st'.mem x = st.mem x) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ rem ih =>
    intro i st hi _ hx0 hx1 hx12 hstate
    have hi8 : i < 8 := by omega
    have hshift3 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (i * 8) := by bv_omega
    have hshift2 : BitVec.ofNat 64 i <<< 2 = BitVec.ofNat 64 (i * 4) := by bv_omega
    have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by bv_omega
    let wi := h ⟨i, hi8⟩
    have hwi : (rd st.mem (stAddr + BitVec.ofNat 64 (i * 8)) 8).setWidth 32 = wi := hstate ⟨i, hi8⟩
    let m1 := wr st.mem (outAddr + BitVec.ofNat 64 (i * 4)) 4 (ze (rev32Val wi))
    let st1 : A64.State :=
      { regs := (setReg (setReg (setReg st 13 (rd st.mem (stAddr + BitVec.ofNat 64 (i * 8)) 8))
                  13 (ze (rev32Val wi))) 12 (BitVec.ofNat 64 (i + 1))).regs
        mem := m1
        flags := subFlags (BitVec.ofNat 64 (i + 1)) 8#64 }
    have hstep6 : ∀ d,
        A64.run AsmPrims.w_sha256out (d + 6) 5 st =
          A64.run AsmPrims.w_sha256out d (if (BitVec.ofNat 64 (i + 1)).ult 8#64 then 5 else 11) st1 := by
      intro d
      have hx0' : st.regs 0 = stAddr := by simpa [getReg] using hx0
      have hx1' : st.regs 1 = outAddr := by simpa [getReg] using hx1
      have hx12' : st.regs 12 = BitVec.ofNat 64 i := by simpa [getReg] using hx12
      simp only [AsmPrims.w_sha256out, A64.run, A64.step, List.getElem?_cons_zero, List.getElem?_cons_succ,
        hx0', hx1', hx12', hshift3, hshift2, hwi, hi1, condHolds_subFlags_lo, getReg, setReg, ze,
        show (0 : A64.Reg) ≠ 31 by decide, show (0 : A64.Reg) ≠ 13 by decide,
        show (13 : A64.Reg) ≠ 31 by decide, show (12 : A64.Reg) ≠ 31 by decide,
        show (1 : A64.Reg) ≠ 13 by decide, show (12 : A64.Reg) ≠ 13 by decide,
        show (1 : A64.Reg) ≠ 31 by decide,
        show (5 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 11 from rfl,
        ite_true, ite_false]
      simp only [st1, m1, setReg, ze, hx0', hx1', hx12', hshift3, hshift2, hwi, hi1,
        show (13 : A64.Reg) ≠ 31 by decide, show (12 : A64.Reg) ≠ 31 by decide, ite_false]
    have hbytes_i := wr4_rev32_bytes st.mem (outAddr + BitVec.ofNat 64 (i * 4)) wi
    have ha1 : outAddr + BitVec.ofNat 64 (i * 4) + 1#64 = outAddr + BitVec.ofNat 64 (i * 4 + 1) := by bv_omega
    have ha2 : outAddr + BitVec.ofNat 64 (i * 4) + 2#64 = outAddr + BitVec.ofNat 64 (i * 4 + 2) := by bv_omega
    have ha3 : outAddr + BitVec.ofNat 64 (i * 4) + 3#64 = outAddr + BitVec.ofNat 64 (i * 4 + 3) := by bv_omega
    rw [ha1, ha2, ha3] at hbytes_i
    by_cases hlast : rem = 0
    · subst hlast
      have hi7 : i = 7 := by omega
      subst hi7
      have hult : (BitVec.ofNat 64 (7 + 1)).ult 8#64 = false := by decide
      have hrun : A64.run AsmPrims.w_sha256out 7 5 st = .ok st1 := by
        rw [show (7 : Nat) = 1 + 6 by omega, hstep6 1, hult]
        simp [AsmPrims.w_sha256out, A64.run, A64.step]
      refine ⟨st1, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [st1, getReg, setReg]
      · simp [st1, getReg, setReg]
      · simp [st1, getReg, setReg]
      · simp [st1, getReg, setReg]
      · intro j hj
        rcases j with ⟨jv, hjv⟩
        dsimp only at hj
        have : jv = 7 := by omega
        subst this
        exact hbytes_i
      · intro x hx
        apply wr_apply_other
        intro b hb
        have := hx 7 (Nat.le_refl 7) (by omega) b hb
        rwa [show outAddr + BitVec.ofNat 64 (7 * 4) + BitVec.ofNat 64 b =
                 outAddr + BitVec.ofNat 64 (7 * 4 + b) by bv_omega]
    · have hult : (BitVec.ofNat 64 (i + 1)).ult 8#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hstate1 : ∀ j : Fin 8, (rd st1.mem (stAddr + BitVec.ofNat 64 (j.val * 8)) 8).setWidth 32 = h j := by
        intro j
        have hd := hdisj i j.val hi8 j.isLt
        simp only [st1, m1]
        rw [rd8_wr4_other _ _ _ _ hd.1 hd.2]
        exact hstate j
      obtain ⟨st', hrun', hr20, hr21, hr22, hr23, hmem', hpres'⟩ :=
        ih (i + 1) st1 (by omega) (by omega)
          (by simp [st1, getReg, setReg]; exact hx0)
          (by simp [st1, getReg, setReg]; exact hx1)
          (by simp [st1, getReg, setReg])
          hstate1
      have hrun : A64.run AsmPrims.w_sha256out (6 * (rem + 1) + 1) 5 st = .ok st' := by
        rw [show 6 * (rem + 1) + 1 = (6 * rem + 1) + 6 by omega, hstep6 (6 * rem + 1), hult]
        simp only [ite_true]
        exact hrun'
      refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr20]; simp [st1, getReg, setReg]
      · rw [hr21]; simp [st1, getReg, setReg]
      · rw [hr22]; simp [st1, getReg, setReg]
      · rw [hr23]; simp [st1, getReg, setReg]
      · intro j hj
        by_cases hji : j.val = i
        · have hjeq : j = ⟨i, hi8⟩ := by ext; exact hji
          subst hjeq
          have hkeep : ∀ b : Nat, b < 4 → st'.mem (outAddr + BitVec.ofNat 64 (i * 4 + b)) =
              st1.mem (outAddr + BitVec.ofNat 64 (i * 4 + b)) := by
            intro b hb
            apply hpres'
            intro j' hj'1 hj'2 b' hb'
            have hd := hout_disj j' i hj'2 hi8 (by omega)
            have h1 := hd.1; have h2 := hd.2
            have hb_lt : BitVec.ofNat 64 b < 4#64 := by
              simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
            have hb'_lt : BitVec.ofNat 64 b' < 4#64 := by
              simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
            have heq1 : outAddr + BitVec.ofNat 64 (i * 4 + b) = outAddr + BitVec.ofNat 64 (i * 4) + BitVec.ofNat 64 b := by bv_omega
            have heq2 : outAddr + BitVec.ofNat 64 (j' * 4 + b') = outAddr + BitVec.ofNat 64 (j' * 4) + BitVec.ofNat 64 b' := by bv_omega
            rw [heq1, heq2]
            exact addr_ne_of_apart4 _ _ _ _ h2 h1 hb_lt hb'_lt
          have hk0 := hkeep 0 (by omega); simp only [Nat.add_zero] at hk0
          rw [hk0, hkeep 1 (by omega), hkeep 2 (by omega), hkeep 3 (by omega)]
          exact hbytes_i
        · exact hmem' j (by omega)
      · intro x hx
        rw [hpres' x (fun j hj1 hj2 b hb => hx j (by omega) hj2 b hb)]
        simp only [st1, m1]
        apply wr_apply_other
        intro b hb
        have := hx i (Nat.le_refl i) hi8 b hb
        rwa [show outAddr + BitVec.ofNat 64 (i * 4) + BitVec.ofNat 64 b =
                 outAddr + BitVec.ofNat 64 (i * 4 + b) by bv_omega]

/-- **V5 ↔ V8 Theorem 1 (`AsmPrims.w_sha256out` refines `Crypto.sha256OutBytes`):**
Running the actual disassembled AArch64 `w_sha256out` from `build/virt/kernel.o` pops
`(state, out)` from the Forth data stack (`x22` / `[x20]`), writes all 32 big-endian bytes
`Crypto.sha256OutBytes` to `out..out+31`, preserves every byte outside `out..out+31`,
and preserves `x21` (RSP) and `x23` (UP). -/
theorem sha256_out_asm_refines (st : A64.State) (stAddr outAddr nextTos : Cell)
    (h : Fin 8 → BitVec 32)
    (htos : getReg st 22 = outAddr)
    (hnos : rd st.mem (getReg st 20) 8 = stAddr)
    (hnext : rd st.mem (getReg st 20 + 8#64) 8 = nextTos)
    (hdisj : ∀ (i j : Nat), i < 8 → j < 8 →
      4#64 ≤ (stAddr + BitVec.ofNat 64 (j * 8)) - (outAddr + BitVec.ofNat 64 (i * 4)) ∧
      8#64 ≤ (outAddr + BitVec.ofNat 64 (i * 4)) - (stAddr + BitVec.ofNat 64 (j * 8)))
    (hout_disj : ∀ (i j : Nat), i < 8 → j < 8 → i ≠ j →
      4#64 ≤ (outAddr + BitVec.ofNat 64 (j * 4)) - (outAddr + BitVec.ofNat 64 (i * 4)) ∧
      4#64 ≤ (outAddr + BitVec.ofNat 64 (i * 4)) - (outAddr + BitVec.ofNat 64 (j * 4)))
    (hstate : ∀ j : Fin 8, (rd st.mem (stAddr + BitVec.ofNat 64 (j.val * 8)) 8).setWidth 32 = h j) :
    ∃ st', A64.run AsmPrims.w_sha256out 54 0 st = .ok st' ∧
      getReg st' 20 = getReg st 20 + 16#64 ∧
      getReg st' 21 = getReg st 21 ∧
      getReg st' 22 = nextTos ∧
      getReg st' 23 = getReg st 23 ∧
      (∀ j : Fin 8,
        st'.mem (outAddr + BitVec.ofNat 64 (j.val * 4)) = (h j >>> 24).setWidth 8 ∧
        st'.mem (outAddr + BitVec.ofNat 64 (j.val * 4 + 1)) = (h j >>> 16).setWidth 8 ∧
        st'.mem (outAddr + BitVec.ofNat 64 (j.val * 4 + 2)) = (h j >>> 8).setWidth 8 ∧
        st'.mem (outAddr + BitVec.ofNat 64 (j.val * 4 + 3)) = (h j).setWidth 8) ∧
      (∀ x : Cell, (∀ j : Nat, j < 8 → ∀ b : Nat, b < 4 → x ≠ outAddr + BitVec.ofNat 64 (j * 4 + b)) →
        st'.mem x = st.mem x) := by
  let st0 := setReg (setReg (setReg (setReg (setReg (setReg (setReg st 1 outAddr)
      20 (getReg st 20 + 8#64)) 22 stAddr) 0 stAddr) 20 (getReg st 20 + 16#64)) 22 nextTos) 12 0#64
  have hpro_gen : ∀ d, A64.run AsmPrims.w_sha256out (d + 5) 0 st = A64.run AsmPrims.w_sha256out d 5 st0 := by
    intro d
    have hr22 : st.regs 22 = outAddr := by simpa [getReg] using htos
    have hr20 : rd st.mem (st.regs 20) 8 = stAddr := by simpa [getReg] using hnos
    have hr20_8 : rd st.mem (st.regs 20 + 8#64) 8 = nextTos := by simpa [getReg] using hnext
    simp only [AsmPrims.w_sha256out, A64.run, A64.step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      getReg, setReg, hr22, hr20, hr20_8,
      show BitVec.ofInt 64 8 = 8#64 from rfl,
      show st.regs 20 + 8#64 + 8#64 = st.regs 20 + 16#64 by bv_omega,
      show (0 + 1 + 1 + 1 + 1 + 1 : Nat) = 5 from rfl,
      show (1 : A64.Reg) ≠ 31 by decide, show (20 : A64.Reg) ≠ 31 by decide, show (22 : A64.Reg) ≠ 31 by decide,
      show (0 : A64.Reg) ≠ 31 by decide, show (12 : A64.Reg) ≠ 31 by decide,
      show (20 : A64.Reg) ≠ 1 by decide, show (22 : A64.Reg) ≠ 20 by decide, show (20 : A64.Reg) ≠ 22 by decide,
      show (20 : A64.Reg) ≠ 0 by decide, ite_true, ite_false, st0]
  have hpro : A64.run AsmPrims.w_sha256out 54 0 st = A64.run AsmPrims.w_sha256out 49 5 st0 := hpro_gen 49
  obtain ⟨st', hrun', hr20, hr21, hr22, hr23, hmem', hpres'⟩ :=
    sha256out_loop stAddr outAddr h hdisj hout_disj 8 0 st0 rfl (by omega)
      (by simp [st0, getReg, setReg])
      (by simp [st0, getReg, setReg])
      (by simp [st0, getReg, setReg])
      (by intro j; exact hstate j)
  refine ⟨st', by rw [hpro]; exact hrun', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr20]; simp [st0, getReg, setReg]
  · rw [hr21]; simp [st0, getReg, setReg]
  · rw [hr22]; simp [st0, getReg, setReg]
  · rw [hr23]; simp [st0, getReg, setReg]
  · intro j; exact hmem' j (Nat.zero_le _)
  · intro x hx; exact hpres' x (fun j _ hj b hb => hx j hj b hb)

-- ============================================================================
-- 3. `w_sha256block` AArch64 Assembly Refinement (FIPS 180-4)
-- ============================================================================

private theorem sched_bv_eq (w2 w7 w15 w16 : BitVec 32) :
    ((((ror32Val w2 17 ^^^ ror32Val w2 19) ^^^ (w2 >>> 10)) +
      ((ror32Val w15 7 ^^^ ror32Val w15 18) ^^^ (w15 >>> 3))) + w16 + w7) =
    smallSigma1Spec w2 + w7 + smallSigma0Spec w15 + w16 := by
  unfold smallSigma1Spec smallSigma0Spec ror32Spec ror32Val
  bv_decide

private theorem t1_bv_eq (ev f g h ki wi : BitVec 32) :
    ((((ror32Val ev 6 ^^^ ror32Val ev 11) ^^^ ror32Val ev 25) +
      ((ev &&& f) ^^^ (g &&& ~~~ev))) + h + ki + wi) =
    h + bigSigma1Spec ev + chSpec ev f g + ki + wi := by
  unfold bigSigma1Spec chSpec ror32Spec ror32Val
  bv_decide

private theorem t2_bv_eq (a b c : BitVec 32) :
    (((ror32Val a 2 ^^^ ror32Val a 13) ^^^ ror32Val a 22) +
      (((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c))) =
    bigSigma0Spec a + majSpec a b c := by
  unfold bigSigma0Spec majSpec ror32Spec ror32Val
  bv_decide

/-- **Single-word message-schedule step (PC 15..35 of `AsmPrims.w_sha256block`):**
proves that one iteration of Loop 2 (`16 ≤ i < 64`) computes the exact FIPS 180-4
message schedule recurrence `smallSigma1(W[i-2]) + W[i-7] + smallSigma0(W[i-15]) + W[i-16]`
and stores it at `wAddr + 4*i`! -/
theorem sha256block_sched_step (wAddr : Cell) (i : Nat) (hi16 : 16 ≤ i) (hi64 : i < 64)
    (st : A64.State)
    (hx2 : getReg st 2 = wAddr)
    (hx12 : getReg st 12 = BitVec.ofNat 64 i) :
    let w2  := (rd st.mem (wAddr + BitVec.ofNat 64 ((i - 2) * 4)) 4).setWidth 32
    let w7  := (rd st.mem (wAddr + BitVec.ofNat 64 ((i - 7) * 4)) 4).setWidth 32
    let w15 := (rd st.mem (wAddr + BitVec.ofNat 64 ((i - 15) * 4)) 4).setWidth 32
    let w16 := (rd st.mem (wAddr + BitVec.ofNat 64 ((i - 16) * 4)) 4).setWidth 32
    let wi  := smallSigma1Spec w2 + w7 + smallSigma0Spec w15 + w16
    ∀ d, ∃ st',
      A64.run AsmPrims.w_sha256block (d + 21) 15 st =
        A64.run AsmPrims.w_sha256block d (if i + 1 < 64 then 15 else 36) st' ∧
      st'.mem = wr st.mem (wAddr + BitVec.ofNat 64 (i * 4)) 4 (ze wi) ∧
      getReg st' 0 = getReg st 0 ∧
      getReg st' 1 = getReg st 1 ∧
      getReg st' 2 = wAddr ∧
      getReg st' 3 = getReg st 3 ∧
      getReg st' 12 = BitVec.ofNat 64 (i + 1) ∧
      getReg st' 20 = getReg st 20 ∧
      getReg st' 21 = getReg st 21 ∧
      getReg st' 22 = getReg st 22 ∧
      getReg st' 23 = getReg st 23 := by
  intro w2 w7 w15 w16 wi d
  have hs2  : (BitVec.ofNat 64 i - 2#64) <<< 2 = BitVec.ofNat 64 ((i - 2) * 4) := by bv_omega
  have hs7  : (BitVec.ofNat 64 i - 7#64) <<< 2 = BitVec.ofNat 64 ((i - 7) * 4) := by bv_omega
  have hs15 : (BitVec.ofNat 64 i - 15#64) <<< 2 = BitVec.ofNat 64 ((i - 15) * 4) := by bv_omega
  have hs16 : (BitVec.ofNat 64 i - 16#64) <<< 2 = BitVec.ofNat 64 ((i - 16) * 4) := by bv_omega
  have hsi  : BitVec.ofNat 64 i <<< 2 = BitVec.ofNat 64 (i * 4) := by bv_omega
  have hi1  : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by bv_omega
  have hult : (BitVec.ofNat 64 (i + 1)).ult 64#64 = decide (i + 1 < 64) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hval :
      ((((ror32Val w2 17 ^^^ ror32Val w2 19) ^^^ (w2 >>> 10)) +
        ((ror32Val w15 7 ^^^ ror32Val w15 18) ^^^ (w15 >>> 3))) + w16 + w7) = wi :=
    sched_bv_eq w2 w7 w15 w16
  have hx2' : st.regs 2 = wAddr := by simpa [getReg] using hx2
  have hx12' : st.regs 12 = BitVec.ofNat 64 i := by simpa [getReg] using hx12
  let st' : A64.State :=
    { regs := fun r =>
        if r = 12 then BitVec.ofNat 64 (i + 1)
        else if r = 15 then ze wi
        else if r = 14 then (rd st.mem (wAddr + BitVec.ofNat 64 ((i - 7) * 4)) 4)
        else if r = 13 then BitVec.ofNat 64 i - 7#64
        else if r = 24 then ze (smallSigma0Spec w15)
        else st.regs r
      mem := wr st.mem (wAddr + BitVec.ofNat 64 (i * 4)) 4 (ze wi)
      flags := subFlags (BitVec.ofNat 64 (i + 1)) 64#64 }
  refine ⟨st', ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [AsmPrims.w_sha256block, A64.run, A64.step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      getReg, setReg, hx2', hx12', hs2, hs7, hs15, hs16, hsi, hi1, setWidth_ze, ze,
      condHolds_subFlags_lo, hult,
      show (12 : A64.Reg) ≠ 31 by decide, show (13 : A64.Reg) ≠ 31 by decide, show (14 : A64.Reg) ≠ 31 by decide,
      show (15 : A64.Reg) ≠ 31 by decide, show (24 : A64.Reg) ≠ 31 by decide, show (2 : A64.Reg) ≠ 31 by decide,
      show (2 : A64.Reg) ≠ 13 by decide, show (2 : A64.Reg) ≠ 14 by decide, show (2 : A64.Reg) ≠ 15 by decide,
      show (2 : A64.Reg) ≠ 24 by decide, show (12 : A64.Reg) ≠ 13 by decide, show (12 : A64.Reg) ≠ 14 by decide,
      show (12 : A64.Reg) ≠ 15 by decide, show (12 : A64.Reg) ≠ 24 by decide,
      show (13 : A64.Reg) ≠ 14 by decide, show (13 : A64.Reg) ≠ 15 by decide, show (13 : A64.Reg) ≠ 24 by decide,
      show (14 : A64.Reg) ≠ 15 by decide, show (14 : A64.Reg) ≠ 24 by decide, show (15 : A64.Reg) ≠ 24 by decide,
      show (14 : A64.Reg) ≠ 13 by decide, show (15 : A64.Reg) ≠ 13 by decide, show (24 : A64.Reg) ≠ 13 by decide,
      show (15 : A64.Reg) ≠ 14 by decide, show (24 : A64.Reg) ≠ 14 by decide, show (24 : A64.Reg) ≠ 15 by decide,
      show (15 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 36 from rfl,
      ite_true, ite_false]
    have hpc : (if decide (i + 1 < 64) = true then 15 else 36) = (if i + 1 < 64 then 15 else 36) := by
      by_cases hlt : i + 1 < 64 <;> simp [hlt]
    rw [hpc]
    congr 1
    simp only [st', ze]
    congr 1
    · funext r
      by_cases h12 : r = 12
      · simp [h12]
      · by_cases h15 : r = 15
        · simp [h12, h15]; exact congrArg (BitVec.setWidth 64) hval
        · by_cases h14 : r = 14
          · simp [h12, h15, h14]
          · by_cases h13 : r = 13
            · simp [h12, h15, h14, h13]
            · by_cases h24 : r = 24
              · simp [h12, h15, h14, h13, h24]
                exact congrArg (BitVec.setWidth 64)
                  (show (ror32Val w15 7 ^^^ ror32Val w15 18) ^^^ w15 >>> 3 = smallSigma0Spec w15 by
                    unfold smallSigma0Spec ror32Spec ror32Val; rfl)
              · simp [h12, h15, h14, h13, h24]
    · exact congrArg (wr st.mem (wAddr + BitVec.ofNat 64 (i * 4)) 4) (congrArg (BitVec.setWidth 64) hval)
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]; exact hx2'
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]

/-- **Single FIPS 180-4 compression round (PC 41..72 of `AsmPrims.w_sha256block`):**
proves that one iteration of Loop 3 (`0 ≤ i < 64`) updates working registers `w4..w11`
to the **EXACT** `Crypto.shaRoundSpec K[i] W[i] (a, b, c, d, e, f, g, h)` with zero memory writes! -/
theorem sha256block_round_step (wAddr kAddr : Cell) (i : Nat) (hi64 : i < 64)
    (a b c d ev f g h : BitVec 32) (st : A64.State)
    (hx2 : getReg st 2 = wAddr)
    (hx3 : getReg st 3 = kAddr)
    (hx12 : getReg st 12 = BitVec.ofNat 64 i)
    (h4 : (getReg st 4).setWidth 32 = a) (h5 : (getReg st 5).setWidth 32 = b)
    (h6 : (getReg st 6).setWidth 32 = c) (h7 : (getReg st 7).setWidth 32 = d)
    (h8 : (getReg st 8).setWidth 32 = ev) (h9 : (getReg st 9).setWidth 32 = f)
    (h10 : (getReg st 10).setWidth 32 = g) (h11 : (getReg st 11).setWidth 32 = h) :
    let ki := (rd st.mem (kAddr + BitVec.ofNat 64 (i * 8)) 8).setWidth 32
    let wi := (rd st.mem (wAddr + BitVec.ofNat 64 (i * 4)) 4).setWidth 32
    let (a', b', c', d', e', f', g', h') := shaRoundSpec ki wi (a, b, c, d, ev, f, g, h)
    ∀ fuel, ∃ st',
      A64.run AsmPrims.w_sha256block (fuel + 32) 41 st =
        A64.run AsmPrims.w_sha256block fuel (if i + 1 < 64 then 41 else 73) st' ∧
      st'.mem = st.mem ∧
      getReg st' 1 = getReg st 1 ∧
      getReg st' 2 = wAddr ∧
      getReg st' 3 = kAddr ∧
      getReg st' 12 = BitVec.ofNat 64 (i + 1) ∧
      getReg st' 20 = getReg st 20 ∧
      getReg st' 21 = getReg st 21 ∧
      getReg st' 22 = getReg st 22 ∧
      getReg st' 23 = getReg st 23 ∧
      (getReg st' 4).setWidth 32 = a' ∧
      (getReg st' 5).setWidth 32 = b' ∧
      (getReg st' 6).setWidth 32 = c' ∧
      (getReg st' 7).setWidth 32 = d' ∧
      (getReg st' 8).setWidth 32 = e' ∧
      (getReg st' 9).setWidth 32 = f' ∧
      (getReg st' 10).setWidth 32 = g' ∧
      (getReg st' 11).setWidth 32 = h' := by
  intro ki wi
  dsimp only [shaRoundSpec]
  intro fuel
  have hsh3 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (i * 8) := by bv_omega
  have hsh2 : BitVec.ofNat 64 i <<< 2 = BitVec.ofNat 64 (i * 4) := by bv_omega
  have hi1  : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by bv_omega
  have hult : (BitVec.ofNat 64 (i + 1)).ult 64#64 = decide (i + 1 < 64) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have ht1 :
      ((((ror32Val ev 6 ^^^ ror32Val ev 11) ^^^ ror32Val ev 25) +
        ((ev &&& f) ^^^ (g &&& ~~~ev))) + h + ki + wi) =
      h + bigSigma1Spec ev + chSpec ev f g + ki + wi :=
    t1_bv_eq ev f g h ki wi
  have ht2 :
      (((ror32Val a 2 ^^^ ror32Val a 13) ^^^ ror32Val a 22) +
        (((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c))) =
      bigSigma0Spec a + majSpec a b c :=
    t2_bv_eq a b c
  let t1 := h + bigSigma1Spec ev + chSpec ev f g + ki + wi
  let t2 := bigSigma0Spec a + majSpec a b c
  have hx2' : st.regs 2 = wAddr := by simpa [getReg] using hx2
  have hx3' : st.regs 3 = kAddr := by simpa [getReg] using hx3
  have hx12' : st.regs 12 = BitVec.ofNat 64 i := by simpa [getReg] using hx12
  have h4' : (st.regs 4).setWidth 32 = a := by simpa [getReg] using h4
  have h5' : (st.regs 5).setWidth 32 = b := by simpa [getReg] using h5
  have h6' : (st.regs 6).setWidth 32 = c := by simpa [getReg] using h6
  have h7' : (st.regs 7).setWidth 32 = d := by simpa [getReg] using h7
  have h8' : (st.regs 8).setWidth 32 = ev := by simpa [getReg] using h8
  have h9' : (st.regs 9).setWidth 32 = f := by simpa [getReg] using h9
  have h10' : (st.regs 10).setWidth 32 = g := by simpa [getReg] using h10
  have h11' : (st.regs 11).setWidth 32 = h := by simpa [getReg] using h11
  let st_t1 : A64.State :=
    { regs := fun r =>
        if r = 13 then ze t1
        else if r = 14 then rd st.mem (wAddr + BitVec.ofNat 64 (i * 4)) 4
        else if r = 15 then ze (g &&& ~~~ev)
        else st.regs r
      mem := st.mem
      flags := st.flags }
  have hs1 : ∀ f0, A64.run AsmPrims.w_sha256block (f0 + 12) 41 st = A64.run AsmPrims.w_sha256block f0 53 st_t1 := by
    intro f0
    simp only [AsmPrims.w_sha256block, A64.run, A64.step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      getReg, setReg, hx2', hx3', hx12', h8', h9', h10', h11', hsh3, hsh2, setWidth_ze, ze, ht1,
      show (13 : A64.Reg) ≠ 31 by decide, show (14 : A64.Reg) ≠ 31 by decide, show (15 : A64.Reg) ≠ 31 by decide,
      show (8 : A64.Reg) ≠ 31 by decide, show (9 : A64.Reg) ≠ 31 by decide, show (10 : A64.Reg) ≠ 31 by decide,
      show (11 : A64.Reg) ≠ 31 by decide, show (12 : A64.Reg) ≠ 31 by decide, show (2 : A64.Reg) ≠ 31 by decide,
      show (3 : A64.Reg) ≠ 31 by decide,
      show (8 : A64.Reg) ≠ 13 by decide, show (9 : A64.Reg) ≠ 13 by decide, show (10 : A64.Reg) ≠ 13 by decide,
      show (11 : A64.Reg) ≠ 13 by decide, show (12 : A64.Reg) ≠ 13 by decide, show (2 : A64.Reg) ≠ 13 by decide,
      show (3 : A64.Reg) ≠ 13 by decide, show (14 : A64.Reg) ≠ 13 by decide, show (15 : A64.Reg) ≠ 13 by decide,
      show (8 : A64.Reg) ≠ 14 by decide, show (10 : A64.Reg) ≠ 14 by decide, show (11 : A64.Reg) ≠ 14 by decide,
      show (12 : A64.Reg) ≠ 14 by decide, show (2 : A64.Reg) ≠ 14 by decide, show (3 : A64.Reg) ≠ 14 by decide,
      show (13 : A64.Reg) ≠ 14 by decide, show (15 : A64.Reg) ≠ 14 by decide,
      show (11 : A64.Reg) ≠ 15 by decide, show (12 : A64.Reg) ≠ 15 by decide, show (2 : A64.Reg) ≠ 15 by decide,
      show (3 : A64.Reg) ≠ 15 by decide, show (13 : A64.Reg) ≠ 15 by decide, show (14 : A64.Reg) ≠ 15 by decide,
      show (41 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 53 from rfl,
      ite_true, ite_false]
    congr 1
    simp only [st_t1, ze]
    congr 1
    funext r
    by_cases h13 : r = 13
    · simp [h13]; exact congrArg (BitVec.setWidth 64) ht1
    · by_cases h14 : r = 14 <;> by_cases h15 : r = 15 <;> simp [h13, h14, h15]
  let st_t2 : A64.State :=
    { regs := fun r =>
        if r = 14 then ze t2
        else if r = 15 then ze (((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c))
        else if r = 24 then ze (b &&& c)
        else st_t1.regs r
      mem := st.mem
      flags := st.flags }
  have hs2 : ∀ f0, A64.run AsmPrims.w_sha256block (f0 + 9) 53 st_t1 = A64.run AsmPrims.w_sha256block f0 62 st_t2 := by
    intro f0
    have h4t : (st_t1.regs 4).setWidth 32 = a := by simp [st_t1]; exact h4'
    have h5t : (st_t1.regs 5).setWidth 32 = b := by simp [st_t1]; exact h5'
    have h6t : (st_t1.regs 6).setWidth 32 = c := by simp [st_t1]; exact h6'
    simp only [AsmPrims.w_sha256block, A64.run, A64.step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      getReg, setReg, h4t, h5t, h6t, setWidth_ze, ze, ht2,
      show (14 : A64.Reg) ≠ 31 by decide, show (15 : A64.Reg) ≠ 31 by decide, show (24 : A64.Reg) ≠ 31 by decide,
      show (4 : A64.Reg) ≠ 31 by decide, show (5 : A64.Reg) ≠ 31 by decide, show (6 : A64.Reg) ≠ 31 by decide,
      show (4 : A64.Reg) ≠ 14 by decide, show (5 : A64.Reg) ≠ 14 by decide, show (6 : A64.Reg) ≠ 14 by decide,
      show (4 : A64.Reg) ≠ 15 by decide, show (5 : A64.Reg) ≠ 15 by decide, show (6 : A64.Reg) ≠ 15 by decide,
      show (14 : A64.Reg) ≠ 15 by decide, show (14 : A64.Reg) ≠ 24 by decide, show (15 : A64.Reg) ≠ 24 by decide,
      show (5 : A64.Reg) ≠ 24 by decide, show (6 : A64.Reg) ≠ 24 by decide, show (24 : A64.Reg) ≠ 15 by decide,
      show (53 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 62 from rfl,
      ite_true, ite_false]
    congr 1
    simp only [st_t2, ze]
    congr 1
    funext r
    by_cases h14 : r = 14
    · simp [h14, t2]
    · by_cases h15 : r = 15 <;> by_cases h24 : r = 24 <;> simp [h14, h15, h24]
  let st_end : A64.State :=
    { regs := fun r =>
        if r = 12 then BitVec.ofNat 64 (i + 1)
        else if r = 4 then ze (t1 + t2)
        else if r = 5 then ze a
        else if r = 6 then ze b
        else if r = 7 then ze c
        else if r = 8 then ze (d + t1)
        else if r = 9 then ze ev
        else if r = 10 then ze f
        else if r = 11 then ze g
        else st_t2.regs r
      mem := st.mem
      flags := subFlags (BitVec.ofNat 64 (i + 1)) 64#64 }
  have hs3 : ∀ f0, A64.run AsmPrims.w_sha256block (f0 + 11) 62 st_t2 =
      A64.run AsmPrims.w_sha256block f0 (if i + 1 < 64 then 41 else 73) st_end := by
    intro f0
    have h4t : (st_t2.regs 4).setWidth 32 = a := by simp [st_t2, st_t1]; exact h4'
    have h5t : (st_t2.regs 5).setWidth 32 = b := by simp [st_t2, st_t1]; exact h5'
    have h6t : (st_t2.regs 6).setWidth 32 = c := by simp [st_t2, st_t1]; exact h6'
    have h7t : (st_t2.regs 7).setWidth 32 = d := by simp [st_t2, st_t1]; exact h7'
    have h8t : (st_t2.regs 8).setWidth 32 = ev := by simp [st_t2, st_t1]; exact h8'
    have h9t : (st_t2.regs 9).setWidth 32 = f := by simp [st_t2, st_t1]; exact h9'
    have h10t : (st_t2.regs 10).setWidth 32 = g := by simp [st_t2, st_t1]; exact h10'
    have h12t : st_t2.regs 12 = BitVec.ofNat 64 i := by simp [st_t2, st_t1]; exact hx12'
    have h13t : (st_t2.regs 13).setWidth 32 = t1 := by simp [st_t2, st_t1, setWidth_ze]
    have h14t : (st_t2.regs 14).setWidth 32 = t2 := by simp [st_t2, setWidth_ze]
    simp only [AsmPrims.w_sha256block, A64.run, A64.step, List.getElem?_cons_zero, List.getElem?_cons_succ,
      getReg, setReg, h4t, h5t, h6t, h7t, h8t, h9t, h10t, h12t, h13t, h14t, hi1, setWidth_ze, ze,
      condHolds_subFlags_lo, hult,
      show (4 : A64.Reg) ≠ 31 by decide, show (5 : A64.Reg) ≠ 31 by decide, show (6 : A64.Reg) ≠ 31 by decide,
      show (7 : A64.Reg) ≠ 31 by decide, show (8 : A64.Reg) ≠ 31 by decide, show (9 : A64.Reg) ≠ 31 by decide,
      show (10 : A64.Reg) ≠ 31 by decide, show (11 : A64.Reg) ≠ 31 by decide, show (12 : A64.Reg) ≠ 31 by decide,
      show (13 : A64.Reg) ≠ 31 by decide, show (14 : A64.Reg) ≠ 31 by decide,
      show (9 : A64.Reg) ≠ 11 by decide, show (8 : A64.Reg) ≠ 10 by decide, show (8 : A64.Reg) ≠ 11 by decide,
      show (7 : A64.Reg) ≠ 9 by decide, show (7 : A64.Reg) ≠ 10 by decide, show (7 : A64.Reg) ≠ 11 by decide,
      show (13 : A64.Reg) ≠ 9 by decide, show (13 : A64.Reg) ≠ 10 by decide, show (13 : A64.Reg) ≠ 11 by decide,
      show (6 : A64.Reg) ≠ 8 by decide, show (6 : A64.Reg) ≠ 9 by decide, show (6 : A64.Reg) ≠ 10 by decide, show (6 : A64.Reg) ≠ 11 by decide,
      show (5 : A64.Reg) ≠ 7 by decide, show (5 : A64.Reg) ≠ 8 by decide, show (5 : A64.Reg) ≠ 9 by decide, show (5 : A64.Reg) ≠ 10 by decide, show (5 : A64.Reg) ≠ 11 by decide,
      show (4 : A64.Reg) ≠ 6 by decide, show (4 : A64.Reg) ≠ 7 by decide, show (4 : A64.Reg) ≠ 8 by decide, show (4 : A64.Reg) ≠ 9 by decide, show (4 : A64.Reg) ≠ 10 by decide, show (4 : A64.Reg) ≠ 11 by decide,
      show (13 : A64.Reg) ≠ 5 by decide, show (13 : A64.Reg) ≠ 6 by decide, show (13 : A64.Reg) ≠ 7 by decide, show (13 : A64.Reg) ≠ 8 by decide,
      show (14 : A64.Reg) ≠ 5 by decide, show (14 : A64.Reg) ≠ 6 by decide, show (14 : A64.Reg) ≠ 7 by decide, show (14 : A64.Reg) ≠ 8 by decide,
      show (14 : A64.Reg) ≠ 9 by decide, show (14 : A64.Reg) ≠ 10 by decide, show (14 : A64.Reg) ≠ 11 by decide,
      show (12 : A64.Reg) ≠ 4 by decide, show (12 : A64.Reg) ≠ 5 by decide, show (12 : A64.Reg) ≠ 6 by decide, show (12 : A64.Reg) ≠ 7 by decide,
      show (12 : A64.Reg) ≠ 8 by decide, show (12 : A64.Reg) ≠ 9 by decide, show (12 : A64.Reg) ≠ 10 by decide, show (12 : A64.Reg) ≠ 11 by decide,
      show (62 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 73 from rfl,
      ite_true, ite_false]
    have hpc : (if decide (i + 1 < 64) = true then 41 else 73) = (if i + 1 < 64 then 41 else 73) := by
      by_cases hlt : i + 1 < 64 <;> simp [hlt]
    rw [hpc]
  refine ⟨st_end, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show fuel + 32 = ((fuel + 11) + 9) + 12 by omega, hs1, hs2, hs3]
  · simp [st_end, st_t2, st_t1, getReg]
  · simp [st_end, st_t2, st_t1, getReg]; exact hx2'
  · simp [st_end, st_t2, st_t1, getReg]; exact hx3'
  · simp [st_end, getReg]
  · simp [st_end, st_t2, st_t1, getReg]
  · simp [st_end, st_t2, st_t1, getReg]
  · simp [st_end, st_t2, st_t1, getReg]
  · simp [st_end, st_t2, st_t1, getReg]
  · simp [st_end, getReg, setWidth_ze, t1, t2]
  · simp [st_end, getReg, setWidth_ze]
  · simp [st_end, getReg, setWidth_ze]
  · simp [st_end, getReg, setWidth_ze]
  · simp [st_end, getReg, setWidth_ze, t1]
  · simp [st_end, getReg, setWidth_ze]
  · simp [st_end, getReg, setWidth_ze]
  · simp [st_end, getReg, setWidth_ze]

private theorem run_step (prog : List A64.Ins) (n pc : Nat) (st : A64.State) (ins : A64.Ins)
    (hget : prog[pc]? = some ins) :
    A64.run prog (n + 1) pc st =
      match A64.step pc st ins with
      | .cont pc' st' => A64.run prog n pc' st'
      | .done st' => .ok st'
      | .trap err st' => .error (err, st') := by
  change (match prog[pc]? with
    | none => Except.error (OS4.Err.fuel, st)
    | some ins => match A64.step pc st ins with
      | .cont pc' st' => A64.run prog n pc' st'
      | .done st' => Except.ok st'
      | .trap err st' => Except.error (err, st')) = _
  rw [hget]

private theorem feedforward_pair (pc n : Nat) (st : A64.State) (off : Int)
    (rA rB : A64.Reg) (stAddr : Cell) (vA vB : BitVec 32)
    (h0 : AsmPrims.w_sha256block[pc]? = some (.ldp 12 13 1 off))
    (h1 : AsmPrims.w_sha256block[pc + 1]? = some (.add32 12 12 rA))
    (h2 : AsmPrims.w_sha256block[pc + 2]? = some (.add32 13 13 rB))
    (h3 : AsmPrims.w_sha256block[pc + 3]? = some (.stp 12 13 1 off))
    (hrA_ne : rA ≠ 31 ∧ rA ≠ 12 ∧ rA ≠ 13)
    (hrB_ne : rB ≠ 31 ∧ rB ≠ 12 ∧ rB ≠ 13)
    (hx1 : st.regs 1 = stAddr)
    (hrA : (st.regs rA).setWidth 32 = vA)
    (hrB : (st.regs rB).setWidth 32 = vB) :
    let a0 := stAddr + BitVec.ofInt 64 off
    let a1 := a0 + 8#64
    let w0 := (rd st.mem a0 8).setWidth 32 + vA
    let w1 := (rd st.mem a1 8).setWidth 32 + vB
    A64.run AsmPrims.w_sha256block (n + 4) pc st =
      A64.run AsmPrims.w_sha256block n (pc + 4)
        { regs := fun r => if r = 13 then ze w1 else if r = 12 then ze w0 else st.regs r
          mem := wr (wr st.mem a0 8 (ze w0)) a1 8 (ze w1)
          flags := st.flags } := by
  intro a0 a1 w0 w1
  rw [run_step _ (n + 3) pc st _ h0]
  simp only [A64.step, getReg, setReg, hx1, show (1 : A64.Reg) ≠ 31 by decide, ite_false]
  rw [run_step _ (n + 2) (pc + 1) _ _ h1]
  simp only [A64.step, getReg, setReg, hrA_ne.1, hrA_ne.2.1, hrA_ne.2.2, hrA,
    show (12 : A64.Reg) ≠ 31 by decide, show (12 : A64.Reg) ≠ 13 by decide, ite_true, ite_false]
  rw [run_step _ (n + 1) (pc + 2) _ _ h2]
  simp only [A64.step, getReg, setReg, hrB_ne.1, hrB_ne.2.1, hrB_ne.2.2, hrB,
    show (13 : A64.Reg) ≠ 31 by decide, show (13 : A64.Reg) ≠ 12 by decide, ite_true, ite_false]
  rw [run_step _ n (pc + 3) _ _ h3]
  simp only [A64.step, getReg, setReg, hx1,
    show (1 : A64.Reg) ≠ 31 by decide, show (1 : A64.Reg) ≠ 12 by decide, show (1 : A64.Reg) ≠ 13 by decide,
    show (12 : A64.Reg) ≠ 31 by decide, show (13 : A64.Reg) ≠ 31 by decide,
    show (12 : A64.Reg) ≠ 13 by decide, show (13 : A64.Reg) ≠ 12 by decide, ite_true, ite_false]
  have hpc4 : pc + 1 + 1 + 1 + 1 = pc + 4 := by omega
  rw [hpc4]
  congr 1
  simp only [a0, a1, w0, w1, ze, hrA_ne.2.1, hrA_ne.2.2, hrB_ne.2.1, hrB_ne.2.2, hrA, hrB, ite_false]
  congr 1
  · funext r
    by_cases h13 : r = 13 <;> by_cases h12 : r = 12 <;> simp [h13, h12]

/-- **Feed-forward addition & exit (PC 73..89 of `AsmPrims.w_sha256block`):**
adds the 8 final working variables `(a..h)` in `w4..w11` to `state[0..7]` mod `2^32`
and returns `.ok` via `.next`! -/
theorem sha256block_feedforward (stAddr : Cell)
    (a b c d ev f g h : BitVec 32) (st : A64.State)
    (hx1 : getReg st 1 = stAddr)
    (h4 : (getReg st 4).setWidth 32 = a) (h5 : (getReg st 5).setWidth 32 = b)
    (h6 : (getReg st 6).setWidth 32 = c) (h7 : (getReg st 7).setWidth 32 = d)
    (h8 : (getReg st 8).setWidth 32 = ev) (h9 : (getReg st 9).setWidth 32 = f)
    (h10 : (getReg st 10).setWidth 32 = g) (h11 : (getReg st 11).setWidth 32 = h)
    (hdisj : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      8#64 ≤ (stAddr + BitVec.ofNat 64 (j * 8)) - (stAddr + BitVec.ofNat 64 (i * 8)) ∧
      8#64 ≤ (stAddr + BitVec.ofNat 64 (i * 8)) - (stAddr + BitVec.ofNat 64 (j * 8))) :
    ∃ st', A64.run AsmPrims.w_sha256block 17 73 st = .ok st' ∧
      getReg st' 20 = getReg st 20 ∧
      getReg st' 21 = getReg st 21 ∧
      getReg st' 22 = getReg st 22 ∧
      getReg st' 23 = getReg st 23 ∧
      rd st'.mem (stAddr + 0#64) 8  = ze ((rd st.mem (stAddr + 0#64) 8).setWidth 32 + a) ∧
      rd st'.mem (stAddr + 8#64) 8  = ze ((rd st.mem (stAddr + 8#64) 8).setWidth 32 + b) ∧
      rd st'.mem (stAddr + 16#64) 8 = ze ((rd st.mem (stAddr + 16#64) 8).setWidth 32 + c) ∧
      rd st'.mem (stAddr + 24#64) 8 = ze ((rd st.mem (stAddr + 24#64) 8).setWidth 32 + d) ∧
      rd st'.mem (stAddr + 32#64) 8 = ze ((rd st.mem (stAddr + 32#64) 8).setWidth 32 + ev) ∧
      rd st'.mem (stAddr + 40#64) 8 = ze ((rd st.mem (stAddr + 40#64) 8).setWidth 32 + f) ∧
      rd st'.mem (stAddr + 48#64) 8 = ze ((rd st.mem (stAddr + 48#64) 8).setWidth 32 + g) ∧
      rd st'.mem (stAddr + 56#64) 8 = ze ((rd st.mem (stAddr + 56#64) 8).setWidth 32 + h) := by
  have h16_8 : stAddr + 16#64 + 8#64 = stAddr + 24#64 := by bv_omega
  have h32_8 : stAddr + 32#64 + 8#64 = stAddr + 40#64 := by bv_omega
  have h48_8 : stAddr + 48#64 + 8#64 = stAddr + 56#64 := by bv_omega
  have h0_8  : stAddr + 0#64 + 8#64 = stAddr + 8#64 := by bv_omega
  have hrdo : ∀ (i j : Nat) (hi : i < 8) (hj : j < 8) (hne : i ≠ j) (m0 : Mem) (v : Cell),
      rd (wr m0 (stAddr + BitVec.ofNat 64 (i * 8)) 8 v) (stAddr + BitVec.ofNat 64 (j * 8)) 8 =
        rd m0 (stAddr + BitVec.ofNat 64 (j * 8)) 8 := by
    intro i j hi hj hne m0 v
    have hd := hdisj i j hi hj hne
    exact rd_wr_other m0 _ _ v hd.1 hd.2
  let h0 := (rd st.mem (stAddr + 0#64) 8).setWidth 32
  let h1 := (rd st.mem (stAddr + 8#64) 8).setWidth 32
  let h2 := (rd st.mem (stAddr + 16#64) 8).setWidth 32
  let h3 := (rd st.mem (stAddr + 24#64) 8).setWidth 32
  let h4v := (rd st.mem (stAddr + 32#64) 8).setWidth 32
  let h5v := (rd st.mem (stAddr + 40#64) 8).setWidth 32
  let h6v := (rd st.mem (stAddr + 48#64) 8).setWidth 32
  let h7v := (rd st.mem (stAddr + 56#64) 8).setWidth 32
  let m1 := wr (wr st.mem (stAddr + 0#64) 8 (ze (h0 + a))) (stAddr + 8#64) 8 (ze (h1 + b))
  let m2 := wr (wr m1 (stAddr + 16#64) 8 (ze (h2 + c))) (stAddr + 24#64) 8 (ze (h3 + d))
  let m3 := wr (wr m2 (stAddr + 32#64) 8 (ze (h4v + ev))) (stAddr + 40#64) 8 (ze (h5v + f))
  let m4 := wr (wr m3 (stAddr + 48#64) 8 (ze (h6v + g))) (stAddr + 56#64) 8 (ze (h7v + h))
  let st1 : A64.State := { regs := fun r => if r = 13 then ze (h1 + b) else if r = 12 then ze (h0 + a) else st.regs r, mem := m1, flags := st.flags }
  let st2 : A64.State := { regs := fun r => if r = 13 then ze (h3 + d) else if r = 12 then ze (h2 + c) else st1.regs r, mem := m2, flags := st.flags }
  let st3 : A64.State := { regs := fun r => if r = 13 then ze (h5v + f) else if r = 12 then ze (h4v + ev) else st2.regs r, mem := m3, flags := st.flags }
  let st4 : A64.State := { regs := fun r => if r = 13 then ze (h7v + h) else if r = 12 then ze (h6v + g) else st3.regs r, mem := m4, flags := st.flags }
  have hx1' : st.regs 1 = stAddr := by simpa [getReg] using hx1
  have h4' : (st.regs 4).setWidth 32 = a := by simpa [getReg] using h4
  have h5' : (st.regs 5).setWidth 32 = b := by simpa [getReg] using h5
  have h6' : (st.regs 6).setWidth 32 = c := by simpa [getReg] using h6
  have h7' : (st.regs 7).setWidth 32 = d := by simpa [getReg] using h7
  have h8' : (st.regs 8).setWidth 32 = ev := by simpa [getReg] using h8
  have h9' : (st.regs 9).setWidth 32 = f := by simpa [getReg] using h9
  have h10' : (st.regs 10).setWidth 32 = g := by simpa [getReg] using h10
  have h11' : (st.regs 11).setWidth 32 = h := by simpa [getReg] using h11
  have hp0 : A64.run AsmPrims.w_sha256block 17 73 st = A64.run AsmPrims.w_sha256block 13 77 st1 := by
    simpa only [show BitVec.ofInt 64 0 = 0#64 from rfl, h0_8, st1, m1, h0, h1] using
      feedforward_pair 73 13 st 0 4 5 stAddr a b rfl rfl rfl rfl (by decide) (by decide) hx1' h4' h5'
  have hp1 : A64.run AsmPrims.w_sha256block 13 77 st1 = A64.run AsmPrims.w_sha256block 9 81 st2 := by
    have hm1_2 : rd m1 (stAddr + 16#64) 8 = rd st.mem (stAddr + 16#64) 8 := by
      simp only [m1]; rw [hrdo 1 2 (by omega) (by omega) (by omega), hrdo 0 2 (by omega) (by omega) (by omega)]
    have hm1_3 : rd m1 (stAddr + 24#64) 8 = rd st.mem (stAddr + 24#64) 8 := by
      simp only [m1]; rw [hrdo 1 3 (by omega) (by omega) (by omega), hrdo 0 3 (by omega) (by omega) (by omega)]
    have hx1_1 : st1.regs 1 = stAddr := by simp [st1]; exact hx1'
    have h6_1 : (st1.regs 6).setWidth 32 = c := by simp [st1]; exact h6'
    have h7_1 : (st1.regs 7).setWidth 32 = d := by simp [st1]; exact h7'
    simpa only [show BitVec.ofInt 64 16 = 16#64 from rfl, h16_8, show st1.mem = m1 from rfl, hm1_2, hm1_3, st2, m2, h2, h3] using
      feedforward_pair 77 9 st1 16 6 7 stAddr c d rfl rfl rfl rfl (by decide) (by decide) hx1_1 h6_1 h7_1
  have hp2 : A64.run AsmPrims.w_sha256block 9 81 st2 = A64.run AsmPrims.w_sha256block 5 85 st3 := by
    have hm2_4 : rd m2 (stAddr + 32#64) 8 = rd st.mem (stAddr + 32#64) 8 := by
      simp only [m2, m1]
      rw [hrdo 3 4 (by omega) (by omega) (by omega), hrdo 2 4 (by omega) (by omega) (by omega),
          hrdo 1 4 (by omega) (by omega) (by omega), hrdo 0 4 (by omega) (by omega) (by omega)]
    have hm2_5 : rd m2 (stAddr + 40#64) 8 = rd st.mem (stAddr + 40#64) 8 := by
      simp only [m2, m1]
      rw [hrdo 3 5 (by omega) (by omega) (by omega), hrdo 2 5 (by omega) (by omega) (by omega),
          hrdo 1 5 (by omega) (by omega) (by omega), hrdo 0 5 (by omega) (by omega) (by omega)]
    have hx1_2 : st2.regs 1 = stAddr := by simp [st2, st1]; exact hx1'
    have h8_2 : (st2.regs 8).setWidth 32 = ev := by simp [st2, st1]; exact h8'
    have h9_2 : (st2.regs 9).setWidth 32 = f := by simp [st2, st1]; exact h9'
    simpa only [show BitVec.ofInt 64 32 = 32#64 from rfl, h32_8, show st2.mem = m2 from rfl, hm2_4, hm2_5, st3, m3, h4v, h5v] using
      feedforward_pair 81 5 st2 32 8 9 stAddr ev f rfl rfl rfl rfl (by decide) (by decide) hx1_2 h8_2 h9_2
  have hp3 : A64.run AsmPrims.w_sha256block 5 85 st3 = .ok st4 := by
    have hm3_6 : rd m3 (stAddr + 48#64) 8 = rd st.mem (stAddr + 48#64) 8 := by
      simp only [m3, m2, m1]
      rw [hrdo 5 6 (by omega) (by omega) (by omega), hrdo 4 6 (by omega) (by omega) (by omega),
          hrdo 3 6 (by omega) (by omega) (by omega), hrdo 2 6 (by omega) (by omega) (by omega),
          hrdo 1 6 (by omega) (by omega) (by omega), hrdo 0 6 (by omega) (by omega) (by omega)]
    have hm3_7 : rd m3 (stAddr + 56#64) 8 = rd st.mem (stAddr + 56#64) 8 := by
      simp only [m3, m2, m1]
      rw [hrdo 5 7 (by omega) (by omega) (by omega), hrdo 4 7 (by omega) (by omega) (by omega),
          hrdo 3 7 (by omega) (by omega) (by omega), hrdo 2 7 (by omega) (by omega) (by omega),
          hrdo 1 7 (by omega) (by omega) (by omega), hrdo 0 7 (by omega) (by omega) (by omega)]
    have hx1_3 : st3.regs 1 = stAddr := by simp [st3, st2, st1]; exact hx1'
    have h10_3 : (st3.regs 10).setWidth 32 = g := by simp [st3, st2, st1]; exact h10'
    have h11_3 : (st3.regs 11).setWidth 32 = h := by simp [st3, st2, st1]; exact h11'
    have hstep := feedforward_pair 85 1 st3 48 10 11 stAddr g h rfl rfl rfl rfl (by decide) (by decide) hx1_3 h10_3 h11_3
    simp only [show BitVec.ofInt 64 48 = 48#64 from rfl, h48_8, show st3.mem = m3 from rfl, hm3_6, hm3_7] at hstep
    rw [hstep]
    rw [run_step _ 0 89 _ .next rfl]
    rfl
  refine ⟨st4, by rw [hp0, hp1, hp2, hp3], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [st4, st3, st2, st1, getReg]
  · simp [st4, st3, st2, st1, getReg]
  · simp [st4, st3, st2, st1, getReg]
  · simp [st4, st3, st2, st1, getReg]
  · simp only [st4, m4, m3, m2, m1]
    rw [hrdo 7 0 (by omega) (by omega) (by omega), hrdo 6 0 (by omega) (by omega) (by omega),
        hrdo 5 0 (by omega) (by omega) (by omega), hrdo 4 0 (by omega) (by omega) (by omega),
        hrdo 3 0 (by omega) (by omega) (by omega), hrdo 2 0 (by omega) (by omega) (by omega),
        hrdo 1 0 (by omega) (by omega) (by omega), rd_wr_same]
  · simp only [st4, m4, m3, m2, m1]
    rw [hrdo 7 1 (by omega) (by omega) (by omega), hrdo 6 1 (by omega) (by omega) (by omega),
        hrdo 5 1 (by omega) (by omega) (by omega), hrdo 4 1 (by omega) (by omega) (by omega),
        hrdo 3 1 (by omega) (by omega) (by omega), hrdo 2 1 (by omega) (by omega) (by omega), rd_wr_same]
  · simp only [st4, m4, m3, m2]
    rw [hrdo 7 2 (by omega) (by omega) (by omega), hrdo 6 2 (by omega) (by omega) (by omega),
        hrdo 5 2 (by omega) (by omega) (by omega), hrdo 4 2 (by omega) (by omega) (by omega),
        hrdo 3 2 (by omega) (by omega) (by omega), rd_wr_same]
  · simp only [st4, m4, m3, m2]
    rw [hrdo 7 3 (by omega) (by omega) (by omega), hrdo 6 3 (by omega) (by omega) (by omega),
        hrdo 5 3 (by omega) (by omega) (by omega), hrdo 4 3 (by omega) (by omega) (by omega), rd_wr_same]
  · simp only [st4, m4, m3]
    rw [hrdo 7 4 (by omega) (by omega) (by omega), hrdo 6 4 (by omega) (by omega) (by omega),
        hrdo 5 4 (by omega) (by omega) (by omega), rd_wr_same]
  · simp only [st4, m4, m3]
    rw [hrdo 7 5 (by omega) (by omega) (by omega), hrdo 6 5 (by omega) (by omega) (by omega), rd_wr_same]
  · simp only [st4, m4]
    rw [hrdo 7 6 (by omega) (by omega) (by omega), rd_wr_same]
  · simp only [st4, m4, rd_wr_same, h7v]

-- ============================================================================
-- 4. End-to-End `w_sha256block` Refinement (`A64.run` ↔ `Crypto.sha256Compress`)
-- ============================================================================

/-- Memory disjointness between the 4 buffers passed to `w_sha256block`:
`blkAddr` (64 B), `stAddr` (64 B = 8 cells), `wAddr` (256 B = 64 words), `kAddr` (512 B = 64 cells). -/
structure Sha256BlockLayout (blkAddr stAddr wAddr kAddr : Cell) : Prop where
  w_disj : ∀ i j : Nat, i < 64 → j < 64 → i ≠ j →
    4#64 ≤ (wAddr + BitVec.ofNat 64 (j * 4)) - (wAddr + BitVec.ofNat 64 (i * 4)) ∧
    4#64 ≤ (wAddr + BitVec.ofNat 64 (i * 4)) - (wAddr + BitVec.ofNat 64 (j * 4))
  w_blk_disj : ∀ i j : Nat, i < 64 → j < 16 →
    4#64 ≤ (blkAddr + BitVec.ofNat 64 (j * 4)) - (wAddr + BitVec.ofNat 64 (i * 4)) ∧
    4#64 ≤ (wAddr + BitVec.ofNat 64 (i * 4)) - (blkAddr + BitVec.ofNat 64 (j * 4))
  w_st_disj : ∀ i j : Nat, i < 64 → j < 8 →
    4#64 ≤ (stAddr + BitVec.ofNat 64 (j * 8)) - (wAddr + BitVec.ofNat 64 (i * 4)) ∧
    8#64 ≤ (wAddr + BitVec.ofNat 64 (i * 4)) - (stAddr + BitVec.ofNat 64 (j * 8))
  w_k_disj : ∀ i j : Nat, i < 64 → j < 64 →
    4#64 ≤ (kAddr + BitVec.ofNat 64 (j * 8)) - (wAddr + BitVec.ofNat 64 (i * 4)) ∧
    8#64 ≤ (wAddr + BitVec.ofNat 64 (i * 4)) - (kAddr + BitVec.ofNat 64 (j * 8))
  st_disj : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
    8#64 ≤ (stAddr + BitVec.ofNat 64 (j * 8)) - (stAddr + BitVec.ofNat 64 (i * 8)) ∧
    8#64 ≤ (stAddr + BitVec.ofNat 64 (i * 8)) - (stAddr + BitVec.ofNat 64 (j * 8))

private theorem range_map_add_succ (rem k : Nat) :
    (List.range (rem + 1)).map (· + k) = k :: (List.range rem).map (· + (k + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.zero_add]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]
  omega

/-- Phase 1: Prologue (PC 0..8, 9 instructions) pops `(blk, st, w, k)` into `x0..x3`. -/
private theorem sha256block_prologue (st : A64.State) (blkAddr stAddr wAddr kAddr nextTos : Cell)
    (htos : getReg st 22 = kAddr)
    (h1 : rd st.mem (getReg st 20) 8 = wAddr)
    (h2 : rd st.mem (getReg st 20 + 8#64) 8 = stAddr)
    (h3 : rd st.mem (getReg st 20 + 16#64) 8 = blkAddr)
    (h4 : rd st.mem (getReg st 20 + 24#64) 8 = nextTos) :
    ∀ d, ∃ st0,
      A64.run AsmPrims.w_sha256block (d + 9) 0 st = A64.run AsmPrims.w_sha256block d 9 st0 ∧
      st0.mem = st.mem ∧
      getReg st0 0 = blkAddr ∧ getReg st0 1 = stAddr ∧
      getReg st0 2 = wAddr ∧ getReg st0 3 = kAddr ∧
      getReg st0 12 = 0#64 ∧
      getReg st0 20 = getReg st 20 + 32#64 ∧
      getReg st0 21 = getReg st 21 ∧
      getReg st0 22 = nextTos ∧
      getReg st0 23 = getReg st 23 := by
  intro d
  have hr22 : st.regs 22 = kAddr := by simpa [getReg] using htos
  have hr20_0 : rd st.mem (st.regs 20) 8 = wAddr := by simpa [getReg] using h1
  have hr20_8 : rd st.mem (st.regs 20 + 8#64) 8 = stAddr := by simpa [getReg] using h2
  have hr20_16 : rd st.mem (st.regs 20 + 16#64) 8 = blkAddr := by simpa [getReg] using h3
  have hr20_24 : rd st.mem (st.regs 20 + 24#64) 8 = nextTos := by simpa [getReg] using h4
  have ha16 : st.regs 20 + 8#64 + 8#64 = st.regs 20 + 16#64 := by bv_omega
  have ha24 : st.regs 20 + 16#64 + 8#64 = st.regs 20 + 24#64 := by bv_omega
  have ha32 : st.regs 20 + 24#64 + 8#64 = st.regs 20 + 32#64 := by bv_omega
  let st0 : A64.State :=
    { regs := fun r =>
        if r = 12 then 0#64
        else if r = 22 then nextTos
        else if r = 20 then st.regs 20 + 32#64
        else if r = 0 then blkAddr
        else if r = 1 then stAddr
        else if r = 2 then wAddr
        else if r = 3 then kAddr
        else st.regs r
      mem := st.mem
      flags := st.flags }
  refine ⟨st0, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [run_step _ (d + 8) 0 st _ rfl]; simp only [A64.step, getReg, setReg, hr22,
      show (22 : A64.Reg) ≠ 31 by decide, show (3 : A64.Reg) ≠ 31 by decide, ite_false]
    rw [run_step _ (d + 7) 1 _ _ rfl]; simp only [A64.step, getReg, setReg, hr20_0, show BitVec.ofInt 64 8 = 8#64 from rfl,
      show (20 : A64.Reg) ≠ 31 by decide, show (22 : A64.Reg) ≠ 31 by decide, show (20 : A64.Reg) ≠ 3 by decide, ite_false]
    rw [run_step _ (d + 6) 2 _ _ rfl]; simp only [A64.step, getReg, setReg,
      show (2 : A64.Reg) ≠ 31 by decide, show (22 : A64.Reg) ≠ 31 by decide, ite_true, ite_false]
    rw [run_step _ (d + 5) 3 _ _ rfl]; simp only [A64.step, getReg, setReg, hr20_8, ha16, show BitVec.ofInt 64 8 = 8#64 from rfl,
      show (20 : A64.Reg) ≠ 31 by decide, show (22 : A64.Reg) ≠ 31 by decide,
      show (20 : A64.Reg) ≠ 2 by decide, show (20 : A64.Reg) ≠ 22 by decide, ite_true, ite_false]
    rw [run_step _ (d + 4) 4 _ _ rfl]; simp only [A64.step, getReg, setReg,
      show (1 : A64.Reg) ≠ 31 by decide, show (22 : A64.Reg) ≠ 31 by decide, ite_true, ite_false]
    rw [run_step _ (d + 3) 5 _ _ rfl]; simp only [A64.step, getReg, setReg, hr20_16, ha24, show BitVec.ofInt 64 8 = 8#64 from rfl,
      show (20 : A64.Reg) ≠ 31 by decide, show (22 : A64.Reg) ≠ 31 by decide,
      show (20 : A64.Reg) ≠ 1 by decide, show (20 : A64.Reg) ≠ 22 by decide, ite_true, ite_false]
    rw [run_step _ (d + 2) 6 _ _ rfl]; simp only [A64.step, getReg, setReg,
      show (0 : A64.Reg) ≠ 31 by decide, show (22 : A64.Reg) ≠ 31 by decide, ite_true, ite_false]
    rw [run_step _ (d + 1) 7 _ _ rfl]; simp only [A64.step, getReg, setReg, hr20_24, ha32, show BitVec.ofInt 64 8 = 8#64 from rfl,
      show (20 : A64.Reg) ≠ 31 by decide, show (22 : A64.Reg) ≠ 31 by decide,
      show (20 : A64.Reg) ≠ 0 by decide, show (20 : A64.Reg) ≠ 22 by decide, ite_true, ite_false]
    rw [run_step _ d 8 _ _ rfl]; simp only [A64.step, getReg, setReg,
      show (12 : A64.Reg) ≠ 31 by decide, show (8 + 1 : Nat) = 9 from rfl, ite_false]
    congr 1
    simp only [st0]
    congr 1
    funext r
    by_cases h12 : r = 12 <;> by_cases h22 : r = 22 <;> by_cases h20 : r = 20 <;>
      by_cases h0 : r = 0 <;> by_cases h1 : r = 1 <;> by_cases h2 : r = 2 <;>
      by_cases h3 : r = 3 <;> simp [h12, h22, h20, h0, h1, h2, h3]
  · simp [st0, getReg]
  · simp [st0, getReg]
  · simp [st0, getReg]
  · simp [st0, getReg]
  · simp [st0, getReg]
  · simp [st0, getReg]
  · simp [st0, getReg]
  · simp [st0, getReg]
  · simp [st0, getReg]

/-- Phase 2: Loop 1 (PC 9..14, `6 * 16 = 96` instructions) loads 16 big-endian words into `wAddr[0..15]`. -/
private theorem sha256block_load_loop (blkAddr stAddr wAddr kAddr : Cell)
    (lay : Sha256BlockLayout blkAddr stAddr wAddr kAddr)
    (blkWords : Nat → BitVec 32) :
    ∀ (rem i : Nat) (st : A64.State) (d : Nat),
      i + rem = 16 → rem > 0 →
      getReg st 0 = blkAddr → getReg st 1 = stAddr →
      getReg st 2 = wAddr → getReg st 3 = kAddr →
      getReg st 12 = BitVec.ofNat 64 i →
      (∀ j < 16, rev32Val ((rd st.mem (blkAddr + BitVec.ofNat 64 (j * 4)) 4).setWidth 32) = blkWords j) →
      (∀ j < i, (rd st.mem (wAddr + BitVec.ofNat 64 (j * 4)) 4).setWidth 32 = blkWords j) →
      ∃ st', A64.run AsmPrims.w_sha256block (d + 6 * rem) 9 st = A64.run AsmPrims.w_sha256block d 15 st' ∧
        getReg st' 0 = blkAddr ∧ getReg st' 1 = stAddr ∧
        getReg st' 2 = wAddr ∧ getReg st' 3 = kAddr ∧
        getReg st' 12 = 16#64 ∧
        getReg st' 20 = getReg st 20 ∧ getReg st' 21 = getReg st 21 ∧
        getReg st' 22 = getReg st 22 ∧ getReg st' 23 = getReg st 23 ∧
        (∀ j < 16, (rd st'.mem (wAddr + BitVec.ofNat 64 (j * 4)) 4).setWidth 32 = blkWords j) ∧
        (∀ j < 8, rd st'.mem (stAddr + BitVec.ofNat 64 (j * 8)) 8 = rd st.mem (stAddr + BitVec.ofNat 64 (j * 8)) 8) ∧
        (∀ j < 64, rd st'.mem (kAddr + BitVec.ofNat 64 (j * 8)) 8 = rd st.mem (kAddr + BitVec.ofNat 64 (j * 8)) 8) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h; omega
  | succ rem ih =>
    intro i st d hi _ hx0 hx1 hx2 hx3 hx12 hblk hw
    have hi16 : i < 16 := by omega
    have hsh2 : BitVec.ofNat 64 i <<< 2 = BitVec.ofNat 64 (i * 4) := by bv_omega
    have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by bv_omega
    have hwi : rev32Val ((rd st.mem (blkAddr + BitVec.ofNat 64 (i * 4)) 4).setWidth 32) = blkWords i := hblk i hi16
    have hx0' : st.regs 0 = blkAddr := by simpa [getReg] using hx0
    have hx2' : st.regs 2 = wAddr := by simpa [getReg] using hx2
    have hx12' : st.regs 12 = BitVec.ofNat 64 i := by simpa [getReg] using hx12
    let m1 := wr st.mem (wAddr + BitVec.ofNat 64 (i * 4)) 4 (ze (blkWords i))
    let st1 : A64.State :=
      { regs := (setReg (setReg (setReg st 13 (rd st.mem (blkAddr + BitVec.ofNat 64 (i * 4)) 4))
                  13 (ze (blkWords i))) 12 (BitVec.ofNat 64 (i + 1))).regs
        mem := m1
        flags := subFlags (BitVec.ofNat 64 (i + 1)) 16#64 }
    have hstep6 : ∀ f0, A64.run AsmPrims.w_sha256block (f0 + 6) 9 st =
        A64.run AsmPrims.w_sha256block f0 (if (BitVec.ofNat 64 (i + 1)).ult 16#64 then 9 else 15) st1 := by
      intro f0
      rw [run_step _ (f0 + 5) 9 st _ rfl]; simp only [A64.step, getReg, setReg, hx0', hx12', hsh2,
        show (0 : A64.Reg) ≠ 31 by decide, show (12 : A64.Reg) ≠ 31 by decide, ite_false]
      rw [run_step _ (f0 + 4) 10 _ _ rfl]; simp only [A64.step, getReg, setReg, hwi,
        show (13 : A64.Reg) ≠ 31 by decide, ite_true, ite_false]
      rw [run_step _ (f0 + 3) 11 _ _ rfl]; simp only [A64.step, getReg, setReg, hx2', hx12', hsh2,
        show (2 : A64.Reg) ≠ 31 by decide, show (12 : A64.Reg) ≠ 31 by decide, show (13 : A64.Reg) ≠ 31 by decide,
        show (2 : A64.Reg) ≠ 13 by decide, show (12 : A64.Reg) ≠ 13 by decide, ite_true, ite_false]
      rw [run_step _ (f0 + 2) 12 _ _ rfl]; simp only [A64.step, getReg, setReg, hx12', hi1,
        show (12 : A64.Reg) ≠ 31 by decide, show (12 : A64.Reg) ≠ 13 by decide, ite_false]
      rw [run_step _ (f0 + 1) 13 _ _ rfl]; simp only [A64.step, getReg, setReg,
        show (12 : A64.Reg) ≠ 31 by decide, ite_true, ite_false]
      rw [run_step _ f0 14 _ _ rfl]; simp only [A64.step, condHolds_subFlags_lo,
        show (14 + 1 : Nat) = 15 from rfl]
      rfl
    have hst1_st : ∀ j < 8, rd m1 (stAddr + BitVec.ofNat 64 (j * 8)) 8 = rd st.mem (stAddr + BitVec.ofNat 64 (j * 8)) 8 := by
      intro j hj; have hd := lay.w_st_disj i j (by omega) hj; exact rd8_wr4_other _ _ _ _ hd.1 hd.2
    have hst1_k : ∀ j < 64, rd m1 (kAddr + BitVec.ofNat 64 (j * 8)) 8 = rd st.mem (kAddr + BitVec.ofNat 64 (j * 8)) 8 := by
      intro j hj; have hd := lay.w_k_disj i j (by omega) hj; exact rd8_wr4_other _ _ _ _ hd.1 hd.2
    have hst1_w : ∀ j < i + 1, (rd m1 (wAddr + BitVec.ofNat 64 (j * 4)) 4).setWidth 32 = blkWords j := by
      intro j hj
      by_cases hji : j = i
      · subst hji; simp only [m1, rd4_wr4_same, setWidth_ze]
      · have hd := lay.w_disj i j (by omega) (by omega) (by omega)
        simp only [m1, rd4_wr4_other _ _ _ _ hd.1 hd.2]
        exact hw j (by omega)
    by_cases hlast : rem = 0
    · subst hlast
      have hi15 : i = 15 := by omega
      subst hi15
      have hult : (BitVec.ofNat 64 (15 + 1)).ult 16#64 = false := by decide
      refine ⟨st1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hst1_w, hst1_st, hst1_k⟩
      · simpa [hult] using hstep6 d
      · simp [st1, getReg, setReg]; exact hx0
      · simp [st1, getReg, setReg]; exact hx1
      · simp [st1, getReg, setReg]; exact hx2
      · simp [st1, getReg, setReg]; exact hx3
      · simp [st1, getReg, setReg]
      · simp [st1, getReg, setReg]
      · simp [st1, getReg, setReg]
      · simp [st1, getReg, setReg]
      · simp [st1, getReg, setReg]
    · have hult : (BitVec.ofNat 64 (i + 1)).ult 16#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hblk1 : ∀ j < 16, rev32Val ((rd st1.mem (blkAddr + BitVec.ofNat 64 (j * 4)) 4).setWidth 32) = blkWords j := by
        intro j hj; have hd := lay.w_blk_disj i j (by omega) hj
        simp only [st1, m1, rd4_wr4_other _ _ _ _ hd.1 hd.2]; exact hblk j hj
      obtain ⟨st', hrun', hr0, hr1, hr2, hr3, hr12, hr20, hr21, hr22, hr23, hw', hst', hk'⟩ :=
        ih (i + 1) st1 d (by omega) (by omega)
          (by simp [st1, getReg, setReg]; exact hx0)
          (by simp [st1, getReg, setReg]; exact hx1)
          (by simp [st1, getReg, setReg]; exact hx2)
          (by simp [st1, getReg, setReg]; exact hx3)
          (by simp [st1, getReg, setReg])
          hblk1 hst1_w
      refine ⟨st', ?_, hr0, hr1, hr2, hr3, hr12, ?_, ?_, ?_, ?_, hw', ?_, ?_⟩
      · rw [show d + 6 * (rem + 1) = (d + 6 * rem) + 6 by omega, hstep6 (d + 6 * rem), hult]
        simp only [ite_true]; exact hrun'
      · rw [hr20]; simp [st1, getReg, setReg]
      · rw [hr21]; simp [st1, getReg, setReg]
      · rw [hr22]; simp [st1, getReg, setReg]
      · rw [hr23]; simp [st1, getReg, setReg]
      · intro j hj; rw [hst' j hj]; exact hst1_st j hj
      · intro j hj; rw [hk' j hj]; exact hst1_k j hj

private theorem array_getD_push_eq (a : Array (BitVec 32)) (x d : BitVec 32) (i : Nat) (hi : i = a.size) :
    (a.push x).getD i d = x := by
  subst hi; simp [Array.getD, Array.getElem_push_eq]

private theorem array_getD_push_lt (a : Array (BitVec 32)) (x d : BitVec 32) (i : Nat) (hi : i < a.size) :
    (a.push x).getD i d = a.getD i d := by
  simp [Array.getD, hi, Nat.lt_succ_of_lt hi, Array.getElem_push_lt]

private def schedStepFn (w : Array (BitVec 32)) (k : Nat) : Array (BitVec 32) :=
  let i := k + 16
  let wi := smallSigma1Spec (w.getD (i - 2) 0#32) + w.getD (i - 7) 0#32 +
            smallSigma0Spec (w.getD (i - 15) 0#32) + w.getD (i - 16) 0#32
  w.push wi

/-- Phase 3: Loop 2 (PC 15..35, `21 * 48 = 1008` instructions) expands `W[16..63]` to `Crypto.scheduleSpec`. -/
private theorem sha256block_sched_loop (blkAddr stAddr wAddr kAddr : Cell)
    (lay : Sha256BlockLayout blkAddr stAddr wAddr kAddr) :
    ∀ (rem k : Nat) (w : Array (BitVec 32)) (st : A64.State) (d : Nat),
      k + rem = 48 → rem > 0 → w.size = k + 16 →
      getReg st 1 = stAddr → getReg st 2 = wAddr → getReg st 3 = kAddr →
      getReg st 12 = BitVec.ofNat 64 (k + 16) →
      (∀ j < k + 16, (rd st.mem (wAddr + BitVec.ofNat 64 (j * 4)) 4).setWidth 32 = w.getD j 0#32) →
      let wFinal := ((List.range rem).map (· + k)).foldl schedStepFn w
      ∃ st', A64.run AsmPrims.w_sha256block (d + 21 * rem) 15 st = A64.run AsmPrims.w_sha256block d 36 st' ∧
        getReg st' 1 = stAddr ∧ getReg st' 2 = wAddr ∧ getReg st' 3 = kAddr ∧
        getReg st' 20 = getReg st 20 ∧ getReg st' 21 = getReg st 21 ∧
        getReg st' 22 = getReg st 22 ∧ getReg st' 23 = getReg st 23 ∧
        (∀ j < 64, (rd st'.mem (wAddr + BitVec.ofNat 64 (j * 4)) 4).setWidth 32 = wFinal.getD j 0#32) ∧
        (∀ j < 8, rd st'.mem (stAddr + BitVec.ofNat 64 (j * 8)) 8 = rd st.mem (stAddr + BitVec.ofNat 64 (j * 8)) 8) ∧
        (∀ j < 64, rd st'.mem (kAddr + BitVec.ofNat 64 (j * 8)) 8 = rd st.mem (kAddr + BitVec.ofNat 64 (j * 8)) 8) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h; omega
  | succ rem ih =>
    intro k w st d hk _ hsz hx1 hx2 hx3 hx12 hw
    let i := k + 16
    obtain ⟨st1, hrun1, hmem1, _, hr1_1, hr2_1, hr3_1, hr12_1, hr20_1, hr21_1, hr22_1, hr23_1⟩ :=
      sha256block_sched_step wAddr i (by omega) (by omega) st hx2 hx12 (d + 21 * rem)
    have hw2  : (rd st.mem (wAddr + BitVec.ofNat 64 ((i - 2) * 4)) 4).setWidth 32 = w.getD (i - 2) 0#32 := hw (i - 2) (by omega)
    have hw7  : (rd st.mem (wAddr + BitVec.ofNat 64 ((i - 7) * 4)) 4).setWidth 32 = w.getD (i - 7) 0#32 := hw (i - 7) (by omega)
    have hw15 : (rd st.mem (wAddr + BitVec.ofNat 64 ((i - 15) * 4)) 4).setWidth 32 = w.getD (i - 15) 0#32 := hw (i - 15) (by omega)
    have hw16 : (rd st.mem (wAddr + BitVec.ofNat 64 ((i - 16) * 4)) 4).setWidth 32 = w.getD (i - 16) 0#32 := hw (i - 16) (by omega)
    let w1 := schedStepFn w k
    have hmem1' : st1.mem = wr st.mem (wAddr + BitVec.ofNat 64 (i * 4)) 4 (ze (w1.getD i 0#32)) := by
      have hget : w1.getD i 0#32 =
          smallSigma1Spec (w.getD (i - 2) 0#32) + w.getD (i - 7) 0#32 +
          smallSigma0Spec (w.getD (i - 15) 0#32) + w.getD (i - 16) 0#32 :=
        array_getD_push_eq w _ 0#32 i hsz.symm
      rw [hmem1, hget, hw2, hw7, hw15, hw16]
    have hw1_agree : ∀ j < (k + 1) + 16,
        (rd st1.mem (wAddr + BitVec.ofNat 64 (j * 4)) 4).setWidth 32 = w1.getD j 0#32 := by
      intro j hj
      by_cases hji : j = i
      · subst hji; rw [hmem1', rd4_wr4_same, setWidth_ze]
      · have hd := lay.w_disj i j (by omega) (by omega) (by omega)
        rw [hmem1', rd4_wr4_other _ _ _ _ hd.1 hd.2, hw j (by omega)]
        exact (array_getD_push_lt w _ 0#32 j (by omega)).symm
    have hst1_st : ∀ j < 8, rd st1.mem (stAddr + BitVec.ofNat 64 (j * 8)) 8 = rd st.mem (stAddr + BitVec.ofNat 64 (j * 8)) 8 := by
      intro j hj; have hd := lay.w_st_disj i j (by omega) hj; rw [hmem1', rd8_wr4_other _ _ _ _ hd.1 hd.2]
    have hst1_k : ∀ j < 64, rd st1.mem (kAddr + BitVec.ofNat 64 (j * 8)) 8 = rd st.mem (kAddr + BitVec.ofNat 64 (j * 8)) 8 := by
      intro j hj; have hd := lay.w_k_disj i j (by omega) hj; rw [hmem1', rd8_wr4_other _ _ _ _ hd.1 hd.2]
    have hfold : ((List.range (rem + 1)).map (· + k)).foldl schedStepFn w =
        ((List.range rem).map (· + (k + 1))).foldl schedStepFn w1 := by
      rw [range_map_add_succ, List.foldl_cons]
    by_cases hlast : rem = 0
    · subst hlast
      have hi63 : i = 63 := by omega
      have hnotlt : ¬ (i + 1 < 64) := by omega
      rw [hfold]
      simp only [List.range_zero, List.map_nil, List.foldl_nil]
      refine ⟨st1, ?_, hr1_1.trans hx1, hr2_1, hr3_1.trans hx3, hr20_1, hr21_1, hr22_1, hr23_1, ?_, hst1_st, hst1_k⟩
      · simpa [hnotlt] using hrun1
      · intro j hj; exact hw1_agree j (by omega)
    · have hlt : i + 1 < 64 := by omega
      have hsz1 : w1.size = (k + 1) + 16 := by simp [w1, schedStepFn, hsz]
      obtain ⟨st', hrun', hr1', hr2', hr3', hr20', hr21', hr22', hr23', hw', hst', hk'⟩ :=
        ih (k + 1) w1 st1 d (by omega) (by omega) hsz1
          (hr1_1.trans hx1) hr2_1 (hr3_1.trans hx3)
          (by rw [hr12_1])
          hw1_agree
      rw [hfold]
      refine ⟨st', ?_, hr1', hr2', hr3', hr20'.trans hr20_1, hr21'.trans hr21_1, hr22'.trans hr22_1, hr23'.trans hr23_1, hw', ?_, ?_⟩
      · rw [show d + 21 * (rem + 1) = (d + 21 * rem) + 21 by omega, hrun1]
        simp only [hlt, ite_true]; exact hrun'
      · intro j hj; rw [hst' j hj]; exact hst1_st j hj
      · intro j hj; rw [hk' j hj]; exact hst1_k j hj

/-- Phase 4: Load working variables `w4..w11` from `stAddr[0..7]` and set `x12 = 0` (PC 36..40, 5 instructions). -/
private theorem sha256block_load_vars (st : A64.State) (stAddr : Cell) (hx1 : getReg st 1 = stAddr) :
    ∀ d, ∃ st',
      A64.run AsmPrims.w_sha256block (d + 5) 36 st = A64.run AsmPrims.w_sha256block d 41 st' ∧
      st'.mem = st.mem ∧
      getReg st' 1 = stAddr ∧ getReg st' 2 = getReg st 2 ∧ getReg st' 3 = getReg st 3 ∧
      getReg st' 12 = 0#64 ∧
      getReg st' 20 = getReg st 20 ∧ getReg st' 21 = getReg st 21 ∧
      getReg st' 22 = getReg st 22 ∧ getReg st' 23 = getReg st 23 ∧
      (getReg st' 4).setWidth 32  = (rd st.mem (stAddr + 0#64) 8).setWidth 32 ∧
      (getReg st' 5).setWidth 32  = (rd st.mem (stAddr + 8#64) 8).setWidth 32 ∧
      (getReg st' 6).setWidth 32  = (rd st.mem (stAddr + 16#64) 8).setWidth 32 ∧
      (getReg st' 7).setWidth 32  = (rd st.mem (stAddr + 24#64) 8).setWidth 32 ∧
      (getReg st' 8).setWidth 32  = (rd st.mem (stAddr + 32#64) 8).setWidth 32 ∧
      (getReg st' 9).setWidth 32  = (rd st.mem (stAddr + 40#64) 8).setWidth 32 ∧
      (getReg st' 10).setWidth 32 = (rd st.mem (stAddr + 48#64) 8).setWidth 32 ∧
      (getReg st' 11).setWidth 32 = (rd st.mem (stAddr + 56#64) 8).setWidth 32 := by
  intro d
  have hx1' : st.regs 1 = stAddr := by simpa [getReg] using hx1
  have h0_8  : stAddr + 0#64 + 8#64 = stAddr + 8#64 := by bv_omega
  have h16_8 : stAddr + 16#64 + 8#64 = stAddr + 24#64 := by bv_omega
  have h32_8 : stAddr + 32#64 + 8#64 = stAddr + 40#64 := by bv_omega
  have h48_8 : stAddr + 48#64 + 8#64 = stAddr + 56#64 := by bv_omega
  let st' : A64.State :=
    { regs := fun r =>
        if r = 12 then 0#64
        else if r = 11 then rd st.mem (stAddr + 56#64) 8
        else if r = 10 then rd st.mem (stAddr + 48#64) 8
        else if r = 9 then rd st.mem (stAddr + 40#64) 8
        else if r = 8 then rd st.mem (stAddr + 32#64) 8
        else if r = 7 then rd st.mem (stAddr + 24#64) 8
        else if r = 6 then rd st.mem (stAddr + 16#64) 8
        else if r = 5 then rd st.mem (stAddr + 8#64) 8
        else if r = 4 then rd st.mem (stAddr + 0#64) 8
        else st.regs r
      mem := st.mem
      flags := st.flags }
  refine ⟨st', ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [run_step _ (d + 4) 36 st _ rfl]; simp only [A64.step, getReg, setReg, hx1', h0_8,
      show BitVec.ofInt 64 0 = 0#64 from rfl,
      show (1 : A64.Reg) ≠ 31 by decide, show (4 : A64.Reg) ≠ 31 by decide, show (5 : A64.Reg) ≠ 31 by decide, ite_false]
    rw [run_step _ (d + 3) 37 _ _ rfl]; simp only [A64.step, getReg, setReg, hx1', h16_8,
      show BitVec.ofInt 64 16 = 16#64 from rfl,
      show (1 : A64.Reg) ≠ 31 by decide, show (6 : A64.Reg) ≠ 31 by decide, show (7 : A64.Reg) ≠ 31 by decide,
      show (1 : A64.Reg) ≠ 4 by decide, show (1 : A64.Reg) ≠ 5 by decide, ite_false]
    rw [run_step _ (d + 2) 38 _ _ rfl]; simp only [A64.step, getReg, setReg, hx1', h32_8,
      show BitVec.ofInt 64 32 = 32#64 from rfl,
      show (1 : A64.Reg) ≠ 31 by decide, show (8 : A64.Reg) ≠ 31 by decide, show (9 : A64.Reg) ≠ 31 by decide,
      show (1 : A64.Reg) ≠ 4 by decide, show (1 : A64.Reg) ≠ 5 by decide,
      show (1 : A64.Reg) ≠ 6 by decide, show (1 : A64.Reg) ≠ 7 by decide, ite_false]
    rw [run_step _ (d + 1) 39 _ _ rfl]; simp only [A64.step, getReg, setReg, hx1', h48_8,
      show BitVec.ofInt 64 48 = 48#64 from rfl,
      show (1 : A64.Reg) ≠ 31 by decide, show (10 : A64.Reg) ≠ 31 by decide, show (11 : A64.Reg) ≠ 31 by decide,
      show (1 : A64.Reg) ≠ 4 by decide, show (1 : A64.Reg) ≠ 5 by decide,
      show (1 : A64.Reg) ≠ 6 by decide, show (1 : A64.Reg) ≠ 7 by decide,
      show (1 : A64.Reg) ≠ 8 by decide, show (1 : A64.Reg) ≠ 9 by decide, ite_false]
    rw [run_step _ d 40 _ _ rfl]; simp only [A64.step, getReg, setReg,
      show (12 : A64.Reg) ≠ 31 by decide, show (40 + 1 : Nat) = 41 from rfl, ite_false]
    congr 1
  · simp [st', getReg]; exact hx1'
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]
  · simp [st', getReg]

/-- Phase 5: Loop 3 (PC 41..72, `32 * 64 = 2048` instructions) runs all 64 FIPS 180-4 compression rounds. -/
private theorem sha256block_round_loop (wAddr kAddr : Cell) (wArr : Array (BitVec 32)) :
    ∀ (rem i : Nat) (v : ShaVars) (st : A64.State) (d : Nat),
      i + rem = 64 → rem > 0 →
      getReg st 2 = wAddr → getReg st 3 = kAddr →
      getReg st 12 = BitVec.ofNat 64 i →
      (getReg st 4).setWidth 32  = v.1 ∧
      (getReg st 5).setWidth 32  = v.2.1 ∧
      (getReg st 6).setWidth 32  = v.2.2.1 ∧
      (getReg st 7).setWidth 32  = v.2.2.2.1 ∧
      (getReg st 8).setWidth 32  = v.2.2.2.2.1 ∧
      (getReg st 9).setWidth 32  = v.2.2.2.2.2.1 ∧
      (getReg st 10).setWidth 32 = v.2.2.2.2.2.2.1 ∧
      (getReg st 11).setWidth 32 = v.2.2.2.2.2.2.2 →
      (∀ j < 64, (rd st.mem (kAddr + BitVec.ofNat 64 (j * 8)) 8).setWidth 32 = k256Array.getD j 0#32) →
      (∀ j < 64, (rd st.mem (wAddr + BitVec.ofNat 64 (j * 4)) 4).setWidth 32 = wArr.getD j 0#32) →
      let vEnd := ((List.range rem).map (· + i)).foldl (fun acc idx => shaRoundSpec (k256Array.getD idx 0#32) (wArr.getD idx 0#32) acc) v
      ∃ st', A64.run AsmPrims.w_sha256block (d + 32 * rem) 41 st = A64.run AsmPrims.w_sha256block d 73 st' ∧
        st'.mem = st.mem ∧
        getReg st' 1 = getReg st 1 ∧
        getReg st' 20 = getReg st 20 ∧ getReg st' 21 = getReg st 21 ∧
        getReg st' 22 = getReg st 22 ∧ getReg st' 23 = getReg st 23 ∧
        (getReg st' 4).setWidth 32  = vEnd.1 ∧
        (getReg st' 5).setWidth 32  = vEnd.2.1 ∧
        (getReg st' 6).setWidth 32  = vEnd.2.2.1 ∧
        (getReg st' 7).setWidth 32  = vEnd.2.2.2.1 ∧
        (getReg st' 8).setWidth 32  = vEnd.2.2.2.2.1 ∧
        (getReg st' 9).setWidth 32  = vEnd.2.2.2.2.2.1 ∧
        (getReg st' 10).setWidth 32 = vEnd.2.2.2.2.2.2.1 ∧
        (getReg st' 11).setWidth 32 = vEnd.2.2.2.2.2.2.2 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h; omega
  | succ rem ih =>
    rintro i ⟨a, b, c, dv, ev, f, g, h⟩ st d hi _ hx2 hx3 hx12 ⟨h4, h5, h6, h7, h8, h9, h10, h11⟩ hk hw
    have hi64 : i < 64 := by omega
    obtain ⟨st1, hrun1, hmem1, hr1, hr2, hr3, hr12, hr20, hr21, hr22, hr23,
            ha', hb', hc', hd', he', hf', hg', hh'⟩ :=
      sha256block_round_step wAddr kAddr i hi64 a b c dv ev f g h st
        hx2 hx3 hx12 h4 h5 h6 h7 h8 h9 h10 h11 (d + 32 * rem)
    have hki : (rd st.mem (kAddr + BitVec.ofNat 64 (i * 8)) 8).setWidth 32 = k256Array.getD i 0#32 := hk i hi64
    have hwi : (rd st.mem (wAddr + BitVec.ofNat 64 (i * 4)) 4).setWidth 32 = wArr.getD i 0#32 := hw i hi64
    let v1 := shaRoundSpec (k256Array.getD i 0#32) (wArr.getD i 0#32) (a, b, c, dv, ev, f, g, h)
    have hv1 : (getReg st1 4).setWidth 32 = v1.1 ∧ (getReg st1 5).setWidth 32 = v1.2.1 ∧
        (getReg st1 6).setWidth 32 = v1.2.2.1 ∧ (getReg st1 7).setWidth 32 = v1.2.2.2.1 ∧
        (getReg st1 8).setWidth 32 = v1.2.2.2.2.1 ∧ (getReg st1 9).setWidth 32 = v1.2.2.2.2.2.1 ∧
        (getReg st1 10).setWidth 32 = v1.2.2.2.2.2.2.1 ∧ (getReg st1 11).setWidth 32 = v1.2.2.2.2.2.2.2 := by
      simp only [v1, shaRoundSpec, ← hki, ← hwi]
      exact ⟨ha', hb', hc', hd', he', hf', hg', hh'⟩
    have hfold : ((List.range (rem + 1)).map (· + i)).foldl
        (fun acc idx => shaRoundSpec (k256Array.getD idx 0#32) (wArr.getD idx 0#32) acc) (a, b, c, dv, ev, f, g, h) =
        ((List.range rem).map (· + (i + 1))).foldl
        (fun acc idx => shaRoundSpec (k256Array.getD idx 0#32) (wArr.getD idx 0#32) acc) v1 := by
      rw [range_map_add_succ, List.foldl_cons]
    by_cases hlast : rem = 0
    · subst hlast
      have hnotlt : ¬ (i + 1 < 64) := by omega
      rw [hfold]
      simp only [List.range_zero, List.map_nil, List.foldl_nil]
      refine ⟨st1, ?_, hmem1, hr1, hr20, hr21, hr22, hr23, hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
        hv1.2.2.2.2.1, hv1.2.2.2.2.2.1, hv1.2.2.2.2.2.2.1, hv1.2.2.2.2.2.2.2⟩
      simpa [hnotlt] using hrun1
    · have hlt : i + 1 < 64 := by omega
      obtain ⟨st', hrun', hmem', hr1', hr20', hr21', hr22', hr23', hv'⟩ :=
        ih (i + 1) v1 st1 d (by omega) (by omega) hr2 hr3 hr12 hv1
          (by intro j hj; rw [hmem1]; exact hk j hj)
          (by intro j hj; rw [hmem1]; exact hw j hj)
      rw [hfold]
      refine ⟨st', ?_, hmem'.trans hmem1, hr1'.trans hr1, hr20'.trans hr20, hr21'.trans hr21,
        hr22'.trans hr22, hr23'.trans hr23, hv'⟩
      rw [show d + 32 * (rem + 1) = (d + 32 * rem) + 32 by omega, hrun1]
      simp only [hlt, ite_true]; exact hrun'

/-- **V5 ↔ V8 Crowning Theorem (`AsmPrims.w_sha256block` refines `Crypto.sha256Compress`):**
Running the complete 90-instruction disassembled AArch64 `w_sha256block` from `build/virt/kernel.o`
for 3,183 instructions from PC 0 pops `(block, state, wbuf, ktable)` from the Forth data stack,
preserves `x21` (RSP) and `x23` (UP), and updates `state[0..7]` to the **EXACT** FIPS 180-4
compression output `Crypto.sha256Compress h blk`! -/
theorem sha256_block_asm_refines (st : A64.State)
    (blkAddr stAddr wAddr kAddr nextTos : Cell)
    (h : Array (BitVec 32)) (blk : List (BitVec 8))
    (lay : Sha256BlockLayout blkAddr stAddr wAddr kAddr)
    (htos : getReg st 22 = kAddr)
    (h1 : rd st.mem (getReg st 20) 8 = wAddr)
    (h2 : rd st.mem (getReg st 20 + 8#64) 8 = stAddr)
    (h3 : rd st.mem (getReg st 20 + 16#64) 8 = blkAddr)
    (h4 : rd st.mem (getReg st 20 + 24#64) 8 = nextTos)
    (hblkBytes : ∀ i < 64, st.mem (blkAddr + BitVec.ofNat 64 i) = blk.toArray.getD i 0#8)
    (hstate : ∀ j < 8, (rd st.mem (stAddr + BitVec.ofNat 64 (j * 8)) 8).setWidth 32 = h.getD j 0#32)
    (hktab : ∀ j < 64, (rd st.mem (kAddr + BitVec.ofNat 64 (j * 8)) 8).setWidth 32 = k256Array.getD j 0#32) :
    ∃ st', A64.run AsmPrims.w_sha256block 3183 0 st = .ok st' ∧
      getReg st' 20 = getReg st 20 + 32#64 ∧
      getReg st' 21 = getReg st 21 ∧
      getReg st' 22 = nextTos ∧
      getReg st' 23 = getReg st 23 ∧
      ∀ j : Fin 8, (rd st'.mem (stAddr + BitVec.ofNat 64 (j.val * 8)) 8).setWidth 32 =
        (sha256Compress h blk).getD j.val 0#32 := by
  -- Phase 1: Prologue (9 steps: 3183 -> 3174)
  obtain ⟨st0, hrun0, hmem0, hx0_0, hx1_0, hx2_0, hx3_0, hx12_0, hr20_0, hr21_0, hr22_0, hr23_0⟩ :=
    sha256block_prologue st blkAddr stAddr wAddr kAddr nextTos htos h1 h2 h3 h4 3174
  -- Phase 2: 16-word BE load loop (96 steps: 3174 -> 3078)
  let w16 := parseBlock64 blk
  have hblk_words : ∀ j < 16,
      rev32Val ((rd st0.mem (blkAddr + BitVec.ofNat 64 (j * 4)) 4).setWidth 32) = w16.getD j 0#32 := by
    intro j hj
    rw [rev32_rd4_eq_be32, hmem0]
    have ha0 : blkAddr + BitVec.ofNat 64 (j * 4) = blkAddr + BitVec.ofNat 64 (4 * j) := by bv_omega
    have ha1 : blkAddr + BitVec.ofNat 64 (4 * j) + 1#64 = blkAddr + BitVec.ofNat 64 (4 * j + 1) := by bv_omega
    have ha2 : blkAddr + BitVec.ofNat 64 (4 * j) + 2#64 = blkAddr + BitVec.ofNat 64 (4 * j + 2) := by bv_omega
    have ha3 : blkAddr + BitVec.ofNat 64 (4 * j) + 3#64 = blkAddr + BitVec.ofNat 64 (4 * j + 3) := by bv_omega
    rw [ha0, ha1, ha2, ha3,
        hblkBytes (4 * j) (by omega), hblkBytes (4 * j + 1) (by omega),
        hblkBytes (4 * j + 2) (by omega), hblkBytes (4 * j + 3) (by omega)]
    simp [w16, parseBlock64, Array.getD, hj]
  obtain ⟨st1, hrun1, _, hx1_1, hx2_1, hx3_1, hx12_1, hr20_1, hr21_1, hr22_1, hr23_1, hw16_1, hst_1, hk_1⟩ :=
    sha256block_load_loop blkAddr stAddr wAddr kAddr lay (fun j => w16.getD j 0#32)
      16 0 st0 3078 rfl (by omega) hx0_0 hx1_0 hx2_0 hx3_0 hx12_0 hblk_words (by intro j hj; omega)
  -- Phase 3: 48-word schedule expansion loop (1008 steps: 3078 -> 2070)
  have hw16_sz : w16.size = 0 + 16 := by simp [w16, parseBlock64]
  obtain ⟨st2, hrun2, hx1_2, hx2_2, hx3_2, hr20_2, hr21_2, hr22_2, hr23_2, hw64_2, hst_2, hk_2⟩ :=
    sha256block_sched_loop blkAddr stAddr wAddr kAddr lay 48 0 w16 st1 2070 rfl (by omega) hw16_sz
      hx1_1 hx2_1 hx3_1 hx12_1 hw16_1
  have hmap48 : (List.range 48).map (· + 0) = List.range 48 := by simp
  have hw_eq : ((List.range 48).map (· + 0)).foldl schedStepFn w16 = scheduleSpec w16 := by
    rw [hmap48]; rfl
  rw [hw_eq] at hw64_2
  -- Phase 4: Load working vars (5 steps: 2070 -> 2065)
  obtain ⟨st3, hrun3, hmem3, hx1_3, hx2_3, hx3_3, hx12_3, hr20_3, hr21_3, hr22_3, hr23_3,
          h4_3, h5_3, h6_3, h7_3, h8_3, h9_3, h10_3, h11_3⟩ :=
    sha256block_load_vars st2 stAddr hx1_2 2065
  have hst2_eq : ∀ j < 8, (rd st2.mem (stAddr + BitVec.ofNat 64 (j * 8)) 8).setWidth 32 = h.getD j 0#32 := by
    intro j hj; rw [hst_2 j hj, hst_1 j hj, hmem0]; exact hstate j hj
  have hk3_eq : ∀ j < 64, (rd st3.mem (kAddr + BitVec.ofNat 64 (j * 8)) 8).setWidth 32 = k256Array.getD j 0#32 := by
    intro j hj; rw [hmem3, hk_2 j hj, hk_1 j hj, hmem0]; exact hktab j hj
  have hw3_eq : ∀ j < 64, (rd st3.mem (wAddr + BitVec.ofNat 64 (j * 4)) 4).setWidth 32 = (scheduleSpec w16).getD j 0#32 := by
    intro j hj; rw [hmem3]; exact hw64_2 j hj
  -- Phase 5: 64 compression rounds (2048 steps: 2065 -> 17)
  let v0 : ShaVars :=
    (h.getD 0 0#32, h.getD 1 0#32, h.getD 2 0#32, h.getD 3 0#32,
     h.getD 4 0#32, h.getD 5 0#32, h.getD 6 0#32, h.getD 7 0#32)
  have hv0_regs : (getReg st3 4).setWidth 32 = v0.1 ∧ (getReg st3 5).setWidth 32 = v0.2.1 ∧
      (getReg st3 6).setWidth 32 = v0.2.2.1 ∧ (getReg st3 7).setWidth 32 = v0.2.2.2.1 ∧
      (getReg st3 8).setWidth 32 = v0.2.2.2.2.1 ∧ (getReg st3 9).setWidth 32 = v0.2.2.2.2.2.1 ∧
      (getReg st3 10).setWidth 32 = v0.2.2.2.2.2.2.1 ∧ (getReg st3 11).setWidth 32 = v0.2.2.2.2.2.2.2 := by
    refine ⟨h4_3.trans (hst2_eq 0 (by omega)), h5_3.trans (hst2_eq 1 (by omega)),
            h6_3.trans (hst2_eq 2 (by omega)), h7_3.trans (hst2_eq 3 (by omega)),
            h8_3.trans (hst2_eq 4 (by omega)), h9_3.trans (hst2_eq 5 (by omega)),
            h10_3.trans (hst2_eq 6 (by omega)), h11_3.trans (hst2_eq 7 (by omega))⟩
  obtain ⟨st4, hrun4, hmem4, hx1_4, hr20_4, hr21_4, hr22_4, hr23_4,
          h4_4, h5_4, h6_4, h7_4, h8_4, h9_4, h10_4, h11_4⟩ :=
    sha256block_round_loop wAddr kAddr (scheduleSpec w16) 64 0 v0 st3 17 rfl (by omega)
      (hx2_3.trans hx2_2) (hx3_3.trans hx3_2) hx12_3 hv0_regs hk3_eq hw3_eq
  let vEnd := (List.range 64).foldl (fun acc idx => shaRoundSpec (k256Array.getD idx 0#32) ((scheduleSpec w16).getD idx 0#32) acc) v0
  have hmap64 : (List.range 64).map (· + 0) = List.range 64 := by simp
  have hvEnd_eq : ((List.range 64).map (· + 0)).foldl
      (fun acc idx => shaRoundSpec (k256Array.getD idx 0#32) ((scheduleSpec w16).getD idx 0#32) acc) v0 = vEnd := by
    rw [hmap64]
  rw [hvEnd_eq] at h4_4 h5_4 h6_4 h7_4 h8_4 h9_4 h10_4 h11_4
  -- Phase 6: Feed-forward & exit (17 steps: 17 -> .ok st')
  obtain ⟨st', hrun5, hr20_5, hr21_5, hr22_5, hr23_5,
          hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ :=
    sha256block_feedforward stAddr vEnd.1 vEnd.2.1 vEnd.2.2.1 vEnd.2.2.2.1
      vEnd.2.2.2.2.1 vEnd.2.2.2.2.2.1 vEnd.2.2.2.2.2.2.1 vEnd.2.2.2.2.2.2.2 st4
      (hx1_4.trans hx1_3) h4_4 h5_4 h6_4 h7_4 h8_4 h9_4 h10_4 h11_4 lay.st_disj
  have hst4_eq : ∀ j < 8, (rd st4.mem (stAddr + BitVec.ofNat 64 (j * 8)) 8).setWidth 32 = h.getD j 0#32 := by
    intro j hj; rw [hmem4, hmem3]; exact hst2_eq j hj
  refine ⟨st', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hrun0.trans (hrun1.trans (hrun2.trans (hrun3.trans (hrun4.trans hrun5))))
  · exact hr20_5.trans (hr20_4.trans (hr20_3.trans (hr20_2.trans (hr20_1.trans hr20_0))))
  · exact hr21_5.trans (hr21_4.trans (hr21_3.trans (hr21_2.trans (hr21_1.trans hr21_0))))
  · exact hr22_5.trans (hr22_4.trans (hr22_3.trans (hr22_2.trans (hr22_1.trans hr22_0))))
  · exact hr23_5.trans (hr23_4.trans (hr23_3.trans (hr23_2.trans (hr23_1.trans hr23_0))))
  · intro ⟨j, hj⟩
    have h0' := hst4_eq 0 (by omega); have h1' := hst4_eq 1 (by omega)
    have h2' := hst4_eq 2 (by omega); have h3' := hst4_eq 3 (by omega)
    have h4' := hst4_eq 4 (by omega); have h5' := hst4_eq 5 (by omega)
    have h6' := hst4_eq 6 (by omega); have h7' := hst4_eq 7 (by omega)
    have hcomp : sha256Compress h blk =
        #[h.getD 0 0#32 + vEnd.1, h.getD 1 0#32 + vEnd.2.1, h.getD 2 0#32 + vEnd.2.2.1,
          h.getD 3 0#32 + vEnd.2.2.2.1, h.getD 4 0#32 + vEnd.2.2.2.2.1, h.getD 5 0#32 + vEnd.2.2.2.2.2.1,
          h.getD 6 0#32 + vEnd.2.2.2.2.2.2.1, h.getD 7 0#32 + vEnd.2.2.2.2.2.2.2] := by
      unfold sha256Compress
      dsimp only
    rw [hcomp]
    have harr8 : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 d : BitVec 32),
        #[x0, x1, x2, x3, x4, x5, x6, x7].getD 0 d = x0 ∧
        #[x0, x1, x2, x3, x4, x5, x6, x7].getD 1 d = x1 ∧
        #[x0, x1, x2, x3, x4, x5, x6, x7].getD 2 d = x2 ∧
        #[x0, x1, x2, x3, x4, x5, x6, x7].getD 3 d = x3 ∧
        #[x0, x1, x2, x3, x4, x5, x6, x7].getD 4 d = x4 ∧
        #[x0, x1, x2, x3, x4, x5, x6, x7].getD 5 d = x5 ∧
        #[x0, x1, x2, x3, x4, x5, x6, x7].getD 6 d = x6 ∧
        #[x0, x1, x2, x3, x4, x5, x6, x7].getD 7 d = x7 :=
      fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have ha := harr8 (h.getD 0 0#32 + vEnd.1) (h.getD 1 0#32 + vEnd.2.1) (h.getD 2 0#32 + vEnd.2.2.1)
      (h.getD 3 0#32 + vEnd.2.2.2.1) (h.getD 4 0#32 + vEnd.2.2.2.2.1) (h.getD 5 0#32 + vEnd.2.2.2.2.2.1)
      (h.getD 6 0#32 + vEnd.2.2.2.2.2.2.1) (h.getD 7 0#32 + vEnd.2.2.2.2.2.2.2) 0#32
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j'
    · dsimp only; rw [hs0, setWidth_ze, h0', ha.1]
    · dsimp only; rw [hs1, setWidth_ze, h1', ha.2.1]
    · dsimp only; rw [hs2, setWidth_ze, h2', ha.2.2.1]
    · dsimp only; rw [hs3, setWidth_ze, h3', ha.2.2.2.1]
    · dsimp only; rw [hs4, setWidth_ze, h4', ha.2.2.2.2.1]
    · dsimp only; rw [hs5, setWidth_ze, h5', ha.2.2.2.2.2.1]
    · dsimp only; rw [hs6, setWidth_ze, h6', ha.2.2.2.2.2.2.1]
    · dsimp only; rw [hs7, setWidth_ze, h7', ha.2.2.2.2.2.2.2]
    · omega

end OS4.Sha256Asm
