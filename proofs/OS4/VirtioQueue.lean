import OS4.Drivers
import OS4.Loops

/-!
# Virtio queue setup: `new-vq` establishes `RxQueue` and `TxQueue` (V4, H-queue)

`Drivers.lean` assumes `RxQueue` and `TxQueue` (the 5-cell queue record that
`new-vq` builds in the dictionary: size, seen, descriptor table address `D`
aligned to 16 just after the 40-byte record, and available ring `AV = D + 16 * n`).

Here we prove that `Words.«new-vq»` itself builds that exact layout (`new_vq_ok`),
and therefore establishes `RxQueue` for `n = 64` (`new_vq_rx_queue`) and `TxQueue`
for `n = 8` (`new_vq_tx_queue`), under the trusted separation hypothesis
(`DictApart`) that the kernel's `dp`, `dict-owner`, and `'dict-end` cells lie
apart from each other and from the dictionary region `[Q, Q + total)`.
-/

namespace OS4.VirtioQueue
open OS4 OS4.Drivers

abbrev ownerA : Cell := kernelAddr "dict-owner"
abbrev dpA : Cell := Prim.dpA
abbrev dictEndA : Cell := Prim.dictEndA

/-- The kernel cells `dp`, `dict-owner`, and `'dict-end` are pairwise apart,
and each is apart from the `sz`-byte dictionary region starting at `Q`. -/
structure DictApart (Q : Cell) (sz : Nat) : Prop where
  dp_owner : 8 ≤ (dpA - ownerA).toNat ∧ 8 ≤ (ownerA - dpA).toNat
  dp_end : 8 ≤ (dpA - dictEndA).toNat ∧ 8 ≤ (dictEndA - dpA).toNat
  owner_end : 8 ≤ (ownerA - dictEndA).toNat ∧ 8 ≤ (dictEndA - ownerA).toNat
  dp_dict : sz ≤ (dpA - Q).toNat ∧ 8 ≤ (Q - dpA).toNat
  owner_dict : sz ≤ (ownerA - Q).toNat ∧ 8 ≤ (Q - ownerA).toNat
  end_dict : sz ≤ (dictEndA - Q).toNat ∧ 8 ≤ (Q - dictEndA).toNat

theorem rd_wr_apart8 {m : Mem} {a b v : Cell}
    (h1 : 8 ≤ (b - a).toNat) (h2 : 8 ≤ (a - b).toNat) :
    rd (wr m a 8 v) b 8 = rd m b 8 :=
  rd_wr_other m a b v h1 h2

theorem rd_wr_dict_meta {m : Mem} {Q k off v : Cell} {sz : Nat}
    (hk : sz ≤ (k - Q).toNat ∧ 8 ≤ (Q - k).toNat) (hoff : off.toNat + 8 ≤ sz) :
    rd (wr m (Q + off) 8 v) k 8 = rd m k 8 := by
  obtain ⟨h1, h2⟩ := hk
  exact rd_wr_other m (Q + off) k v (by bv_omega) (by bv_omega)

theorem rd_wr_meta_dict {m : Mem} {Q k off v : Cell} {sz : Nat}
    (hk : sz ≤ (k - Q).toNat ∧ 8 ≤ (Q - k).toNat) (hoff : off.toNat + 8 ≤ sz) :
    rd (wr m k 8 v) (Q + off) 8 = rd m (Q + off) 8 := by
  obtain ⟨h1, h2⟩ := hk
  exact rd_wr_other m k (Q + off) v (by bv_omega) (by bv_omega)

theorem rd_wr_qcell {m : Mem} {Q a b v : Cell}
    (ha : a.toNat + 8 ≤ 40) (hb : b.toNat + 8 ≤ 40)
    (hne : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    rd (wr m (Q + a) 8 v) (Q + b) 8 = rd m (Q + b) 8 :=
  rd_wr_other m (Q + a) (Q + b) v (by bv_omega) (by bv_omega)

theorem align4_ge (x : Cell) (hx : x.toNat + 3 < 2 ^ 64) :
    x.toNat ≤ ((x + 3#64) &&& 18446744073709551612#64).toNat := by
  have hx' : x ≤ 18446744073709551612#64 := by
    change x.toNat ≤ (18446744073709551612#64).toNat
    simp only [BitVec.toNat_ofNat]; omega
  have : x ≤ (x + 3#64) &&& 18446744073709551612#64 := by bv_decide
  simpa [BitVec.le_def] using this

theorem add_toNat_eq {a b : Cell} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem sub_toNat_eq {a b : Cell} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  bv_omega

/-- `claim` when the dictionary is unowned (`0`) or already owned by `u`:
stores `u` in `dict-owner` without pausing. -/
theorem claim_ok (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hown : rd m ownerA 8 = 0#64 ∨ rd m ownerA 8 = u) :
    Words.«claim» ⟨s, r, m, u, e⟩ = .ok ⟨s, r, wr m ownerA 8 u, u, e⟩ := by
  refine loopThread_eq _ _ 12 _ ?_ (by simp [outOfFuel])
  rcases hown with h | h <;> simp [forth, ownerA, h]

/-- `align#2` aligns `dp` up to a multiple of 8. -/
theorem align_ok (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hown : rd m ownerA 8 = 0#64 ∨ rd m ownerA 8 = u)
    (hdo : 8 ≤ (dpA - ownerA).toNat ∧ 8 ≤ (ownerA - dpA).toNat) :
    let Q := (rd m dpA 8 + 7#64) &&& 18446744073709551608#64
    Words.«align#2» ⟨s, r, m, u, e⟩ = .ok ⟨s, r, wr (wr m ownerA 8 u) dpA 8 Q, u, e⟩ := by
  intro Q
  have hc := claim_ok s r m u e hown
  have hdp : rd (wr m ownerA 8 u) dpA 8 = rd m dpA 8 := rd_wr_apart8 hdo.1 hdo.2
  simp only [Words.«align#2», Words.«align#2».code, thread]
  generalize Words.«claim» = CL at hc ⊢
  simp [forth, hc, dpA, Prim.dpA, hdp, Q]

/-- `,#2` stores `x` at `dp` and advances `dp` by 8, when `dp ≤ dictEnd - 8`. -/
theorem comma_ok (x : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hown : rd m ownerA 8 = 0#64 ∨ rd m ownerA 8 = u)
    (hdo : 8 ≤ (dpA - ownerA).toNat ∧ 8 ≤ (ownerA - dpA).toNat)
    (hoe : 8 ≤ (ownerA - dictEndA).toNat ∧ 8 ≤ (dictEndA - ownerA).toNat)
    (hroom : (rd m dictEndA 8 - 8#64).ult (rd m dpA 8) = false) :
    let d := rd m dpA 8
    Words.«,#2» ⟨x :: s, r, m, u, e⟩ =
      .ok ⟨s, r, wr (wr (wr m ownerA 8 u) d 8 x) dpA 8 (d + 8#64), u, e⟩ := by
  intro d
  have hc := claim_ok (x :: s) r m u e hown
  have hdp : rd (wr m ownerA 8 u) dpA 8 = d := rd_wr_apart8 hdo.1 hdo.2
  have hde : rd (wr m ownerA 8 u) dictEndA 8 = rd m dictEndA 8 := rd_wr_apart8 hoe.2 hoe.1
  have hroom' : (rd m dictEndA 8 - 8#64).ult d = false := hroom
  simp only [Words.«,#2», Words.«,#2».code, thread]
  generalize Words.«claim» = CL at hc ⊢
  simp [forth, hc, hdp, hde, hroom']

/-- `allot#2` advances `dp` by `k` when `k ≤ dict-end - dp`. -/
theorem allot_ok (k : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hown : rd m ownerA 8 = 0#64 ∨ rd m ownerA 8 = u)
    (hdo : 8 ≤ (dpA - ownerA).toNat ∧ 8 ≤ (ownerA - dpA).toNat)
    (hroom : ∀ st, BitVec.slt (kval "dict-end" st - rd m dpA 8) k = false) :
    let d := rd m dpA 8
    Words.«allot#2» ⟨k :: s, r, m, u, e⟩ =
      .ok ⟨s, r, wr (wr m ownerA 8 u) dpA 8 (d + k), u, e⟩ := by
  intro d
  have hc := claim_ok (k :: s) r m u e hown
  have hdp : rd (wr m ownerA 8 u) dpA 8 = d := rd_wr_apart8 hdo.1 hdo.2
  have hrm := hroom ⟨k :: k :: s, r, wr m ownerA 8 u, u, e⟩
  simp only [Words.«allot#2», Words.«allot#2».code, thread]
  generalize Words.«claim» = CL at hc ⊢
  simp [forth, hc, dpA, Prim.dpA, hdp, d, hrm]

/-! ## Execution of `new-vq` in 3 short chunks (clean contexts) -/

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem new_vq_part1 (n Q D : Cell) (s r : List Cell) (m m0 m1 m2 m3 m4 m5 : Mem) (u : Cell) (e : Nat)
    (h0 : Words.«align#2» ⟨n :: s, r, m, u, e⟩ = .ok ⟨n :: s, r, m0, u, e⟩)
    (hdp0 : rd m0 dpA 8 = Q)
    (h1 : Words.«,#2» ⟨n :: n :: s, Q :: r, m0, u, e⟩ = .ok ⟨n :: s, Q :: r, m1, u, e⟩)
    (h2 : Words.«,#2» ⟨0#64 :: n :: s, Q :: r, m1, u, e⟩ = .ok ⟨n :: s, Q :: r, m2, u, e⟩)
    (h3 : Words.«,#2» ⟨0#64 :: n :: s, Q :: r, m2, u, e⟩ = .ok ⟨n :: s, Q :: r, m3, u, e⟩)
    (h4 : Words.«,#2» ⟨0#64 :: n :: s, Q :: r, m3, u, e⟩ = .ok ⟨n :: s, Q :: r, m4, u, e⟩)
    (h5 : Words.«,#2» ⟨0#64 :: n :: s, Q :: r, m4, u, e⟩ = .ok ⟨n :: s, Q :: r, m5, u, e⟩)
    (hdp5 : rd m5 dpA 8 = Q + 40#64)
    (hD : D = (Q + 40#64 + 15#64) &&& 18446744073709551600#64) :
    run Words.«new-vq».code 69 0 ⟨n :: s, r, m, u, e⟩ =
      run Words.«new-vq».code 49 20 ⟨n :: s, Q :: r, wr m5 dpA 8 D, u, e⟩ := by
  rw [show (69 : Nat) = 49 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
    1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [Words.«new-vq».code]
  generalize Words.«align#2» = AL at h0 ⊢
  generalize Words.«,#2» = CM at h1 h2 h3 h4 h5 ⊢
  generalize Words.«allot#2» = AT
  simp [forth, dpA, Prim.dpA, h0, hdp0, h1, h2, h3, h4, h5, hdp5, hD]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem new_vq_part2 (n Q D avSz U : Cell) (s r : List Cell) (m5a m6 m7a m7 m8a : Mem) (u : Cell) (e : Nat)
    (hd5 : rd m5a dpA 8 = D)
    (hm6 : m6 = wr m5a (Q + 16#64) 8 D)
    (ha1 : Words.«allot#2» ⟨(n * 16#64) :: n :: s, Q :: r, m6, u, e⟩ = .ok ⟨n :: s, Q :: r, m7a, u, e⟩)
    (hd7a : rd m7a dpA 8 = D + n * 16#64)
    (hm7 : m7 = wr m7a (Q + 24#64) 8 (D + n * 16#64))
    (hav : avSz = (n <<< 1) + 6#64)
    (ha2 : Words.«allot#2» ⟨avSz :: n :: s, Q :: r, m7, u, e⟩ = .ok ⟨n :: s, Q :: r, m8a, u, e⟩)
    (hd8a : rd m8a dpA 8 = D + n * 16#64 + avSz)
    (hU : U = (D + n * 16#64 + avSz + 3#64) &&& 18446744073709551612#64) :
    run Words.«new-vq».code 49 20 ⟨n :: s, Q :: r, m5a, u, e⟩ =
      run Words.«new-vq».code 21 48 ⟨n :: s, Q :: r, wr m8a dpA 8 U, u, e⟩ := by
  rw [show (49 : Nat) = 21 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
    1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
    1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [Words.«new-vq».code]
  generalize Words.«align#2» = AL
  generalize Words.«,#2» = CM
  generalize Words.«allot#2» = AT at ha1 ha2 ⊢
  subst hm6 hm7 hav hU
  simp [forth, dpA, Prim.dpA, hd5, ha1, hd7a, ha2, hd8a]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem new_vq_part3 (n Q D U uSz : Cell) (s r : List Cell) (m8b m8 m9 : Mem) (u : Cell) (e : Nat)
    (hd8b : rd m8b dpA 8 = U)
    (hm8 : m8 = wr m8b (Q + 32#64) 8 U)
    (hu : uSz = n * 8#64 + 6#64)
    (ha3 : Words.«allot#2» ⟨uSz :: s, Q :: r, m8, u, e⟩ = .ok ⟨s, Q :: r, m9, u, e⟩)
    (hd9 : rd m9 dpA 8 = U + uSz)
    (hdesc9 : rd m9 (Q + 16#64) 8 = D) :
    run Words.«new-vq».code 21 48 ⟨n :: s, Q :: r, m8b, u, e⟩ =
      .ok ⟨Q :: s, r, Prim.fillM (U + uSz - D).toNat m9 D 0#8, u, e⟩ := by
  rw [show (21 : Nat) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
    1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [Words.«new-vq».code]
  generalize Words.«align#2» = AL
  generalize Words.«,#2» = CM
  generalize Words.«allot#2» = AT at ha3 ⊢
  subst hm8 hu
  simp [forth, dpA, Prim.dpA, hd8b, ha3, hd9, hdesc9]

/-- Total bytes `new-vq` uses in the dictionary for an `n`-entry queue. -/
def vqBytes (n : Nat) : Nat := 26 * n + 70

theorem slt_false_room {endV pos k : Cell}
    (hend : endV.toNat < 2 ^ 63) (hpos : pos.toNat + k.toNat ≤ endV.toNat) :
    BitVec.slt (endV - pos) k = false := by
  have ha : (endV - pos).toNat = endV.toNat - pos.toNat := by bv_omega
  have h1 : (endV - pos).toInt = (endV - pos).toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have h2 : k.toInt = k.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  simp only [BitVec.slt, decide_eq_false_iff_not, h1, h2]
  omega

/-- **`new-vq` establishes the queue record layout (H-queue):**
For any queue size `n` with `n ≤ 64`, starting from aligned `here = Q` with
enough room in the dictionary and kernel metadata apart from `[Q, Q + vqBytes n)`,
`Words.«new-vq»` returns `Q` and leaves `size = n`, `seen = 0`, `desc = D`,
`avail = D + 16 * n`, and `40 ≤ D - Q ≤ 55`. -/
theorem new_vq_ok (n : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hn : n.toNat ≤ 64)
    (hown : rd m ownerA 8 = 0#64 ∨ rd m ownerA 8 = u)
    (Q : Cell) (hQ : (rd m dpA 8 + 7#64) &&& 18446744073709551608#64 = Q)
    (hQhi : Q.toNat + vqBytes n.toNat < 2 ^ 63)
    (hsep : DictApart Q (vqBytes n.toNat))
    (hdict : Q.toNat + vqBytes n.toNat ≤ (rd m dictEndA 8).toNat)
    (hkv : ∀ st, Q.toNat + vqBytes n.toNat ≤ (kval "dict-end" st).toNat ∧ (kval "dict-end" st).toNat < 2 ^ 63) :
    let D := (Q + 40#64 + 15#64) &&& 18446744073709551600#64
    ∃ m', Words.«new-vq» ⟨n :: s, r, m, u, e⟩ = .ok ⟨Q :: s, r, m', u, e⟩ ∧
      rd m' Q 8 = n ∧
      rd m' (Q + 8#64) 8 = 0#64 ∧
      rd m' (Q + 16#64) 8 = D ∧
      rd m' (Q + 24#64) 8 = D + n * 16#64 ∧
      40 ≤ (D - Q).toNat ∧ (D - Q).toNat ≤ 55 := by
  intro D
  have hQhi' : Q.toNat + (26 * n.toNat + 70) < 2 ^ 63 := hQhi
  have hdict' : Q.toNat + (26 * n.toNat + 70) ≤ (rd m dictEndA 8).toNat := hdict
  have hgap : 40 ≤ (D - Q).toNat ∧ (D - Q).toNat ≤ 55 := new_vq_gap Q (by bv_omega)
  have hDn : D.toNat = Q.toNat + (D - Q).toNat := by bv_omega
  -- Reusable preservation helpers
  have hdp_keep : ∀ (mc : Mem) (off v : Cell), off.toNat + 8 ≤ 40 →
      rd (wr mc dpA 8 v) (Q + off) 8 = rd mc (Q + off) 8 :=
    fun mc off v hoff => rd_wr_meta_dict hsep.dp_dict (by unfold vqBytes; omega)
  have hown_keep : ∀ (mc : Mem) (off v : Cell), off.toNat + 8 ≤ 40 →
      rd (wr mc ownerA 8 v) (Q + off) 8 = rd mc (Q + off) 8 :=
    fun mc off v hoff => rd_wr_meta_dict hsep.owner_dict (by unfold vqBytes; omega)
  -- Step 0: align#2
  let m0 := wr (wr m ownerA 8 u) dpA 8 Q
  have h0 : Words.«align#2» ⟨n :: s, r, m, u, e⟩ = .ok ⟨n :: s, r, m0, u, e⟩ := by
    simpa [m0, hQ] using align_ok (n :: s) r m u e hown hsep.dp_owner
  have hown0 : rd m0 ownerA 8 = u := by
    simp only [m0]; rw [rd_wr_apart8 hsep.dp_owner.2 hsep.dp_owner.1, rd_wr_same]
  have hde0 : rd m0 dictEndA 8 = rd m dictEndA 8 := by
    simp only [m0]
    rw [rd_wr_apart8 hsep.dp_end.2 hsep.dp_end.1, rd_wr_apart8 hsep.owner_end.2 hsep.owner_end.1]
  have hdp0 : rd m0 dpA 8 = Q := by simp only [m0]; exact rd_wr_same _ _ _
  -- Step 1..5: five `,#2`
  have comma_step : ∀ (x : Cell) (mc : Mem) (off : Cell),
      off.toNat + 8 ≤ 40 →
      rd mc ownerA 8 = u → rd mc dpA 8 = Q + off → rd mc dictEndA 8 = rd m dictEndA 8 →
      ∃ mc', Words.«,#2» ⟨x :: n :: s, Q :: r, mc, u, e⟩ = .ok ⟨n :: s, Q :: r, mc', u, e⟩ ∧
        rd mc' ownerA 8 = u ∧ rd mc' dpA 8 = Q + (off + 8#64) ∧ rd mc' dictEndA 8 = rd m dictEndA 8 ∧
        rd mc' (Q + off) 8 = x ∧
        (∀ off' : Cell, off'.toNat + 8 ≤ 40 →
          (off.toNat + 8 ≤ off'.toNat ∨ off'.toNat + 8 ≤ off.toNat) →
          rd mc' (Q + off') 8 = rd mc (Q + off') 8) := by
    intro x mc off hoff ho hd hde
    have hrm : (rd mc dictEndA 8 - 8#64).ult (rd mc dpA 8) = false := by
      rw [hde, hd]
      have : (Q + off).toNat = Q.toNat + off.toNat := by bv_omega
      simp only [BitVec.ult, decide_eq_false_iff_not]; bv_omega
    have hc := comma_ok x (n :: s) (Q :: r) mc u e (Or.inr ho) hsep.dp_owner hsep.owner_end hrm
    rw [hd] at hc
    refine ⟨_, hc, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rd_wr_apart8 hsep.dp_owner.2 hsep.dp_owner.1,
          rd_wr_dict_meta hsep.owner_dict (by unfold vqBytes; omega), rd_wr_same]
    · rw [rd_wr_same, BitVec.add_assoc]
    · rw [rd_wr_apart8 hsep.dp_end.2 hsep.dp_end.1,
          rd_wr_dict_meta hsep.end_dict (by unfold vqBytes; omega),
          rd_wr_apart8 hsep.owner_end.2 hsep.owner_end.1, hde]
    · rw [hdp_keep _ off _ hoff, rd_wr_same]
    · intro off' hoff' hne
      rw [hdp_keep _ off' _ hoff', rd_wr_qcell hoff hoff' hne, hown_keep _ off' _ hoff']
  obtain ⟨m1, h1, ho1, hdp1, hde1, hq0_1, hk1⟩ := comma_step n m0 0#64 (by decide) hown0 (by simpa using hdp0) hde0
  obtain ⟨m2, h2, ho2, hdp2, hde2, hq8_2, hk2⟩ := comma_step 0#64 m1 8#64 (by decide) ho1 hdp1 hde1
  obtain ⟨m3, h3, ho3, hdp3, hde3, _, hk3⟩ := comma_step 0#64 m2 16#64 (by decide) ho2 hdp2 hde2
  obtain ⟨m4, h4, ho4, hdp4, hde4, _, hk4⟩ := comma_step 0#64 m3 24#64 (by decide) ho3 hdp3 hde3
  obtain ⟨m5, h5, ho5, hdp5, _, _, hk5⟩ := comma_step 0#64 m4 32#64 (by decide) ho4 hdp4 hde4
  have hq0_5 : rd m5 (Q + 0#64) 8 = n := by
    rw [hk5 0#64 (by decide) (by decide), hk4 0#64 (by decide) (by decide),
        hk3 0#64 (by decide) (by decide), hk2 0#64 (by decide) (by decide), hq0_1]
  have hq8_5 : rd m5 (Q + 8#64) 8 = 0#64 := by
    rw [hk5 8#64 (by decide) (by decide), hk4 8#64 (by decide) (by decide),
        hk3 8#64 (by decide) (by decide), hq8_2]
  -- Align dp to D, store D at Q+16, allot n*16
  let m5a := wr m5 dpA 8 D
  have hd5a : rd m5a dpA 8 = D := rd_wr_same _ _ _
  let m6 := wr m5a (Q + 16#64) 8 D
  have ho6 : rd m6 ownerA 8 = u := by
    simp only [m6, m5a]
    rw [rd_wr_dict_meta hsep.owner_dict (by simp only [BitVec.toNat_ofNat]; unfold vqBytes; omega),
        rd_wr_apart8 hsep.dp_owner.2 hsep.dp_owner.1, ho5]
  have hd6 : rd m6 dpA 8 = D := by
    simp only [m6, m5a]
    rw [rd_wr_dict_meta hsep.dp_dict (by simp only [BitVec.toNat_ofNat]; unfold vqBytes; omega), rd_wr_same]
  have hn16 : (n * 16#64).toNat = n.toNat * 16 := by bv_omega
  have ha1 := allot_ok (n * 16#64) (n :: s) (Q :: r) m6 u e (Or.inr ho6) hsep.dp_owner
    (fun st => by rw [hd6]; exact slt_false_room (hkv st).2 (by have := (hkv st).1; unfold vqBytes at this; omega))
  rw [hd6] at ha1
  let m7a := wr (wr m6 ownerA 8 u) dpA 8 (D + n * 16#64)
  have hd7a : rd m7a dpA 8 = D + n * 16#64 := rd_wr_same _ _ _
  let m7 := wr m7a (Q + 24#64) 8 (D + n * 16#64)
  have ho7 : rd m7 ownerA 8 = u := by
    simp only [m7, m7a]
    rw [rd_wr_dict_meta hsep.owner_dict (by simp only [BitVec.toNat_ofNat]; unfold vqBytes; omega),
        rd_wr_apart8 hsep.dp_owner.2 hsep.dp_owner.1, rd_wr_same]
  have hd7 : rd m7 dpA 8 = D + n * 16#64 := by
    simp only [m7, m7a]
    rw [rd_wr_dict_meta hsep.dp_dict (by simp only [BitVec.toNat_ofNat]; unfold vqBytes; omega), rd_wr_same]
  -- allot avSz = n*2 + 6
  let avSz : Cell := (n <<< 1) + 6#64
  have havSz : avSz.toNat = 2 * n.toNat + 6 := by simp only [avSz]; bv_omega
  have hD16 : (D + n * 16#64).toNat = D.toNat + n.toNat * 16 := by
    rw [add_toNat_eq (by omega), hn16]
  have ha2 := allot_ok avSz (n :: s) (Q :: r) m7 u e (Or.inr ho7) hsep.dp_owner
    (fun st => by rw [hd7]; exact slt_false_room (hkv st).2 (by have := (hkv st).1; unfold vqBytes at this; omega))
  rw [hd7] at ha2
  let m8a := wr (wr m7 ownerA 8 u) dpA 8 (D + n * 16#64 + avSz)
  have hd8a : rd m8a dpA 8 = D + n * 16#64 + avSz := rd_wr_same _ _ _
  let U : Cell := (D + n * 16#64 + avSz + 3#64) &&& 18446744073709551612#64
  have hD16av : (D + n * 16#64 + avSz).toNat = D.toNat + n.toNat * 16 + avSz.toNat := by
    rw [add_toNat_eq (by omega), hD16]
  have hUlo : D.toNat ≤ U.toNat := by
    have h1' : (D + n * 16#64 + avSz).toNat ≤ U.toNat := align4_ge (D + n * 16#64 + avSz) (by omega)
    omega
  have hUhi : U.toNat ≤ Q.toNat + 18 * n.toNat + 64 := by
    have h1' : (D + n * 16#64 + avSz + 3#64).toNat = D.toNat + n.toNat * 16 + avSz.toNat + 3 := by
      rw [add_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega), hD16av]; simp only [BitVec.toNat_ofNat]
    have h2' : U.toNat ≤ (D + n * 16#64 + avSz + 3#64).toNat := by
      simp only [U, BitVec.toNat_and]; exact Nat.and_le_left
    omega
  let m8b := wr m8a dpA 8 U
  have hd8b : rd m8b dpA 8 = U := rd_wr_same _ _ _
  let m8 := wr m8b (Q + 32#64) 8 U
  have ho8 : rd m8 ownerA 8 = u := by
    simp only [m8, m8b, m8a]
    rw [rd_wr_dict_meta hsep.owner_dict (by simp only [BitVec.toNat_ofNat]; unfold vqBytes; omega),
        rd_wr_apart8 hsep.dp_owner.2 hsep.dp_owner.1,
        rd_wr_apart8 hsep.dp_owner.2 hsep.dp_owner.1, rd_wr_same]
  have hd8 : rd m8 dpA 8 = U := by
    simp only [m8, m8b]
    rw [rd_wr_dict_meta hsep.dp_dict (by simp only [BitVec.toNat_ofNat]; unfold vqBytes; omega), rd_wr_same]
  -- allot uSz = n*8 + 6
  let uSz : Cell := n * 8#64 + 6#64
  have huSz : uSz.toNat = 8 * n.toNat + 6 := by simp only [uSz]; bv_omega
  have ha3 := allot_ok uSz s (Q :: r) m8 u e (Or.inr ho8) hsep.dp_owner
    (fun st => by rw [hd8]; exact slt_false_room (hkv st).2 (by have := (hkv st).1; unfold vqBytes at this; omega))
  rw [hd8] at ha3
  let m9 := wr (wr m8 ownerA 8 u) dpA 8 (U + uSz)
  have hd9 : rd m9 dpA 8 = U + uSz := rd_wr_same _ _ _
  -- Record cells in m9
  have hq0_9 : rd m9 (Q + 0#64) 8 = n := by
    simp only [m9, m8, m8b, m8a, m7, m7a, m6, m5a]
    rw [hdp_keep _ 0#64 _ (by decide), hown_keep _ 0#64 _ (by decide),
        rd_wr_qcell (by decide) (by decide) (by decide), hdp_keep _ 0#64 _ (by decide),
        hdp_keep _ 0#64 _ (by decide), hown_keep _ 0#64 _ (by decide),
        rd_wr_qcell (by decide) (by decide) (by decide), hdp_keep _ 0#64 _ (by decide),
        hown_keep _ 0#64 _ (by decide), rd_wr_qcell (by decide) (by decide) (by decide),
        hdp_keep _ 0#64 _ (by decide), hq0_5]
  have hq8_9 : rd m9 (Q + 8#64) 8 = 0#64 := by
    simp only [m9, m8, m8b, m8a, m7, m7a, m6, m5a]
    rw [hdp_keep _ 8#64 _ (by decide), hown_keep _ 8#64 _ (by decide),
        rd_wr_qcell (by decide) (by decide) (by decide), hdp_keep _ 8#64 _ (by decide),
        hdp_keep _ 8#64 _ (by decide), hown_keep _ 8#64 _ (by decide),
        rd_wr_qcell (by decide) (by decide) (by decide), hdp_keep _ 8#64 _ (by decide),
        hown_keep _ 8#64 _ (by decide), rd_wr_qcell (by decide) (by decide) (by decide),
        hdp_keep _ 8#64 _ (by decide), hq8_5]
  have hq16_9 : rd m9 (Q + 16#64) 8 = D := by
    simp only [m9, m8, m8b, m8a, m7, m7a, m6]
    rw [hdp_keep _ 16#64 _ (by decide), hown_keep _ 16#64 _ (by decide),
        rd_wr_qcell (by decide) (by decide) (by decide), hdp_keep _ 16#64 _ (by decide),
        hdp_keep _ 16#64 _ (by decide), hown_keep _ 16#64 _ (by decide),
        rd_wr_qcell (by decide) (by decide) (by decide), hdp_keep _ 16#64 _ (by decide),
        hown_keep _ 16#64 _ (by decide), rd_wr_same]
  have hq24_9 : rd m9 (Q + 24#64) 8 = D + n * 16#64 := by
    simp only [m9, m8, m8b, m8a, m7]
    rw [hdp_keep _ 24#64 _ (by decide), hown_keep _ 24#64 _ (by decide),
        rd_wr_qcell (by decide) (by decide) (by decide), hdp_keep _ 24#64 _ (by decide),
        hdp_keep _ 24#64 _ (by decide), hown_keep _ 24#64 _ (by decide), rd_wr_same]
  -- Final fill zeroes [D, U + uSz), missing [Q, Q + 40)
  let m' := Prim.fillM (U + uSz - D).toNat m9 D 0#8
  have hfl : (U + uSz - D).toNat ≤ 26 * n.toNat + 70 := by
    have hUu : (U + uSz).toNat = U.toNat + uSz.toNat := add_toNat_eq (by omega)
    have hsub : (U + uSz - D).toNat = (U + uSz).toNat - D.toNat := sub_toNat_eq (by omega)
    omega
  have hfill_keep : ∀ off : Cell, off.toNat + 8 ≤ 40 → rd m' (Q + off) 8 = rd m9 (Q + off) 8 := by
    intro off hoff
    apply rd_congr
    intro i hi
    apply fillM_other
    intro j hj hEq
    have hi' : (BitVec.ofNat 64 i).toNat = i := by simp; omega
    have hj' : (BitVec.ofNat 64 j).toNat = j := by simp; omega
    have hQoff : (Q + off + BitVec.ofNat 64 i).toNat = Q.toNat + off.toNat + i := by
      have h1' := add_toNat_eq (a := Q) (b := off) (by omega)
      rw [add_toNat_eq (by omega), h1', hi']
    have hDj : (D + BitVec.ofNat 64 j).toNat = D.toNat + j := by
      rw [add_toNat_eq (by omega), hj']
    have := congrArg BitVec.toNat hEq
    omega
  refine ⟨m', ?_, ?_, ?_, ?_, ?_, hgap.1, hgap.2⟩
  · simp only [Words.«new-vq», thread]
    have hlen : Words.«new-vq».code.length = 69 := rfl
    rw [hlen]
    rw [new_vq_part1 n Q D s r m m0 m1 m2 m3 m4 m5 u e h0 hdp0 h1 h2 h3 h4 h5 hdp5 rfl]
    rw [new_vq_part2 n Q D avSz U s r m5a m6 m7a m7 m8a u e hd5a rfl ha1 hd7a rfl rfl ha2 hd8a rfl]
    exact new_vq_part3 n Q D U uSz s r m8b m8 m9 u e hd8b rfl rfl ha3 hd9 hq16_9
  · rw [show Q = Q + 0#64 by simp, hfill_keep 0#64 (by decide), hq0_9]
  · rw [hfill_keep 8#64 (by decide), hq8_9]
  · rw [hfill_keep 16#64 (by decide), hq16_9]
  · rw [hfill_keep 24#64 (by decide), hq24_9]

/-- **`new-vq` for the receive queue (`n = 64`, at `rx-vq`) establishes `RxQueue`.** -/
theorem new_vq_rx_queue (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hown : rd m ownerA 8 = 0#64 ∨ rd m ownerA 8 = u)
    (hQ : (rd m dpA 8 + 7#64) &&& 18446744073709551608#64 = Words.«rx-vq».val)
    (hQhi : Words.«rx-vq».val.toNat + vqBytes 64 < 2 ^ 63)
    (hsep : DictApart Words.«rx-vq».val (vqBytes 64))
    (hdict : Words.«rx-vq».val.toNat + vqBytes 64 ≤ (rd m dictEndA 8).toNat)
    (hkv : ∀ st, Words.«rx-vq».val.toNat + vqBytes 64 ≤ (kval "dict-end" st).toNat ∧ (kval "dict-end" st).toNat < 2 ^ 63) :
    let D := (Words.«rx-vq».val + 40#64 + 15#64) &&& 18446744073709551600#64
    ∃ m', Words.«new-vq» ⟨64#64 :: s, r, m, u, e⟩ = .ok ⟨Words.«rx-vq».val :: s, r, m', u, e⟩ ∧
      RxQueue m' D (D + 1024#64) := by
  obtain ⟨m', hrun, hsz, _, hdesc, hav, hg1, hg2⟩ :=
    new_vq_ok 64#64 s r m u e (by decide) hown Words.«rx-vq».val hQ hQhi hsep hdict hkv
  exact ⟨m', hrun, ⟨hsz, hdesc, hav, ⟨hg1, hg2⟩, rfl⟩⟩

/-- **`new-vq` for the transmit queue (`n = 8`, at `tx-vq`) establishes `TxQueue`.** -/
theorem new_vq_tx_queue (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hown : rd m ownerA 8 = 0#64 ∨ rd m ownerA 8 = u)
    (hQ : (rd m dpA 8 + 7#64) &&& 18446744073709551608#64 = Words.«tx-vq».val)
    (hQhi : Words.«tx-vq».val.toNat + vqBytes 8 < 2 ^ 63)
    (hsep : DictApart Words.«tx-vq».val (vqBytes 8))
    (hdict : Words.«tx-vq».val.toNat + vqBytes 8 ≤ (rd m dictEndA 8).toNat)
    (hkv : ∀ st, Words.«tx-vq».val.toNat + vqBytes 8 ≤ (kval "dict-end" st).toNat ∧ (kval "dict-end" st).toNat < 2 ^ 63) :
    let D := (Words.«tx-vq».val + 40#64 + 15#64) &&& 18446744073709551600#64
    ∃ m', Words.«new-vq» ⟨8#64 :: s, r, m, u, e⟩ = .ok ⟨Words.«tx-vq».val :: s, r, m', u, e⟩ ∧
      TxQueue m' D (D + 128#64) := by
  obtain ⟨m', hrun, hsz, _, hdesc, hav, hg1, hg2⟩ :=
    new_vq_ok 8#64 s r m u e (by decide) hown Words.«tx-vq».val hQ hQhi hsep hdict hkv
  exact ⟨m', hrun, ⟨hsz, hdesc, hav, ⟨hg1, hg2⟩, rfl⟩⟩

end OS4.VirtioQueue
