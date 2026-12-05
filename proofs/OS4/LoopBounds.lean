import OS4.Memory
import OS4.Words.Kernel
import OS4.Words.NetEth
import OS4.Words.NetUdp
import OS4.Words.NetTcp
import OS4.Words.Tasks
import OS4.Words.HalLinuxNet
import OS4.Words.Random
import OS4.Loops

/-!
# Termination and step bounds for the uncounted loops (V4, H-steps, TD-32)

`proofs/yields.txt` lists 15 loops without a `pause` on the system tasks' paths.
Five already have termination proofs elsewhere:
- `arp-find` (`Arp.lean`, `arp_find_range`: 8 rounds)
- `unlink` and `hash-out` (`Pools.lean`, `unlink_eq`, `hash_out_eq`)
- `find-conn` (`FindConn.lean`, `find_conn_live`)
- `data-in` (`ConnPool.lean`, `data_in_loop_writes`)

This file proves termination and explicit step bounds for the other 10:
- `fold` (at most 4 rounds for any 64-bit value)
- `port-slot` (at most 8 rounds, `#listeners`)
- `udp-slot-of` (at most 16 rounds, `#udp-ports`)
- `sum16` (at most `u / 2` rounds for any non-negative length `u`)
- `options-mss` (at most `hlen - 20` rounds, ≤ 40 for a TCP header)
- `enqueue` (one round per connection on an acyclic listener queue)
- `last-task` (one round per task in the task ring)
- `cstr>u` (one round per byte before the NUL terminator)
- `siphash` (`u / 8` word rounds + `u % 8` tail rounds)
- `(segment-out)` (guard rejects `o-len > 1460`, then `o-len` copy rounds)
-/

namespace OS4.LoopBounds
open OS4

theorem slt_true_of_lt {a b : Cell} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63)
    (h : a.toNat < b.toNat) : BitVec.slt a b = true := by
  have h1 : a.toInt = a.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have h2 : b.toInt = b.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  simp only [BitVec.slt, decide_eq_true_eq, h1, h2]
  omega

theorem slt_false_of_le {a b : Cell} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63)
    (h : b.toNat ≤ a.toNat) : BitVec.slt a b = false := by
  have h1 : a.toInt = a.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have h2 : b.toInt = b.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  simp only [BitVec.slt, decide_eq_false_iff_not, h1, h2]
  omega

theorem lt_of_slt_true {a b : Cell} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63)
    (h : BitVec.slt a b = true) : a.toNat < b.toNat := by
  have h1 : a.toInt = a.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have h2 : b.toInt = b.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  simp only [BitVec.slt, decide_eq_true_eq, h1, h2] at h
  omega

theorem le_of_slt_false {a b : Cell} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63)
    (h : BitVec.slt a b = false) : b.toNat ≤ a.toNat := by
  have h1 : a.toInt = a.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have h2 : b.toInt = b.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  simp only [BitVec.slt, decide_eq_false_iff_not, h1, h2] at h
  omega

/-! ## 1. `fold`: at most 4 rounds for any 64-bit Cell -/

def foldStep (x : Cell) : Cell := (x &&& 65535#64) + (x >>> 16)

theorem foldStep_four (x : Cell) : (foldStep (foldStep (foldStep (foldStep x)))) >>> 16 = 0#64 := by
  unfold foldStep
  have h1 : ∀ y : Cell, (y &&& 65535#64).toNat = y.toNat % 65536 := fun y => by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod y.toNat 16
  have h2 : ∀ y : Cell, (y >>> 16).toNat = y.toNat / 65536 := fun y => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h3 : ∀ y : Cell, ((y &&& 65535#64) + (y >>> 16)).toNat = y.toNat % 65536 + y.toNat / 65536 := fun y => by
    rw [BitVec.toNat_add, h1, h2]
    have hy : y.toNat < 2 ^ 64 := y.isLt
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [h2, h3, h3, h3, h3]
  simp only [BitVec.toNat_ofNat]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  omega

set_option maxHeartbeats 4000000 in
theorem fold_iter (k : Nat) (x : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    run Words.«fold».code (k + 12) 0 ⟨x :: s, r, m, u, e⟩ =
      if x >>> 16 = 0#64
      then .ok ⟨((~~~x) &&& 65535#64) :: s, r, m, u, e⟩
      else run Words.«fold».code k 0 ⟨foldStep x :: s, r, m, u, e⟩ := by
  rw [show k + 12 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  by_cases h : x >>> 16 = 0#64 <;> simp [forth, foldStep, h]

/-- **`fold` ends in at most 4 rounds** (60 fuel steps) for any 64-bit `x`. -/
theorem fold_ends (x : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ y, Words.«fold» ⟨x :: s, r, m, u, e⟩ = .ok ⟨y :: s, r, m, u, e⟩ := by
  have hrun : ∃ y, run Words.«fold».code 60 0 ⟨x :: s, r, m, u, e⟩ = .ok ⟨y :: s, r, m, u, e⟩ := by
    rw [show (60 : Nat) = 48 + 12 by omega, fold_iter]
    split
    · exact ⟨_, rfl⟩
    · rw [show (48 : Nat) = 36 + 12 by omega, fold_iter]
      split
      · exact ⟨_, rfl⟩
      · rw [show (36 : Nat) = 24 + 12 by omega, fold_iter]
        split
        · exact ⟨_, rfl⟩
        · rw [show (24 : Nat) = 12 + 12 by omega, fold_iter]
          split
          · exact ⟨_, rfl⟩
          · rw [show (12 : Nat) = 0 + 12 by omega, fold_iter, foldStep_four x]
            exact ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := hrun
  exact ⟨y, loopThread_eq _ _ 60 _ hy (by simp [outOfFuel])⟩

/-! ## 2. `port-slot`: at most 8 rounds (`#listeners`) -/

set_option maxHeartbeats 4000000 in
theorem port_slot_iter (k : Nat) (port i : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    (port = rd m (i * 24#64 + Words.«listeners».val) 8 →
      run Words.«port-slot».code (k + 11) 3 ⟨port :: s, i :: 8#64 :: r, m, u, e⟩ =
        .ok ⟨(i * 24#64 + Words.«listeners».val) :: s, r, m, u, e⟩) ∧
    (port ≠ rd m (i * 24#64 + Words.«listeners».val) 8 → i + 1#64 = 8#64 →
      run Words.«port-slot».code (k + 10) 3 ⟨port :: s, i :: 8#64 :: r, m, u, e⟩ =
        .ok ⟨0#64 :: s, r, m, u, e⟩) ∧
    (port ≠ rd m (i * 24#64 + Words.«listeners».val) 8 → i + 1#64 ≠ 8#64 →
      run Words.«port-slot».code (k + 7) 3 ⟨port :: s, i :: 8#64 :: r, m, u, e⟩ =
        run Words.«port-slot».code k 3 ⟨port :: s, (i + 1#64) :: 8#64 :: r, m, u, e⟩) := by
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [show k + 11 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [forth, h1]
  · rw [show k + 10 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [forth, h1, h2]
  · rw [show k + 7 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [forth, h1, h2]

theorem port_slot_loop (port : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∀ n (i : Cell) (k : Nat), i.toNat < 8 → i.toNat + n = 8 → 7 * n + 11 ≤ k →
      ∃ v, run Words.«port-slot».code k 3 ⟨port :: s, i :: 8#64 :: r, m, u, e⟩ =
        .ok ⟨v :: s, r, m, u, e⟩ := by
  intro n
  induction n with
  | zero => intro i _ hlt hi _; omega
  | succ t ih =>
    intro i k hlt hi hk
    by_cases h1 : port = rd m (i * 24#64 + Words.«listeners».val) 8
    · rw [show k = (k - 11) + 11 by omega]
      exact ⟨_, (port_slot_iter (k - 11) port i s r m u e).1 h1⟩
    · cases t with
      | zero =>
        have h2 : i + 1#64 = 8#64 := by bv_omega
        rw [show k = (k - 10) + 10 by omega]
        exact ⟨0#64, (port_slot_iter (k - 10) port i s r m u e).2.1 h1 h2⟩
      | succ t' =>
        have h2 : i + 1#64 ≠ 8#64 := by bv_omega
        rw [show k = (k - 7) + 7 by omega, (port_slot_iter (k - 7) port i s r m u e).2.2 h1 h2]
        exact ih (i + 1#64) (k - 7) (by bv_omega) (by bv_omega) (by omega)

theorem port_slot_head (k : Nat) (port : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    run Words.«port-slot».code (k + 3) 0 ⟨port :: s, r, m, u, e⟩ =
      run Words.«port-slot».code k 3 ⟨port :: s, 0#64 :: 8#64 :: r, m, u, e⟩ := by
  rw [show k + 3 = k + 1 + 1 + 1 by omega]
  simp [forth]

/-- **`port-slot` ends in at most 8 rounds** (70 fuel steps) for any `port`. -/
theorem port_slot_ends (port : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ v, Words.«port-slot» ⟨port :: s, r, m, u, e⟩ = .ok ⟨v :: s, r, m, u, e⟩ := by
  obtain ⟨v, hv⟩ := port_slot_loop port s r m u e 8 0#64 67 (by decide) rfl (by omega)
  refine ⟨v, loopThread_eq _ _ 70 _ ?_ (by simp [outOfFuel])⟩
  rw [show (70 : Nat) = 67 + 3 by omega, port_slot_head]
  exact hv

/-! ## 3. `udp-slot-of`: at most 16 rounds (`#udp-ports`) -/

set_option maxHeartbeats 4000000 in
theorem udp_slot_iter (k : Nat) (port i : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    (port = rd m (i * 16#64 + Words.«udp-ports».val) 8 →
      run Words.«udp-slot-of».code (k + 11) 3 ⟨port :: s, i :: 16#64 :: r, m, u, e⟩ =
        .ok ⟨(i * 16#64 + Words.«udp-ports».val) :: s, r, m, u, e⟩) ∧
    (port ≠ rd m (i * 16#64 + Words.«udp-ports».val) 8 → i + 1#64 = 16#64 →
      run Words.«udp-slot-of».code (k + 10) 3 ⟨port :: s, i :: 16#64 :: r, m, u, e⟩ =
        .ok ⟨0#64 :: s, r, m, u, e⟩) ∧
    (port ≠ rd m (i * 16#64 + Words.«udp-ports».val) 8 → i + 1#64 ≠ 16#64 →
      run Words.«udp-slot-of».code (k + 7) 3 ⟨port :: s, i :: 16#64 :: r, m, u, e⟩ =
        run Words.«udp-slot-of».code k 3 ⟨port :: s, (i + 1#64) :: 16#64 :: r, m, u, e⟩) := by
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [show k + 11 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [forth, h1]
  · rw [show k + 10 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [forth, h1, h2]
  · rw [show k + 7 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [forth, h1, h2]

theorem udp_slot_loop (port : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∀ n (i : Cell) (k : Nat), i.toNat < 16 → i.toNat + n = 16 → 7 * n + 11 ≤ k →
      ∃ v, run Words.«udp-slot-of».code k 3 ⟨port :: s, i :: 16#64 :: r, m, u, e⟩ =
        .ok ⟨v :: s, r, m, u, e⟩ := by
  intro n
  induction n with
  | zero => intro i _ hlt hi _; omega
  | succ t ih =>
    intro i k hlt hi hk
    by_cases h1 : port = rd m (i * 16#64 + Words.«udp-ports».val) 8
    · rw [show k = (k - 11) + 11 by omega]
      exact ⟨_, (udp_slot_iter (k - 11) port i s r m u e).1 h1⟩
    · cases t with
      | zero =>
        have h2 : i + 1#64 = 16#64 := by bv_omega
        rw [show k = (k - 10) + 10 by omega]
        exact ⟨0#64, (udp_slot_iter (k - 10) port i s r m u e).2.1 h1 h2⟩
      | succ t' =>
        have h2 : i + 1#64 ≠ 16#64 := by bv_omega
        rw [show k = (k - 7) + 7 by omega, (udp_slot_iter (k - 7) port i s r m u e).2.2 h1 h2]
        exact ih (i + 1#64) (k - 7) (by bv_omega) (by bv_omega) (by omega)

theorem udp_slot_head (k : Nat) (port : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    run Words.«udp-slot-of».code (k + 3) 0 ⟨port :: s, r, m, u, e⟩ =
      run Words.«udp-slot-of».code k 3 ⟨port :: s, 0#64 :: 16#64 :: r, m, u, e⟩ := by
  rw [show k + 3 = k + 1 + 1 + 1 by omega]
  simp [forth]

/-- **`udp-slot-of` ends in at most 16 rounds** (126 fuel steps) for any `port`. -/
theorem udp_slot_of_ends (port : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ v, Words.«udp-slot-of» ⟨port :: s, r, m, u, e⟩ = .ok ⟨v :: s, r, m, u, e⟩ := by
  obtain ⟨v, hv⟩ := udp_slot_loop port s r m u e 16 0#64 123 (by decide) rfl (by omega)
  refine ⟨v, loopThread_eq _ _ 126 _ ?_ (by simp [outOfFuel])⟩
  rw [show (126 : Nat) = 123 + 3 by omega, udp_slot_head]
  exact hv

/-! ## 4. `sum16`: `u / 2` rounds for any non-negative length `u` -/

set_option maxHeartbeats 4000000 in
theorem sum16_iter (k : Nat) (len addr sum : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ sum', run Words.«sum16».code (k + 14) 0 ⟨len :: addr :: sum :: s, r, m, u, e⟩ =
      if BitVec.slt 1#64 len = true
      then run Words.«sum16».code k 0 ⟨(len - 2#64) :: (addr + 2#64) :: sum' :: s, r, m, u, e⟩
      else if len = 0#64
      then .ok ⟨sum :: s, r, m, u, e⟩
      else .ok ⟨(sum + (rd m addr 1 <<< 8)) :: s, r, m, u, e⟩ := by
  refine ⟨sum + (rd m addr 1 <<< 8 ||| rd m (addr + 1#64) 1), ?_⟩
  rw [show k + 14 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  by_cases h1 : BitVec.slt 1#64 len = true
  · simp [forth, h1]
  · by_cases h0 : len = 0#64 <;> simp [forth, h1, h0]

theorem sum16_loop (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∀ (rounds : Nat) (len addr sum : Cell),
      len.toNat < 2 ^ 63 → len.toNat / 2 ≤ rounds →
      ∃ out, run Words.«sum16».code (14 * (rounds + 1)) 0 ⟨len :: addr :: sum :: s, r, m, u, e⟩ =
        .ok ⟨out :: s, r, m, u, e⟩ := by
  intro rounds
  induction rounds with
  | zero =>
    intro len addr sum hlen hr
    obtain ⟨sum', hstep⟩ := sum16_iter 0 len addr sum s r m u e
    have hnslt : BitVec.slt 1#64 len = false :=
      slt_false_of_le (by decide) hlen (by simp only [BitVec.toNat_ofNat]; omega)
    rw [show 14 * (0 + 1) = 0 + 14 by omega, hstep, hnslt]
    by_cases h0 : len = 0#64 <;> simp [h0]
  | succ t ih =>
    intro len addr sum hlen hr
    obtain ⟨sum', hstep⟩ := sum16_iter (14 * (t + 1)) len addr sum s r m u e
    rw [show 14 * (t + 1 + 1) = 14 * (t + 1) + 14 by omega, hstep]
    by_cases h1 : BitVec.slt 1#64 len = true
    · rw [if_pos h1]
      have hge2 : 2 ≤ len.toNat := by
        have := lt_of_slt_true (by decide) hlen h1
        simp only [BitVec.toNat_ofNat] at this; omega
      have hsub1 : (len - 2#64).toNat < 2 ^ 63 := by bv_omega
      have hsub2 : (len - 2#64).toNat / 2 ≤ t := by
        have : (len - 2#64).toNat = len.toNat - 2 := by bv_omega
        omega
      exact ih (len - 2#64) (addr + 2#64) sum' hsub1 hsub2
    · rw [if_neg h1]
      by_cases h0 : len = 0#64 <;> simp [h0]

/-- **`sum16` ends in `len / 2` rounds** (`14 * (len / 2 + 1)` fuel steps) for
any non-negative `len` (`len < 2^63`). -/
theorem sum16_ends (len addr sum : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hlen : len.toNat < 2 ^ 63) :
    ∃ out, Words.«sum16» ⟨len :: addr :: sum :: s, r, m, u, e⟩ = .ok ⟨out :: s, r, m, u, e⟩ := by
  obtain ⟨out, hout⟩ := sum16_loop s r m u e (len.toNat / 2) len addr sum hlen (Nat.le_refl _)
  exact ⟨out, loopThread_eq _ _ _ _ hout (by simp [outOfFuel])⟩

/-! ## 5. `enqueue`: walks an acyclic listener queue (`c.next` at offset 168) -/

def QChain (m : Mem) (a : Cell) : List Cell → Prop
  | [] => rd m a 8 = 0
  | x :: xs => rd m a 8 = x ∧ x ≠ 0 ∧ QChain m (x + Words.«c.next».off) xs

set_option maxHeartbeats 4000000 in
/-- `enqueue`'s walk (pc 8..13) over an acyclic queue `QChain m a xs`: takes
6 steps per queued connection, then 3 steps to reach pc 14 (`!`). -/
theorem enqueue_loop (c l : Cell) (s r : List Cell) (u : Cell) (e : Nat) :
    ∀ (xs : List Cell) (a : Cell) (m : Mem) (k : Nat), QChain m a xs →
      ∃ a', run Words.«enqueue».code (k + 6 * xs.length + 3) 8 ⟨a :: c :: s, l :: r, m, u, e⟩ =
        run Words.«enqueue».code k 14 ⟨a' :: c :: s, l :: r, m, u, e⟩ := by
  intro xs
  induction xs with
  | nil =>
    intro a m k h
    simp only [QChain] at h
    refine ⟨a, ?_⟩
    simp only [List.length_nil]
    rw [show k + 6 * 0 + 3 = k + 1 + 1 + 1 by omega]
    simp [forth, h]
  | cons x xs ih =>
    intro a m k h
    obtain ⟨hx, hx0, hrest⟩ := h
    obtain ⟨a', ha'⟩ := ih (x + Words.«c.next».off) m k hrest
    refine ⟨a', ?_⟩
    simp only [List.length_cons]
    rw [show k + 6 * (xs.length + 1) + 3 = (k + 6 * xs.length + 3) + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    have hx0' : ¬ x = 0#64 := hx0
    simpa [forth, hx, hx0'] using ha'

/-! ## 6. `last-task`: walks a finite task ring back to `main-task` -/

abbrev mainTask : Cell := kernelAddr "main-task"

def TaskRing (m : Mem) (cur : Cell) : List Cell → Prop
  | [] => rd m (cur + Words.«task-link».off) 8 = mainTask
  | nxt :: rest => rd m (cur + Words.«task-link».off) 8 = nxt ∧ nxt ≠ mainTask ∧ TaskRing m nxt rest

set_option maxHeartbeats 4000000 in
theorem last_task_iter (k : Nat) (cur : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    let nxt := rd m (cur + Words.«task-link».off) 8
    run Words.«last-task».code (k + 9) 1 ⟨cur :: s, r, m, u, e⟩ =
      if nxt = mainTask
      then .ok ⟨cur :: s, r, m, u, e⟩
      else run Words.«last-task».code k 1 ⟨nxt :: s, r, m, u, e⟩ := by
  intro nxt
  have hoff : u + 56#64 - u = 56#64 := by bv_omega
  rw [show k + 9 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  by_cases h : nxt = mainTask
  · have h' : rd m (cur + 56#64) 8 = kernelAddr "main-task" := h
    simp [forth, mainTask, nxt, hoff, h, h']
  · have h' : ¬ rd m (cur + 56#64) 8 = kernelAddr "main-task" := h
    simp [forth, mainTask, nxt, hoff, h, h']

theorem last_task_loop (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∀ (xs : List Cell) (cur : Cell), TaskRing m cur xs →
      ∃ res, run Words.«last-task».code (9 * (xs.length + 1)) 1 ⟨cur :: s, r, m, u, e⟩ =
        .ok ⟨res :: s, r, m, u, e⟩ := by
  intro xs
  induction xs with
  | nil =>
    intro cur h
    simp only [TaskRing] at h
    refine ⟨cur, ?_⟩
    simp only [List.length_nil]
    rw [show 9 * (0 + 1) = 0 + 9 by omega, last_task_iter, if_pos h]
  | cons nxt rest ih =>
    intro cur h
    obtain ⟨hnxt, hne, hrest⟩ := h
    obtain ⟨res, hres⟩ := ih nxt hrest
    refine ⟨res, ?_⟩
    simp only [List.length_cons]
    rw [show 9 * (rest.length + 1 + 1) = 9 * (rest.length + 1) + 9 by omega, last_task_iter, hnxt, if_neg hne]
    exact hres

theorem last_task_head (k : Nat) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    run Words.«last-task».code (k + 1) 0 ⟨s, r, m, u, e⟩ =
      run Words.«last-task».code k 1 ⟨mainTask :: s, r, m, u, e⟩ := by
  simp [forth, mainTask]

/-- **`last-task` ends in `T.length` rounds** for any finite task ring `T`. -/
theorem last_task_ends (T : List Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (h : TaskRing m mainTask T) :
    ∃ res, Words.«last-task» ⟨s, r, m, u, e⟩ = .ok ⟨res :: s, r, m, u, e⟩ := by
  obtain ⟨res, hres⟩ := last_task_loop s r m u e T mainTask h
  refine ⟨res, loopThread_eq _ _ (9 * (T.length + 1) + 1) _ ?_ (by simp [outOfFuel])⟩
  rw [last_task_head]
  exact hres

/-! ## 7. `cstr>u`: one round per byte before the NUL terminator -/

def CStr (m : Mem) (a : Cell) : Nat → Prop
  | 0 => rd m a 1 = 0#64
  | n + 1 => rd m a 1 ≠ 0#64 ∧ CStr m (a + 1#64) n

set_option maxHeartbeats 4000000 in
theorem cstr_iter (k : Nat) (a acc : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    run Words.«cstr>u».code (k + 13) 2 ⟨a :: acc :: s, r, m, u, e⟩ =
      if rd m a 1 = 0#64
      then .ok ⟨acc :: s, r, m, u, e⟩
      else run Words.«cstr>u».code k 2 ⟨(a + 1#64) :: (rd m a 1 - 48#64 + acc * 10#64) :: s, r, m, u, e⟩ := by
  rw [show k + 13 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  by_cases h : rd m a 1 = 0#64 <;> simp [forth, h]

theorem cstr_loop (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∀ (n : Nat) (a acc : Cell), CStr m a n →
      ∃ out, run Words.«cstr>u».code (13 * (n + 1)) 2 ⟨a :: acc :: s, r, m, u, e⟩ =
        .ok ⟨out :: s, r, m, u, e⟩ := by
  intro n
  induction n with
  | zero =>
    intro a acc h
    simp only [CStr] at h
    refine ⟨acc, ?_⟩
    rw [show 13 * (0 + 1) = 0 + 13 by omega, cstr_iter, if_pos h]
  | succ t ih =>
    intro a acc h
    obtain ⟨hne, hrest⟩ := h
    obtain ⟨out, hout⟩ := ih (a + 1#64) (rd m a 1 - 48#64 + acc * 10#64) hrest
    refine ⟨out, ?_⟩
    rw [show 13 * (t + 1 + 1) = 13 * (t + 1) + 13 by omega, cstr_iter, if_neg hne]
    exact hout

theorem cstr_head (k : Nat) (a : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    run Words.«cstr>u».code (k + 2) 0 ⟨a :: s, r, m, u, e⟩ =
      run Words.«cstr>u».code k 2 ⟨a :: 0#64 :: s, r, m, u, e⟩ := by
  rw [show k + 2 = k + 1 + 1 by omega]
  simp [forth]

/-- **`cstr>u` ends in `n` rounds** (`13 * (n + 1) + 2` fuel steps) for any
NUL-terminated string of length `n`. -/
theorem cstr_to_u_ends (n : Nat) (a : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (h : CStr m a n) :
    ∃ out, Words.«cstr>u» ⟨a :: s, r, m, u, e⟩ = .ok ⟨out :: s, r, m, u, e⟩ := by
  obtain ⟨out, hout⟩ := cstr_loop s r m u e n a 0#64 h
  refine ⟨out, loopThread_eq _ _ (13 * (n + 1) + 2) _ ?_ (by simp [outOfFuel])⟩
  rw [cstr_head]
  exact hout

/-! ## 8. `options-mss`: advances `p` by at least 1 each round (at most `hlen - 20 ≤ 40`) -/

set_option maxHeartbeats 4000000 in
theorem options_mss_step (p endA : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (k : Nat) (hk : 55 ≤ k) :
    (∃ m', run Words.«options-mss».code k 8 ⟨p :: endA :: s, r, m, u, e⟩ = .ok ⟨s, r, m', u, e⟩) ∨
    (BitVec.slt p endA = true ∧
      ∃ j p' m', j ≤ 55 ∧ 1 ≤ (p' - p).toNat ∧ (p' - p).toNat ≤ 255 ∧
        run Words.«options-mss».code k 8 ⟨p :: endA :: s, r, m, u, e⟩ =
          run Words.«options-mss».code (k - j) 8 ⟨p' :: endA :: s, r, m', u, e⟩) := by
  by_cases hlt : BitVec.slt p endA = false
  · left
    refine ⟨m, ?_⟩
    rw [show k = (k - 5) + 1 + 1 + 1 + 1 + 1 by omega]
    simp [forth, hlt]
  · have hlt' : BitVec.slt p endA = true := by revert hlt; cases BitVec.slt p endA <;> simp
    by_cases h0 : rd m p 1 = 0#64
    · left
      refine ⟨m, ?_⟩
      rw [show k = (k - 11) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      simp [forth, hlt', h0]
    · by_cases h1 : rd m p 1 = 1#64
      · right
        refine ⟨hlt', 14, p + 1#64, m, by omega, by bv_omega, by bv_omega, ?_⟩
        rw [show k = (k - 14) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
        simp [forth, hlt', h0, h1]
      · by_cases hlen : BitVec.slt (p + 1#64) endA = false
        · left
          refine ⟨m, ?_⟩
          rw [show k = (k - 20) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
            1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
          simp [forth, hlt', h0, h1, hlen]
        · have hlen' : BitVec.slt (p + 1#64) endA = true := by
            revert hlen; cases BitVec.slt (p + 1#64) endA <;> simp
          right
          let b := rd m (p + 1#64) 1
          let step : Cell := if BitVec.slt b 1#64 = true then 1#64 else b
          have hstep : 1 ≤ step.toNat ∧ step.toNat ≤ 255 := by
            have hb : b.toNat < 256 := by
              simp only [b, rd_one, BitVec.toNat_setWidth]
              have := (m (p + 1#64)).isLt; omega
            simp only [step]
            split
            · decide
            · rename_i hnb
              have hnb' : BitVec.slt b 1#64 = false := by revert hnb; cases BitVec.slt b 1#64 <;> simp
              have hge : 1 ≤ b.toNat := by
                have := le_of_slt_false (a := b) (b := 1#64) (by omega) (by decide) hnb'
                simp only [BitVec.toNat_ofNat] at this; omega
              omega
          by_cases hopt : rd m p 1 = 2#64 ∧ rd m (p + 1#64) 1 = 4#64 ∧
              BitVec.slt endA (p + 4#64) = false
          · obtain ⟨ha, hb, hc⟩ := hopt
            let m' := wr m Words.«i-mss».val 8 (rd m (p + 2#64) 1 <<< 8 ||| rd m (p + 2#64 + 1#64) 1)
            let b' := rd m' (p + 1#64) 1
            let step' : Cell := if BitVec.slt b' 1#64 = true then 1#64 else b'
            have hstep' : 1 ≤ step'.toNat ∧ step'.toNat ≤ 255 := by
              have hb' : b'.toNat < 256 := by
                simp only [b', rd_one, BitVec.toNat_setWidth]
                have := (m' (p + 1#64)).isLt; omega
              simp only [step']
              split
              · decide
              · rename_i hnb
                have hnb' : BitVec.slt b' 1#64 = false := by revert hnb; cases BitVec.slt b' 1#64 <;> simp
                have hge : 1 ≤ b'.toNat := by
                  have := le_of_slt_false (a := b') (b := 1#64) (by omega) (by decide) hnb'
                  simp only [BitVec.toNat_ofNat] at this; omega
                omega
            refine ⟨hlt', 50, p + step', m', by omega, by bv_omega, by bv_omega, ?_⟩
            rw [show k = (k - 50) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
              1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
              1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
              1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
              1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
            by_cases hd' : BitVec.slt b' 1#64 = true <;>
            simp [forth, hlt', h0, h1, hlen', ha, hb, hc, m', step', b', hd']
          · refine ⟨hlt', 44, p + step, m, by omega, by bv_omega, by bv_omega, ?_⟩
            rw [show k = (k - 44) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
              1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
              1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
              1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
              1 + 1 + 1 + 1 by omega]
            by_cases ha : rd m p 1 = 2#64 <;>
            by_cases hb : rd m (p + 1#64) 1 = 4#64 <;>
            by_cases hc : BitVec.slt endA (p + 4#64) = false <;>
            by_cases hd : BitVec.slt b 1#64 = true <;>
            simp_all [forth, step, b]

/-- By induction on `d = endA.toNat - p.toNat`, `options-mss`'s loop ends in at
most `d + 1` rounds (at most `55 * (d + 1)` fuel steps), whenever the header
does not straddle the signed wrap boundary (`endA + 256 < 2^63`). -/
theorem options_mss_loop (s r : List Cell) (u : Cell) (e : Nat) :
    ∀ (d : Nat) (p endA : Cell) (m : Mem) (k : Nat),
      p.toNat ≤ endA.toNat → endA.toNat - p.toNat ≤ d → endA.toNat + 256 < 2 ^ 63 →
      55 * (d + 1) ≤ k →
      ∃ m', run Words.«options-mss».code k 8 ⟨p :: endA :: s, r, m, u, e⟩ = .ok ⟨s, r, m', u, e⟩ := by
  intro d
  induction d with
  | zero =>
    intro p endA m k hle hd hend hk
    have hpe : p = endA := BitVec.eq_of_toNat_eq (by omega)
    subst hpe
    have hnslt : BitVec.slt p p = false := by bv_decide
    refine ⟨m, ?_⟩
    rw [show k = (k - 5) + 1 + 1 + 1 + 1 + 1 by omega]
    simp [forth, hnslt]
  | succ t ih =>
    intro p endA m k hle hd hend hk
    rcases options_mss_step p endA s r m u e k (by omega) with ⟨m', hm'⟩ | ⟨hlt, j, p', m', hj, h1, h2, hrun⟩
    · exact ⟨m', hm'⟩
    · have hp' : p'.toNat = p.toNat + (p' - p).toNat := by bv_omega
      by_cases hlt' : BitVec.slt p' endA = false
      · refine ⟨m', ?_⟩
        rw [hrun, show k - j = (k - j - 5) + 1 + 1 + 1 + 1 + 1 by omega]
        simp [forth, hlt']
      · have hlt'' : BitVec.slt p' endA = true := by revert hlt'; cases BitVec.slt p' endA <;> simp
        have hltNat : p'.toNat < endA.toNat := lt_of_slt_true (by omega) (by omega) hlt''
        obtain ⟨m'', hm''⟩ := ih p' endA m' (k - j) (by omega) (by omega) hend (by omega)
        exact ⟨m'', by rw [hrun]; exact hm''⟩

theorem options_mss_head (k : Nat) (seg hlen : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    run Words.«options-mss».code (k + 8) 0 ⟨hlen :: seg :: s, r, m, u, e⟩ =
      run Words.«options-mss».code k 8
        ⟨(seg + 20#64) :: (hlen + seg) :: s, r, wr m Words.«i-mss».val 8 536#64, u, e⟩ := by
  rw [show k + 8 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp [forth]

/-- **`options-mss` ends in at most `hlen - 20` rounds** (at most 40 rounds for
any TCP header `20 ≤ hlen ≤ 60` below `2^63 - 256`). -/
theorem options_mss_ends (seg hlen : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hlo : 20 ≤ hlen.toNat) (hhi : hlen.toNat ≤ 60) (hseg : seg.toNat + 320 < 2 ^ 63) :
    ∃ m', Words.«options-mss» ⟨hlen :: seg :: s, r, m, u, e⟩ = .ok ⟨s, r, m', u, e⟩ := by
  let m1 := wr m Words.«i-mss».val 8 536#64
  have hp : (seg + 20#64).toNat = seg.toNat + 20 := by bv_omega
  have he : (hlen + seg).toNat = hlen.toNat + seg.toNat := by bv_omega
  obtain ⟨m', hm'⟩ := options_mss_loop s r u e 40 (seg + 20#64) (hlen + seg) m1 (55 * 41)
    (by omega) (by omega) (by omega) (Nat.le_refl _)
  refine ⟨m', loopThread_eq _ _ (55 * 41 + 8) _ ?_ (by simp [outOfFuel])⟩
  rw [options_mss_head]
  exact hm'

/-! ## 9. `(segment-out)`: guard rejects `o-len > 1460`, loop runs `o-len` rounds -/

set_option maxHeartbeats 4000000 in
/-- At pc 96 of `(segment-out)`, `o-len` is checked against `our-mss` (1460):
if `o-len > 1460`, it throws `-24` immediately; otherwise `o-len ≤ 1460` enters
the `?do` loop (pc 106..119). -/
theorem segment_out_guard (k : Nat) (hlen : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    let olen := rd m Words.«o-len».val 8
    run Words.«(segment-out)».code (k + 8) 96 ⟨hlen :: s, r, m, u, e⟩ =
      if BitVec.ult 1460#64 olen = true
      then .error ⟨.throw 18446744073709551592#64, m, e⟩
      else if olen = 0#64
      then run Words.«(segment-out)».code k 120 ⟨hlen :: s, r, m, u, e⟩
      else run Words.«(segment-out)».code k 106 ⟨hlen :: s, 0#64 :: olen :: r, m, u, e⟩ := by
  intro olen
  rw [show k + 8 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [Words.«(segment-out)».code]
  generalize Words.«sum16» = S16
  generalize Words.«fold» = FD
  generalize Words.«ip-send» = IPS
  by_cases h1 : BitVec.ult 1460#64 olen = true
  · simp [forth, olen, h1]
  · by_cases h0 : olen = 0#64 <;> simp [forth, olen, h1, h0]

theorem tx_fetch_ok (k conn : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ c, Words.«tx@» ⟨k :: conn :: s, r, m, u, e⟩ = .ok ⟨c :: s, r, m, u, e⟩ := ⟨_, rfl⟩

theorem tx_cstore_ok (off c : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ m', Words.«tx-c!» ⟨off :: c :: s, r, m, u, e⟩ = .ok ⟨s, r, m', u, e⟩ := ⟨_, rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- One iteration of `(segment-out)`'s byte-copy loop (pc 106..119): 14 steps. -/
theorem segment_out_iter (k : Nat) (hlen i lim : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ m', run Words.«(segment-out)».code (k + 14) 106 ⟨hlen :: s, i :: lim :: r, m, u, e⟩ =
      if i + 1#64 = lim
      then run Words.«(segment-out)».code k 120 ⟨hlen :: s, r, m', u, e⟩
      else run Words.«(segment-out)».code k 106 ⟨hlen :: s, (i + 1#64) :: lim :: r, m', u, e⟩ := by
  obtain ⟨c, hc⟩ := tx_fetch_ok (rd m Words.«o-pos».val 8 + i) (rd m Words.«o-conn».val 8)
    (hlen :: s) (i :: lim :: r) m u e
  obtain ⟨m', hm'⟩ := tx_cstore_ok (hlen + 34#64 + i) c (hlen :: s) (i :: lim :: r) m u e
  refine ⟨m', ?_⟩
  rw [show k + 14 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [Words.«(segment-out)».code]
  generalize Words.«sum16» = S16
  generalize Words.«fold» = FD
  generalize Words.«ip-send» = IPS
  generalize Words.«tx@» = TXG at hc ⊢
  generalize Words.«tx-c!» = TXS at hm' ⊢
  simp [forth, hc, hm']

/-- By induction on `steps`, `(segment-out)`'s copy loop finishes in `14 * steps`
steps (at most `14 * 1460` after `segment_out_guard`). -/
theorem segment_out_loop_ends (steps : Nat) (hlen : Cell) (s r : List Cell) (u : Cell) (e : Nat) :
    ∀ (k : Nat) (i lim : Cell) (m : Mem), (lim - i).toNat = steps →
      ∃ m', run Words.«(segment-out)».code (k + 14 * steps) 106 ⟨hlen :: s, i :: lim :: r, m, u, e⟩ =
        if steps = 0 then run Words.«(segment-out)».code k 106 ⟨hlen :: s, i :: lim :: r, m', u, e⟩
        else run Words.«(segment-out)».code k 120 ⟨hlen :: s, r, m', u, e⟩ := by
  induction steps with
  | zero => intro k i lim m _; exact ⟨m, by simp⟩
  | succ t ih =>
    intro k i lim m hlim
    obtain ⟨m1, hstep⟩ := segment_out_iter (k + 14 * t) hlen i lim s r m u e
    rw [show k + 14 * (t + 1) = k + 14 * t + 14 by omega, hstep]
    cases t with
    | zero =>
      have heq : i + 1#64 = lim := by bv_omega
      rw [if_pos heq]; exact ⟨m1, by simp⟩
    | succ t' =>
      have hne : i + 1#64 ≠ lim := by bv_omega
      rw [if_neg hne]
      obtain ⟨m2, hm2⟩ := ih k (i + 1#64) lim m1 (by bv_omega)
      exact ⟨m2, by simpa using hm2⟩

/-! ## 10. `siphash`: `u / 8` word rounds + `u % 8` tail rounds -/

set_option maxHeartbeats 4000000 in
/-- One round of `siphash`'s word loop (pc 22..32): drops `len` by 8 in 11 steps. -/
theorem siphash_word_iter (k : Nat) (len addr b0 : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hsw : ∀ w m0, ∃ m1, Words.«sip-word» ⟨w :: len :: addr :: s, b0 :: r, m0, u, e⟩ =
      .ok ⟨len :: addr :: s, b0 :: r, m1, u, e⟩) :
    ∃ m', run Words.«siphash».code (k + 11) 22 ⟨len :: addr :: s, b0 :: r, m, u, e⟩ =
      if BitVec.slt len 8#64 = false
      then run Words.«siphash».code k 22 ⟨(len - 8#64) :: (addr + 8#64) :: s, b0 :: r, m', u, e⟩
      else run Words.«siphash».code (k + 6) 33 ⟨len :: addr :: s, b0 :: r, m, u, e⟩ := by
  by_cases h : BitVec.slt len 8#64 = false
  · obtain ⟨m1, hm1⟩ := hsw (rd m addr 8) m
    refine ⟨m1, ?_⟩
    rw [show k + 11 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp only [Words.«siphash».code]
    generalize Words.«sip-word» = SW at hm1 ⊢
    generalize Words.«sipround» = SR
    simp [forth, h, hm1]
  · refine ⟨m, ?_⟩
    rw [show k + 11 = (k + 6) + 1 + 1 + 1 + 1 + 1 by omega]
    simp only [Words.«siphash».code]
    generalize Words.«sip-word» = SW
    generalize Words.«sipround» = SR
    simp [forth, h]

theorem siphash_word_loop (b0 : Cell) (s r : List Cell) (u : Cell) (e : Nat)
    (hsw : ∀ len addr w m0, ∃ m1, Words.«sip-word» ⟨w :: len :: addr :: s, b0 :: r, m0, u, e⟩ =
      .ok ⟨len :: addr :: s, b0 :: r, m1, u, e⟩) :
    ∀ (rounds : Nat) (len addr : Cell) (m : Mem) (k : Nat),
      len.toNat < 2 ^ 63 → len.toNat / 8 ≤ rounds →
      ∃ len' addr' m' k', len'.toNat < 8 ∧ k ≤ k' ∧
        run Words.«siphash».code (11 * (rounds + 1) + k) 22 ⟨len :: addr :: s, b0 :: r, m, u, e⟩ =
          run Words.«siphash».code k' 33 ⟨len' :: addr' :: s, b0 :: r, m', u, e⟩ := by
  intro rounds
  induction rounds with
  | zero =>
    intro len addr m k hlen hr
    have hlt : BitVec.slt len 8#64 = true :=
      slt_true_of_lt hlen (by decide) (by simp only [BitVec.toNat_ofNat]; omega)
    obtain ⟨_, hstep⟩ := siphash_word_iter k len addr b0 s r m u e (hsw len addr)
    rw [show 11 * (0 + 1) + k = k + 11 by omega, hstep, hlt]
    exact ⟨len, addr, m, k + 6, by omega, by omega, by simp⟩
  | succ t ih =>
    intro len addr m k hlen hr
    obtain ⟨m1, hstep⟩ := siphash_word_iter (11 * (t + 1) + k) len addr b0 s r m u e (hsw len addr)
    rw [show 11 * (t + 1 + 1) + k = (11 * (t + 1) + k) + 11 by omega, hstep]
    by_cases h : BitVec.slt len 8#64 = false
    · rw [if_pos h]
      have hge8 : 8 ≤ len.toNat := by
        have := le_of_slt_false hlen (by decide) h
        simp only [BitVec.toNat_ofNat] at this; omega
      have hsub1 : (len - 8#64).toNat < 2 ^ 63 := by bv_omega
      have hsub2 : (len - 8#64).toNat / 8 ≤ t := by
        have : (len - 8#64).toNat = len.toNat - 8 := by bv_omega
        omega
      exact ih (len - 8#64) (addr + 8#64) m1 k hsub1 hsub2
    · rw [if_neg h]
      have hlt : len.toNat < 8 := by
        have h' : BitVec.slt len 8#64 = true := by revert h; cases BitVec.slt len 8#64 <;> simp
        have := lt_of_slt_true hlen (by decide) h'
        simp only [BitVec.toNat_ofNat] at this; omega
      exact ⟨len, addr, m, 11 * (t + 1) + k + 6, hlt, by omega, rfl⟩

set_option maxHeartbeats 4000000 in
/-- One round of `siphash`'s tail loop (pc 37..48): 12 steps. -/
theorem siphash_tail_iter (k : Nat) (addr acc i lim : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ acc', run Words.«siphash».code (k + 12) 37 ⟨addr :: acc :: s, i :: lim :: r, m, u, e⟩ =
      if i + 1#64 = lim
      then run Words.«siphash».code k 49 ⟨addr :: acc' :: s, r, m, u, e⟩
      else run Words.«siphash».code k 37 ⟨addr :: acc' :: s, (i + 1#64) :: lim :: r, m, u, e⟩ := by
  rw [show k + 12 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [Words.«siphash».code]
  generalize Words.«sip-word» = SW
  generalize Words.«sipround» = SR
  simp [forth]
  exact ⟨_, rfl⟩

theorem siphash_tail_loop (addr : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∀ (steps : Nat) (k : Nat) (acc i lim : Cell), (lim - i).toNat = steps → 1 ≤ steps →
      ∃ acc', run Words.«siphash».code (k + 12 * steps) 37 ⟨addr :: acc :: s, i :: lim :: r, m, u, e⟩ =
        run Words.«siphash».code k 49 ⟨addr :: acc' :: s, r, m, u, e⟩ := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ h1; omega
  | succ t ih =>
    intro k acc i lim hlim _
    obtain ⟨acc1, hstep⟩ := siphash_tail_iter (k + 12 * t) addr acc i lim s r m u e
    rw [show k + 12 * (t + 1) = k + 12 * t + 12 by omega, hstep]
    cases t with
    | zero =>
      have heq : i + 1#64 = lim := by bv_omega
      rw [if_pos heq]; exact ⟨acc1, rfl⟩
    | succ t' =>
      have hne : i + 1#64 ≠ lim := by bv_omega
      rw [if_neg hne]
      exact ih k acc1 (i + 1#64) lim (by bv_omega) (by omega)

end OS4.LoopBounds
