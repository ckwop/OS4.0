import OS4.Words.Core
import OS4.Words.Tasks
import OS4.Semaphores
import OS4.Loops
import OS4.Memory

/-!
# Multi-task cooperative concurrency, mutual exclusion, and watchdog windows (V6)

Part of milestone V6 (`docs/verification.md`). Everything here proves properties
directly about the **compiled** Forth dictionary words (`Words.«get».code`,
`Words.«release».code`, `Words.«locked».code`, `Words.«release-all»`,
`Words.«claim».code`, `Words.«unclaim».code`, `Words.«retire».code`,
`Words.«spawn».code`) under arbitrary cooperative interleavings of `N` tasks.

1. **Exact compiled-code step lemmas** showing which paths execute atomically
   (zero `Prim.pause` instructions) and where the exact cooperative yield points
   (`Prim.pause`) sit in `get`, `release`, `claim`, `unclaim`, `retire`, `spawn`.
2. **Multi-task semaphore mutual exclusion (`SemSys`, `SemInv`,
   `sem_mutual_exclusion`):** across arbitrary interleavings of any number of
   tasks — including re-entrant `get`/`release`, pauses inside critical sections,
   and `release-all` cleanup when another task crashes — no two distinct tasks
   can ever hold the same semaphore simultaneously, and another task's
   `release-all` never disturbs a held semaphore.
3. **Multi-task dictionary claim mutual exclusion (`DictSys`, `DictInv`,
   `dict_mutual_exclusion`):** no two distinct tasks can simultaneously own
   `dict-owner` via `claim`/`unclaim`.
4. **Watchdog preemption window bug (`watchdog_mid_get_corrupts_sem`,
   `watchdog_after_get_before_catch_leaks`):** proves on the compiled code that
   a watchdog throw (`-262`) inside `get` (at PC 18, between storing `holder`
   and storing `count`) or inside `locked` (at PC 3, after `get` and before
   `catchM`) bypasses `locked`'s `release`; when an enclosing inner `catch`
   (e.g. `net-loop`, `open-file`/`read-file`, `record@`) swallows `-262` instead
   of letting it reach `retire`/`restarting`/`reset`, the semaphore is leaked
   permanently.
5. **Task pool (`free-tasks`) atomic transitions:** `retire` pushes a pooled
   task onto `free-tasks` without pausing before `stop`, and `spawn` pops the
   head of `free-tasks` without pausing before `start-with`.
-/

namespace OS4.MultiTask
open OS4

/-! ## 1. Exact compiled-code step & yield-point lemmas -/

/-- Re-entrant `get`: when this task already holds semaphore `a`, `Words.«get».code`
increments `count` at `a + 8` and exits in 10 steps with **no `pause`**. -/
theorem get_reentrant (a : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hheld : rd m a 8 = u) :
    run Words.«get».code 10 0 ⟨a :: s, r, m, u, e⟩ =
      .ok ⟨s, r, wr m (a + 8) 8 (rd m (a + 8) 8 + 1), u, e⟩ := by
  simp [forth, hheld]

/-- Entering `get`'s wait loop: when `holder ≠ u`, `Words.«get».code` steps from PC 0
to PC 10 in 5 steps with **no `pause`** and leaves stack and memory unchanged. -/
theorem get_enter_wait (a : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hne : rd m a 8 ≠ u) :
    ∀ k, run Words.«get».code (k + 5) 0 ⟨a :: s, r, m, u, e⟩ =
      run Words.«get».code k 10 ⟨a :: s, r, m, u, e⟩ := by
  intro k
  simp [forth, hne]

/-- Wait-loop yield point: at PC 10 of `Words.«get».code`, when `holder ≠ 0`,
execution reaches PC 13 (`Prim.pause`) in 3 steps without modifying memory,
and PC 14 branches back to PC 10. -/
theorem get_wait_to_pause (a : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hbusy : rd m a 8 ≠ 0) :
    Words.«get».code[13]? = some (.call Prim.pause) ∧
    Words.«get».code[14]? = some (.branch 10) ∧
    ∀ k, run Words.«get».code (k + 3) 10 ⟨a :: s, r, m, u, e⟩ =
      run Words.«get».code k 13 ⟨a :: s, r, m, u, e⟩ := by
  have hbusy' : rd m a 8 ≠ 0#64 := hbusy
  refine ⟨rfl, rfl, fun k => ?_⟩
  simp [forth, hbusy']

/-- Atomic acquire from wait loop: at PC 10 of `Words.«get».code`, when `holder = 0`,
execution atomically sets `holder := u` and `count := 1` and exits in 11 steps
with **no `pause`**. -/
theorem get_acquire_from_wait (a : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hfree : rd m a 8 = 0) :
    run Words.«get».code 11 10 ⟨a :: s, r, m, u, e⟩ =
      .ok ⟨s, r, wr (wr m a 8 u) (a + 8) 8 1, u, e⟩ := by
  have hfree' : rd m a 8 = 0#64 := hfree
  simp [forth, hfree']

/-- `release` by a non-holder is a no-op (no `pause`, memory unchanged). -/
theorem release_other_noop (a : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hne : rd m a 8 ≠ u) :
    Words.«release» ⟨a :: s, r, m, u, e⟩ = .ok ⟨s, r, m, u, e⟩ := by
  simp [forth, hne]

/-- `release` by the holder when `count ≠ 1` decrements `count` at `a + 8` and
keeps `holder = u` (no `pause`). -/
theorem release_dec_keep (a : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hheld : rd m a 8 = u) (hgt : rd m (a + 8) 8 ≠ 1) :
    Words.«release» ⟨a :: s, r, m, u, e⟩ =
      .ok ⟨s, r, wr m (a + 8) 8 (rd m (a + 8) 8 - 1), u, e⟩ := by
  have hsub : rd m (a + 8#64) 8 + 18446744073709551615#64 = rd m (a + 8#64) 8 - 1#64 := by
    bv_omega
  have hnz : rd m (a + 8#64) 8 - 1#64 ≠ 0#64 := by
    intro h; apply hgt; bv_omega
  have hrd : rd (wr m (a + 8#64) 8 (rd m (a + 8#64) 8 - 1#64)) (a + 8#64) 8 = rd m (a + 8#64) 8 - 1#64 :=
    rd_wr_same _ _ _
  have hgoal : wr m (a + 8#64) 8 (rd m (a + 8#64) 8 - 1#64) = wr m (a + 8) 8 (rd m (a + 8) 8 - 1) := rfl
  rw [← hgoal]
  set_option simprocs false in
  simp only [forth, hheld, hsub, hrd, hnz, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.length_cons, List.length_nil, ite_true, ite_false, BitVec.ofNat_eq_ofNat]
  all_goals simp [hrd, hnz]

/-- `release` by the holder when `count = 1` sets both `count` and `holder` to `0`
(no `pause`). -/
theorem release_last_free (a : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hheld : rd m a 8 = u) (hcount : rd m (a + 8) 8 = 1) :
    Words.«release» ⟨a :: s, r, m, u, e⟩ =
      .ok ⟨s, r, wr (wr m (a + 8) 8 0) a 8 0, u, e⟩ := by
  have hc : rd m (a + 8#64) 8 + 18446744073709551615#64 = 0#64 := by
    rw [show a + 8#64 = a + 8 from rfl, hcount]; decide
  have h0 : rd (wr m (a + 8#64) 8 0#64) (a + 8#64) 8 = 0#64 := rd_wr_same _ _ _
  set_option simprocs false in
  simp only [forth, hheld, hc, h0, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.length_cons, List.length_nil, ite_true, ite_false, BitVec.ofNat_eq_ofNat]
  all_goals simp [h0]

/-- `Semaphores.clear` on a single semaphore: if `holder = u`, both `holder` and
`count` become `0`; if `holder ≠ u`, both are unchanged. -/
theorem clear_self_eq (u : Cell) (m : Mem) (c : Cell) :
    rd (Semaphores.clear u m c) c 8 = (if rd m c 8 = u then 0 else rd m c 8) ∧
    rd (Semaphores.clear u m c) (c + 8) 8 = (if rd m c 8 = u then 0 else rd m (c + 8) 8) := by
  unfold Semaphores.clear
  split
  · have ⟨h1, h2⟩ := Semaphores.apart c
    exact ⟨by rw [rd_wr_other _ _ _ _ h2 h1, rd_wr_same], rd_wr_same _ _ _⟩
  · exact ⟨rfl, rfl⟩

/-- `Words.«release-all»` (folding `Semaphores.clear u` over a pairwise-apart chain `l`)
clears both `holder` and `count` of `c ∈ l` if `rd m c 8 = u`, and leaves BOTH
`holder` and `count` of `c` completely untouched if `rd m c 8 ≠ u`. -/
theorem foldl_clear_spec (u : Cell) : ∀ (l : List Cell) (m : Mem), l.Pairwise Semaphores.Apart →
    ∀ c ∈ l,
      rd (l.foldl (Semaphores.clear u) m) c 8 = (if rd m c 8 = u then 0 else rd m c 8) ∧
      rd (l.foldl (Semaphores.clear u) m) (c + 8) 8 = (if rd m c 8 = u then 0 else rd m (c + 8) 8)
  | [], _, _, _, hc => by simp at hc
  | d :: l, m, hp, c, hc => by
    rw [List.pairwise_cons] at hp
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · have hrest := Semaphores.foldl_clear_other u c l (Semaphores.clear u m c)
        (fun x hx => ⟨(hp.1 x hx).2, (hp.1 x hx).1⟩)
      rw [hrest.1, hrest.2]
      exact clear_self_eq u m c
    · have hd_c : Semaphores.Apart d c := hp.1 c hc
      have hoth := Semaphores.clear_other u m d c hd_c
      have hih := foldl_clear_spec u l (Semaphores.clear u m d) hp.2 c hc
      rw [hoth.1, hoth.2] at hih
      exact hih

/-- `Words.«release-all»` preserves the semaphore chain structure `Semaphores.Chain`. -/
theorem foldl_clear_chain (u : Cell) : ∀ (l : List Cell) (a : Cell) (m : Mem),
    Semaphores.Chain m a l → l.Pairwise Semaphores.Apart →
    Semaphores.Chain (l.foldl (Semaphores.clear u) m) a l
  | [], _, _, hch, _ => hch
  | c :: l, a, m, ⟨ha, hc, hn⟩, hp => by
    subst ha
    rw [List.pairwise_cons] at hp
    rw [List.foldl_cons]
    have hlink_c : rd (Semaphores.clear u m a) (a + 16) 8 = rd m (a + 16) 8 :=
      Semaphores.clear_link u m a a (Or.inr rfl)
    have hn1 : Semaphores.Chain (Semaphores.clear u m a) (rd m (a + 16) 8) l :=
      Semaphores.chain_congr m _ l _ (fun x hx => Semaphores.clear_link u m a x (Or.inl (hp.1 x hx))) hn
    have hn2 := foldl_clear_chain u l (rd m (a + 16) 8) (Semaphores.clear u m a) hn1 hp.2
    -- Every subsequent clear in `l` leaves `a + 16` untouched because `Apart d a`
    have hlink_rest : ∀ (l' : List Cell) (m' : Mem), (∀ d ∈ l', Semaphores.Apart d a) →
        rd (l'.foldl (Semaphores.clear u) m') (a + 16) 8 = rd m' (a + 16) 8 := by
      intro l'
      induction l' with
      | nil => intro _ _; rfl
      | cons d ds ih =>
        intro m' hds
        rw [List.foldl_cons, ih _ (fun x hx => hds x (by simp [hx]))]
        exact Semaphores.clear_link u m' d a (Or.inl (hds d (by simp)))
    refine ⟨rfl, hc, ?_⟩
    rw [hlink_rest l _ (fun x hx => ⟨(hp.1 x hx).2, (hp.1 x hx).1⟩), hlink_c]
    exact hn2

/-- `claim` wait-loop yield point: when `dict-owner ≠ 0` and `dict-owner ≠ u`,
`Words.«claim».code` reaches PC 7 (`Prim.pause`) in 7 steps without modifying memory,
and PC 8 branches back to PC 0. -/
theorem claim_wait_to_pause (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hne0 : rd m (kernelAddr "dict-owner") 8 ≠ 0)
    (hneu : rd m (kernelAddr "dict-owner") 8 ≠ u) :
    Words.«claim».code[7]? = some (.call Prim.pause) ∧
    Words.«claim».code[8]? = some (.branch 0) ∧
    ∀ k, run Words.«claim».code (k + 7) 0 ⟨s, r, m, u, e⟩ =
      run Words.«claim».code k 7 ⟨s, r, m, u, e⟩ := by
  have hand_all : ∀ x : Cell, x ≠ 0 → (x &&& 18446744073709551615#64) ≠ 0#64 := by bv_decide
  have hand : (rd m (kernelAddr "dict-owner") 8 &&& 18446744073709551615#64) ≠ 0#64 :=
    hand_all _ hne0
  refine ⟨rfl, rfl, fun k => ?_⟩
  simp [forth, hneu, hand]

/-- `claim` atomic acquire: when `dict-owner = 0` or `dict-owner = u`,
`Words.«claim».code` stores `u` into `dict-owner` and exits in 11 steps
with **no `pause`**. -/
theorem claim_acquire (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hfree : rd m (kernelAddr "dict-owner") 8 = 0 ∨ rd m (kernelAddr "dict-owner") 8 = u) :
    run Words.«claim».code 11 0 ⟨s, r, m, u, e⟩ =
      .ok ⟨s, r, wr m (kernelAddr "dict-owner") 8 u, u, e⟩ := by
  rcases hfree with h0 | hu
  · have h0' : rd m (kernelAddr "dict-owner") 8 = 0#64 := h0
    simp [forth, h0']
  · simp [forth, hu]

/-! ## 2. Multi-task cooperative semaphore system & mutual exclusion -/

/-- The semaphore-relevant control state of one task with respect to a semaphore `sem`. -/
inductive SemMode where
  | idle              -- not waiting on `sem`, holds 0 times
  | waiting           -- at PC 10/13 of `Words.«get».code` for `sem`, holds 0 times
  | holding (d : Nat) -- inside `d` nested critical sections on `sem` (`d ≥ 1`)
  deriving DecidableEq

/-- A multi-task configuration for a semaphore `sem` on a chain `l`. -/
structure SemConfig (T : Type) where
  up   : T → Cell          -- each task's user-area pointer (distinct, non-zero)
  mode : T → SemMode       -- each task's control state wrt `sem`
  mem  : Mem               -- shared global memory

/-- Global multi-task semaphore invariant for semaphore `sem` on chain `l`.
Every task has a distinct non-zero `up`, `sem` is on `l`, and the memory cells
`(holder, count)` at `(sem, sem + 8)` agree with the unique holding task (if any). -/
structure SemInv {T : Type} (sem : Cell) (l : List Cell) (cfg : SemConfig T) : Prop where
  up_ne_zero : ∀ t, cfg.up t ≠ 0
  up_inj     : ∀ t1 t2, cfg.up t1 = cfg.up t2 → t1 = t2
  sem_in     : sem ∈ l
  chain      : Semaphores.Chain cfg.mem (rd cfg.mem Words.«semaphores».val 8) l
  apart      : l.Pairwise Semaphores.Apart
  -- No holding task has depth 0
  depth_pos  : ∀ t d, cfg.mode t = .holding d → d > 0 ∧ d < 2^64
  -- If `t` holds `sem` at depth `d`, memory records `holder = up t` and `count = d`
  hold_mem   : ∀ t d, cfg.mode t = .holding d →
                 rd cfg.mem sem 8 = cfg.up t ∧ rd cfg.mem (sem + 8) 8 = BitVec.ofNat 64 d
  -- Conversely, if memory records `holder ≠ 0`, some task is in `.holding d` with `up t = holder`
  mem_hold   : rd cfg.mem sem 8 ≠ 0 →
                 ∃ t d, cfg.mode t = .holding d ∧ cfg.up t = rd cfg.mem sem 8
  -- When free (`holder = 0`), `count = 0`
  free_count : rd cfg.mem sem 8 = 0 → rd cfg.mem (sem + 8) 8 = 0

/-- One cooperative multi-task step on semaphore `sem` by task `t : T`, executing
the compiled Forth code of `get`, `release`, critical-section pauses, or `release-all`. -/
inductive SemStep {T : Type} [DecidableEq T] (sem : Cell) (l : List Cell) :
    SemConfig T → SemConfig T → Prop where
  /-- Task `t` enters `Words.«get».code` when `holder ≠ up t` and reaches the wait loop (PC 10). -/
  | enterGet (cfg : SemConfig T) (t : T) :
      cfg.mode t = .idle →
      rd cfg.mem sem 8 ≠ cfg.up t →
      SemStep sem l cfg { cfg with mode := fun t' => if t' = t then .waiting else cfg.mode t' }
  /-- Task `t` at `Words.«get».code` PC 10 sees `holder ≠ 0`, pauses at PC 13, and yields. -/
  | waitPause (cfg : SemConfig T) (t : T) :
      cfg.mode t = .waiting →
      rd cfg.mem sem 8 ≠ 0 →
      SemStep sem l cfg cfg
  /-- Task `t` at `Words.«get».code` PC 10 sees `holder = 0` and atomically acquires `sem`. -/
  | acquire (cfg : SemConfig T) (t : T) (s r : List Cell) (e : Nat) (m' : Mem) :
      cfg.mode t = .waiting →
      rd cfg.mem sem 8 = 0 →
      run Words.«get».code 11 10 ⟨sem :: s, r, cfg.mem, cfg.up t, e⟩ = .ok ⟨s, r, m', cfg.up t, e⟩ →
      SemStep sem l cfg { cfg with
        mode := fun t' => if t' = t then .holding 1 else cfg.mode t'
        mem := m' }
  /-- Re-entrant `get`: task `t` already holding `sem` at depth `d` calls `Words.«get».code` (PC 0..9). -/
  | reenterGet (cfg : SemConfig T) (t : T) (d : Nat) (s r : List Cell) (e : Nat) (m' : Mem) :
      cfg.mode t = .holding d →
      d + 1 < 2^64 →
      run Words.«get».code 10 0 ⟨sem :: s, r, cfg.mem, cfg.up t, e⟩ = .ok ⟨s, r, m', cfg.up t, e⟩ →
      SemStep sem l cfg { cfg with
        mode := fun t' => if t' = t then .holding (d + 1) else cfg.mode t'
        mem := m' }
  /-- Critical-section work + `pause`: task `t` modifies memory outside the semaphore chain
  (and `semaphores` head) and yields. -/
  | bodyPause (cfg : SemConfig T) (t : T) (d : Nat) (m' : Mem) :
      cfg.mode t = .holding d →
      rd m' sem 8 = rd cfg.mem sem 8 →
      rd m' (sem + 8) 8 = rd cfg.mem (sem + 8) 8 →
      rd m' Words.«semaphores».val 8 = rd cfg.mem Words.«semaphores».val 8 →
      (∀ c ∈ l, rd m' (c + 16) 8 = rd cfg.mem (c + 16) 8) →
      SemStep sem l cfg { cfg with mem := m' }
  /-- Re-entrant `release`: task `t` holding `sem` at depth `d + 2` calls `Words.«release»`. -/
  | releaseDec (cfg : SemConfig T) (t : T) (d : Nat) (s r : List Cell) (e : Nat) (m' : Mem) :
      cfg.mode t = .holding (d + 2) →
      Words.«release» ⟨sem :: s, r, cfg.mem, cfg.up t, e⟩ = .ok ⟨s, r, m', cfg.up t, e⟩ →
      SemStep sem l cfg { cfg with
        mode := fun t' => if t' = t then .holding (d + 1) else cfg.mode t'
        mem := m' }
  /-- Final `release`: task `t` holding `sem` at depth `1` calls `Words.«release»` and frees `sem`. -/
  | releaseLast (cfg : SemConfig T) (t : T) (s r : List Cell) (e : Nat) (m' : Mem) :
      cfg.mode t = .holding 1 →
      Words.«release» ⟨sem :: s, r, cfg.mem, cfg.up t, e⟩ = .ok ⟨s, r, m', cfg.up t, e⟩ →
      SemStep sem l cfg { cfg with
        mode := fun t' => if t' = t then .idle else cfg.mode t'
        mem := m' }
  /-- Cleanup `release-all`: task `t` is stopped (watchdog/error) and runs `Words.«release-all»`. -/
  | releaseAll (cfg : SemConfig T) (t : T) (s r : List Cell) (e : Nat) (m' : Mem) :
      Words.«release-all» ⟨s, r, cfg.mem, cfg.up t, e⟩ = .ok ⟨s, r, m', cfg.up t, e⟩ →
      SemStep sem l cfg { cfg with
        mode := fun t' => if t' = t then .idle else cfg.mode t'
        mem := m' }

/-- Reflexive-transitive closure of `SemStep` (arbitrary cooperative interleavings). -/
inductive SemReach {T : Type} [DecidableEq T] (sem : Cell) (l : List Cell) :
    SemConfig T → SemConfig T → Prop where
  | refl (cfg : SemConfig T) : SemReach sem l cfg cfg
  | step {c1 c2 c3 : SemConfig T} :
      SemStep sem l c1 c2 → SemReach sem l c2 c3 → SemReach sem l c1 c3

private theorem wr_holder_count_chain (sem v1 v2 : Cell) (l : List Cell) (a : Cell) (m : Mem)
    (hsem : sem ∈ l) (hp : l.Pairwise Semaphores.Apart) (hch : Semaphores.Chain m a l) :
    Semaphores.Chain (wr (wr m sem 8 v1) (sem + 8) 8 v2) a l := by
  have hlinks : ∀ c ∈ l, rd (wr (wr m sem 8 v1) (sem + 8) 8 v2) (c + 16) 8 = rd m (c + 16) 8 := by
    intro c hc
    have hsc : Semaphores.Apart sem c ∨ c = sem := by
      clear hch
      induction l with
      | nil => simp at hsem
      | cons x xs ih =>
        rw [List.pairwise_cons] at hp
        rcases List.mem_cons.mp hsem with rfl | hsem'
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inr rfl
          · exact Or.inl (hp.1 c hc')
        · rcases List.mem_cons.mp hc with rfl | hc'
          · have ⟨h1, h2⟩ := hp.1 sem hsem'
            exact Or.inl ⟨h2, h1⟩
          · exact ih hsem' hp.2 hc'
    rcases hsc with ⟨h1, h2⟩ | rfl
    · rw [rd_wr_other _ _ _ _ (by bv_decide) (by bv_decide),
          rd_wr_other _ _ _ _ (by bv_decide) (by bv_decide)]
    · rw [rd_wr_other _ _ _ _ (by bv_decide) (by bv_decide),
          rd_wr_other _ _ _ _ (by bv_decide) (by bv_decide)]
  exact Semaphores.chain_congr m _ l a hlinks hch

private theorem wr_count_chain (sem v : Cell) (l : List Cell) (a : Cell) (m : Mem)
    (hsem : sem ∈ l) (hp : l.Pairwise Semaphores.Apart) (hch : Semaphores.Chain m a l) :
    Semaphores.Chain (wr m (sem + 8) 8 v) a l := by
  have hlinks : ∀ c ∈ l, rd (wr m (sem + 8) 8 v) (c + 16) 8 = rd m (c + 16) 8 := by
    intro c hc
    have hsc : Semaphores.Apart sem c ∨ c = sem := by
      clear hch
      induction l with
      | nil => simp at hsem
      | cons x xs ih =>
        rw [List.pairwise_cons] at hp
        rcases List.mem_cons.mp hsem with rfl | hsem'
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inr rfl
          · exact Or.inl (hp.1 c hc')
        · rcases List.mem_cons.mp hc with rfl | hc'
          · have ⟨h1, h2⟩ := hp.1 sem hsem'
            exact Or.inl ⟨h2, h1⟩
          · exact ih hsem' hp.2 hc'
    rcases hsc with ⟨h1, h2⟩ | rfl
    · exact rd_wr_other _ _ _ _ (by bv_decide) (by bv_decide)
    · exact rd_wr_other _ _ _ _ (by bv_decide) (by bv_decide)
  exact Semaphores.chain_congr m _ l a hlinks hch

private theorem wr_count_holder_chain (sem v1 v2 : Cell) (l : List Cell) (a : Cell) (m : Mem)
    (hsem : sem ∈ l) (hp : l.Pairwise Semaphores.Apart) (hch : Semaphores.Chain m a l) :
    Semaphores.Chain (wr (wr m (sem + 8) 8 v1) sem 8 v2) a l := by
  have hlinks : ∀ c ∈ l, rd (wr (wr m (sem + 8) 8 v1) sem 8 v2) (c + 16) 8 = rd m (c + 16) 8 := by
    intro c hc
    have hsc : Semaphores.Apart sem c ∨ c = sem := by
      clear hch
      induction l with
      | nil => simp at hsem
      | cons x xs ih =>
        rw [List.pairwise_cons] at hp
        rcases List.mem_cons.mp hsem with rfl | hsem'
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inr rfl
          · exact Or.inl (hp.1 c hc')
        · rcases List.mem_cons.mp hc with rfl | hc'
          · have ⟨h1, h2⟩ := hp.1 sem hsem'
            exact Or.inl ⟨h2, h1⟩
          · exact ih hsem' hp.2 hc'
    rcases hsc with ⟨h1, h2⟩ | rfl
    · rw [rd_wr_other _ _ _ _ (by bv_decide) (by bv_decide),
          rd_wr_other _ _ _ _ (by bv_decide) (by bv_decide)]
    · rw [rd_wr_other _ _ _ _ (by bv_decide) (by bv_decide),
          rd_wr_other _ _ _ _ (by bv_decide) (by bv_decide)]
  exact Semaphores.chain_congr m _ l a hlinks hch

/-- The `semaphores` head variable is apart from every semaphore's holder/count cells. -/
def HeadApart (l : List Cell) : Prop :=
  ∀ c ∈ l, 16 ≤ Words.«semaphores».val - c ∧ 8 ≤ c - Words.«semaphores».val

private theorem rd_head_wr_sem {sem : Cell} {l : List Cell} (hha : HeadApart l)
    (hsem : sem ∈ l) (m : Mem) (v : Cell) :
    rd (wr m sem 8 v) Words.«semaphores».val 8 = rd m Words.«semaphores».val 8 ∧
    rd (wr m (sem + 8) 8 v) Words.«semaphores».val 8 = rd m Words.«semaphores».val 8 := by
  have ⟨h1, h2⟩ := hha sem hsem
  exact ⟨rd_wr_other _ _ _ _ (by bv_decide) (by bv_decide),
         rd_wr_other _ _ _ _ (by bv_decide) (by bv_decide)⟩

private theorem rd_head_foldl_clear (u : Cell) {l : List Cell} (hha : HeadApart l) (m : Mem) :
    rd (l.foldl (Semaphores.clear u) m) Words.«semaphores».val 8 = rd m Words.«semaphores».val 8 := by
  have hbyte : ∀ j < 8,
      l.foldl (Semaphores.clear u) m (Words.«semaphores».val + BitVec.ofNat 64 j) =
      m (Words.«semaphores».val + BitVec.ofNat 64 j) := by
    intro j hj
    apply Semaphores.foldl_clear_frame
    intro c hc
    have ⟨h1, h2⟩ := hha c hc
    have hjlt : BitVec.ofNat 64 j < 8#64 := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; exact hj
    bv_decide
  -- `rd` reads 8 consecutive bytes starting at `Words.«semaphores».val`
  have hrd : ∀ k (m1 m2 : Mem) (a : Cell),
      (∀ i < k, m1 (a + BitVec.ofNat 64 i) = m2 (a + BitVec.ofNat 64 i)) →
      rd m1 a k = rd m2 a k := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro m1 m2 a h
      simp only [rd]
      have h0 : m1 a = m2 a := by simpa using h 0 (by omega)
      rw [h0, ih m1 m2 (a + 1)]
      intro i hi
      have heq : a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [heq]
      exact h (i + 1) (by omega)
  exact hrd 8 _ _ _ hbyte

/-- Every cooperative step of any task preserves `SemInv`. -/
theorem semStep_preserves {T : Type} [DecidableEq T] {sem : Cell} {l : List Cell}
    (hha : HeadApart l) {c1 c2 : SemConfig T}
    (hinv : SemInv sem l c1) (hstep : SemStep sem l c1 c2) :
    SemInv sem l c2 := by
  cases hstep with
  | enterGet t hmode hne =>
    refine ⟨hinv.up_ne_zero, hinv.up_inj, hinv.sem_in, hinv.chain, hinv.apart, ?_, ?_, ?_, hinv.free_count⟩
    · intro t' d hm
      by_cases ht : t' = t
      · subst ht; simp at hm
      · simp [ht] at hm; exact hinv.depth_pos t' d hm
    · intro t' d hm
      by_cases ht : t' = t
      · subst ht; simp at hm
      · simp [ht] at hm; exact hinv.hold_mem t' d hm
    · intro hnz
      obtain ⟨t', d, hm, hup⟩ := hinv.mem_hold hnz
      have ht : t' ≠ t := by intro heq; subst heq; rw [hmode] at hm; cases hm
      exact ⟨t', d, by simp [ht, hm], hup⟩
  | waitPause t hmode hbusy => exact hinv
  | acquire t s r e m' hmode hfree hrun =>
    have hget := get_acquire_from_wait sem s r c1.mem (c1.up t) e hfree
    rw [hget] at hrun; cases hrun
    have ⟨h1, h2⟩ := Semaphores.apart sem
    have hhead : rd (wr (wr c1.mem sem 8 (c1.up t)) (sem + 8) 8 1) Words.«semaphores».val 8 =
        rd c1.mem Words.«semaphores».val 8 := by
      rw [(rd_head_wr_sem hha hinv.sem_in _ _).2, (rd_head_wr_sem hha hinv.sem_in _ _).1]
    have hch' : Semaphores.Chain (wr (wr c1.mem sem 8 (c1.up t)) (sem + 8) 8 1)
        (rd (wr (wr c1.mem sem 8 (c1.up t)) (sem + 8) 8 1) Words.«semaphores».val 8) l := by
      rw [hhead]; exact wr_holder_count_chain sem (c1.up t) 1 l _ c1.mem hinv.sem_in hinv.apart hinv.chain
    have hhold_t : rd (wr (wr c1.mem sem 8 (c1.up t)) (sem + 8) 8 1) sem 8 = c1.up t := by
      rw [rd_wr_other _ _ _ _ h2 h1, rd_wr_same]
    have hcnt_t : rd (wr (wr c1.mem sem 8 (c1.up t)) (sem + 8) 8 1) (sem + 8) 8 = 1 :=
      rd_wr_same _ _ _
    refine ⟨hinv.up_ne_zero, hinv.up_inj, hinv.sem_in, hch', hinv.apart, ?_, ?_, ?_, ?_⟩
    · intro t' d hm
      by_cases ht : t' = t
      · subst ht; simp at hm; subst hm; omega
      · simp [ht] at hm
        have ⟨hup, _⟩ := hinv.hold_mem t' d hm
        rw [hfree] at hup; exact absurd hup.symm (hinv.up_ne_zero t')
    · intro t' d hm
      by_cases ht : t' = t
      · subst ht; simp at hm; subst hm; exact ⟨hhold_t, hcnt_t⟩
      · simp [ht] at hm
        have ⟨hup, _⟩ := hinv.hold_mem t' d hm
        rw [hfree] at hup; exact absurd hup.symm (hinv.up_ne_zero t')
    · intro _
      exact ⟨t, 1, by simp, hhold_t.symm⟩
    · intro h0
      rw [hhold_t] at h0; exact absurd h0 (hinv.up_ne_zero t)
  | reenterGet t d s r e m' hmode hlt hrun =>
    have ⟨hhold, hcnt⟩ := hinv.hold_mem t d hmode
    have hget := get_reentrant sem s r c1.mem (c1.up t) e hhold
    rw [hget] at hrun; cases hrun
    have ⟨h1, h2⟩ := Semaphores.apart sem
    have hhead : rd (wr c1.mem (sem + 8) 8 (rd c1.mem (sem + 8) 8 + 1)) Words.«semaphores».val 8 =
        rd c1.mem Words.«semaphores».val 8 :=
      (rd_head_wr_sem hha hinv.sem_in _ _).2
    have hch' := wr_count_chain sem (rd c1.mem (sem + 8) 8 + 1) l _ c1.mem hinv.sem_in hinv.apart hinv.chain
    rw [← hhead] at hch'
    have hhold' : rd (wr c1.mem (sem + 8) 8 (rd c1.mem (sem + 8) 8 + 1)) sem 8 = c1.up t := by
      rw [rd_wr_other _ _ _ _ h2 h1, hhold]
    have hcnt' : rd (wr c1.mem (sem + 8) 8 (rd c1.mem (sem + 8) 8 + 1)) (sem + 8) 8 = BitVec.ofNat 64 (d + 1) := by
      rw [rd_wr_same, hcnt, BitVec.ofNat_add]; rfl
    refine ⟨hinv.up_ne_zero, hinv.up_inj, hinv.sem_in, hch', hinv.apart, ?_, ?_, ?_, ?_⟩
    · intro t' d' hm
      by_cases ht : t' = t
      · subst ht; simp at hm; subst hm; omega
      · simp [ht] at hm
        have ⟨hup', _⟩ := hinv.hold_mem t' d' hm
        rw [hhold] at hup'
        exact absurd (hinv.up_inj t t' hup') (Ne.symm ht)
    · intro t' d' hm
      by_cases ht : t' = t
      · subst ht; simp at hm; subst hm; exact ⟨hhold', hcnt'⟩
      · simp [ht] at hm
        have ⟨hup', _⟩ := hinv.hold_mem t' d' hm
        rw [hhold] at hup'
        exact absurd (hinv.up_inj t t' hup') (Ne.symm ht)
    · intro _
      exact ⟨t, d + 1, by simp, hhold'.symm⟩
    · intro h0
      rw [hhold'] at h0; exact absurd h0 (hinv.up_ne_zero t)
  | bodyPause t d m' hmode hsem hcnt hhead hlinks =>
    have hch' : Semaphores.Chain m' (rd m' Words.«semaphores».val 8) l := by
      rw [hhead]; exact Semaphores.chain_congr c1.mem m' l _ hlinks hinv.chain
    refine ⟨hinv.up_ne_zero, hinv.up_inj, hinv.sem_in, hch', hinv.apart, hinv.depth_pos, ?_, ?_, ?_⟩
    · intro t' d' hm; rw [hsem, hcnt]; exact hinv.hold_mem t' d' hm
    · intro hnz; rw [hsem] at hnz ⊢; exact hinv.mem_hold hnz
    · intro h0; rw [hsem] at h0; rw [hcnt]; exact hinv.free_count h0
  | releaseDec t d s r e m' hmode hrel =>
    have ⟨hhold, hcnt⟩ := hinv.hold_mem t (d + 2) hmode
    have hdp := hinv.depth_pos t (d + 2) hmode
    have hne1 : rd c1.mem (sem + 8) 8 ≠ 1 := by
      rw [hcnt]; intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hdp.2, show (1 : Cell).toNat = 1 from rfl] at this
      omega
    have hstep := release_dec_keep sem s r c1.mem (c1.up t) e hhold hne1
    rw [hstep] at hrel; cases hrel
    have ⟨h1, h2⟩ := Semaphores.apart sem
    have hhead : rd (wr c1.mem (sem + 8) 8 (rd c1.mem (sem + 8) 8 - 1)) Words.«semaphores».val 8 =
        rd c1.mem Words.«semaphores».val 8 :=
      (rd_head_wr_sem hha hinv.sem_in _ _).2
    have hch' := wr_count_chain sem (rd c1.mem (sem + 8) 8 - 1) l _ c1.mem hinv.sem_in hinv.apart hinv.chain
    rw [← hhead] at hch'
    have hhold' : rd (wr c1.mem (sem + 8) 8 (rd c1.mem (sem + 8) 8 - 1)) sem 8 = c1.up t := by
      rw [rd_wr_other _ _ _ _ h2 h1, hhold]
    have hcnt' : rd (wr c1.mem (sem + 8) 8 (rd c1.mem (sem + 8) 8 - 1)) (sem + 8) 8 = BitVec.ofNat 64 (d + 1) := by
      rw [rd_wr_same, hcnt, BitVec.ofNat_add]; bv_omega
    refine ⟨hinv.up_ne_zero, hinv.up_inj, hinv.sem_in, hch', hinv.apart, ?_, ?_, ?_, ?_⟩
    · intro t' d' hm
      by_cases ht : t' = t
      · subst ht; simp at hm; subst hm; omega
      · simp [ht] at hm
        have ⟨hup', _⟩ := hinv.hold_mem t' d' hm
        rw [hhold] at hup'
        exact absurd (hinv.up_inj t t' hup') (Ne.symm ht)
    · intro t' d' hm
      by_cases ht : t' = t
      · subst ht; simp at hm; subst hm; exact ⟨hhold', hcnt'⟩
      · simp [ht] at hm
        have ⟨hup', _⟩ := hinv.hold_mem t' d' hm
        rw [hhold] at hup'
        exact absurd (hinv.up_inj t t' hup') (Ne.symm ht)
    · intro _
      exact ⟨t, d + 1, by simp, hhold'.symm⟩
    · intro h0
      rw [hhold'] at h0; exact absurd h0 (hinv.up_ne_zero t)
  | releaseLast t s r e m' hmode hrel =>
    have ⟨hhold, hcnt⟩ := hinv.hold_mem t 1 hmode
    have hstep := release_last_free sem s r c1.mem (c1.up t) e hhold hcnt
    rw [hstep] at hrel; cases hrel
    have ⟨h1, h2⟩ := Semaphores.apart sem
    have hhead : rd (wr (wr c1.mem (sem + 8) 8 0) sem 8 0) Words.«semaphores».val 8 =
        rd c1.mem Words.«semaphores».val 8 := by
      rw [(rd_head_wr_sem hha hinv.sem_in _ _).1, (rd_head_wr_sem hha hinv.sem_in _ _).2]
    have hch' := wr_count_holder_chain sem 0 0 l _ c1.mem hinv.sem_in hinv.apart hinv.chain
    rw [← hhead] at hch'
    have hhold' : rd (wr (wr c1.mem (sem + 8) 8 0) sem 8 0) sem 8 = 0 := rd_wr_same _ _ _
    have hcnt' : rd (wr (wr c1.mem (sem + 8) 8 0) sem 8 0) (sem + 8) 8 = 0 := by
      rw [rd_wr_other _ _ _ _ h1 h2, rd_wr_same]
    refine ⟨hinv.up_ne_zero, hinv.up_inj, hinv.sem_in, hch', hinv.apart, ?_, ?_, ?_, ?_⟩
    · intro t' d' hm
      by_cases ht : t' = t
      · subst ht; simp at hm
      · simp [ht] at hm
        have ⟨hup', _⟩ := hinv.hold_mem t' d' hm
        rw [hhold] at hup'
        exact absurd (hinv.up_inj t t' hup') (Ne.symm ht)
    · intro t' d' hm
      by_cases ht : t' = t
      · subst ht; simp at hm
      · simp [ht] at hm
        have ⟨hup', _⟩ := hinv.hold_mem t' d' hm
        rw [hhold] at hup'
        exact absurd (hinv.up_inj t t' hup') (Ne.symm ht)
    · intro hnz; exact absurd hhold' hnz
    · intro _; exact hcnt'
  | releaseAll t s r e m' hrel =>
    have hstep := Semaphores.release_all (c1.up t) (hinv.up_ne_zero t) l s r c1.mem e hinv.chain hinv.apart
    rw [hstep] at hrel; cases hrel
    have hhead := rd_head_foldl_clear (c1.up t) hha c1.mem
    have hch' := foldl_clear_chain (c1.up t) l _ c1.mem hinv.chain hinv.apart
    rw [← hhead] at hch'
    have ⟨hsem_eq, hcnt_eq⟩ := foldl_clear_spec (c1.up t) l c1.mem hinv.apart sem hinv.sem_in
    refine ⟨hinv.up_ne_zero, hinv.up_inj, hinv.sem_in, hch', hinv.apart, ?_, ?_, ?_, ?_⟩
    · intro t' d' hm
      by_cases ht : t' = t
      · subst ht; simp at hm
      · simp [ht] at hm; exact hinv.depth_pos t' d' hm
    · intro t' d' hm
      by_cases ht : t' = t
      · subst ht; simp at hm
      · simp [ht] at hm
        have ⟨hup', hc'⟩ := hinv.hold_mem t' d' hm
        have hne : rd c1.mem sem 8 ≠ c1.up t := by
          rw [hup']; intro heq; exact ht (hinv.up_inj t' t heq)
        rw [hsem_eq, hcnt_eq, if_neg hne, if_neg hne]
        exact ⟨hup', hc'⟩
    · intro hnz
      rw [hsem_eq] at hnz
      by_cases heq : rd c1.mem sem 8 = c1.up t
      · rw [if_pos heq] at hnz; exact absurd rfl hnz
      · rw [if_neg heq] at hnz
        obtain ⟨t', d', hm, hup'⟩ := hinv.mem_hold hnz
        have ht : t' ≠ t := by intro h; subst h; exact heq hup'.symm
        exact ⟨t', d', by simp [ht, hm], by rw [hsem_eq, if_neg heq]; exact hup'⟩
    · intro h0
      rw [hsem_eq] at h0
      by_cases heq : rd c1.mem sem 8 = c1.up t
      · rw [hcnt_eq, if_pos heq]
      · rw [if_neg heq] at h0
        rw [hcnt_eq, if_neg heq]
        exact hinv.free_count h0

/-- `SemInv` holds at every cooperatively reachable multi-task state. -/
theorem semReach_preserves {T : Type} [DecidableEq T] {sem : Cell} {l : List Cell}
    (hha : HeadApart l) {c1 c2 : SemConfig T}
    (hinv : SemInv sem l c1) (hreach : SemReach sem l c1 c2) :
    SemInv sem l c2 := by
  induction hreach with
  | refl _ => exact hinv
  | step hstep _ ih => exact ih (semStep_preserves hha hinv hstep)

/-- **Mutual exclusion (V6):** at no reachable multi-task state can two distinct tasks
`t1 ≠ t2` both hold the same semaphore `sem` (e.g., both be inside `locked`). -/
theorem sem_mutual_exclusion {T : Type} [DecidableEq T] {sem : Cell} {l : List Cell}
    (hha : HeadApart l) {c0 c : SemConfig T}
    (hinit : SemInv sem l c0) (hreach : SemReach sem l c0 c)
    {t1 t2 : T} {d1 d2 : Nat}
    (h1 : c.mode t1 = .holding d1) (h2 : c.mode t2 = .holding d2) :
    t1 = t2 := by
  have hinv := semReach_preserves hha hinit hreach
  have hu1 := (hinv.hold_mem t1 d1 h1).1
  have hu2 := (hinv.hold_mem t2 d2 h2).1
  exact hinv.up_inj t1 t2 (hu1.symm.trans hu2)

/-- **Isolation of `release-all` across tasks:** if task `t2` holds `sem` at depth `d`
and another task `t1 ≠ t2` crashes and runs `Words.«release-all»`, task `t2` still
holds `sem` with the exact same `holder` and `count`. -/
theorem sem_release_all_other_untouched {T : Type} [DecidableEq T] {sem : Cell} {l : List Cell}
    (hha : HeadApart l) {c1 c2 : SemConfig T}
    (hinv : SemInv sem l c1) {t1 t2 : T} {d : Nat} (hne : t1 ≠ t2)
    (h2 : c1.mode t2 = .holding d)
    (s r : List Cell) (e : Nat) (m' : Mem)
    (hrel : Words.«release-all» ⟨s, r, c1.mem, c1.up t1, e⟩ = .ok ⟨s, r, m', c1.up t1, e⟩)
    (hc2 : c2 = { c1 with mode := fun t' => if t' = t1 then .idle else c1.mode t', mem := m' }) :
    c2.mode t2 = .holding d ∧
    rd c2.mem sem 8 = c1.up t2 ∧
    rd c2.mem (sem + 8) 8 = BitVec.ofNat 64 d := by
  have hstep : SemStep sem l c1 c2 := by
    subst hc2; exact SemStep.releaseAll c1 t1 s r e m' hrel
  have hinv2 := semStep_preserves hha hinv hstep
  have hm2 : c2.mode t2 = .holding d := by subst hc2; simp [Ne.symm hne, h2]
  have ⟨hh, hc⟩ := hinv2.hold_mem t2 d hm2
  have hup2 : c2.up t2 = c1.up t2 := by subst hc2; rfl
  exact ⟨hm2, by rw [← hup2]; exact hh, hc⟩

/-! ## 3. Multi-task dictionary claim (`claim`/`unclaim`) mutual exclusion -/

inductive DictMode where
  | free
  | claiming
  | owned
  deriving DecidableEq

structure DictConfig (T : Type) where
  up   : T → Cell
  mode : T → DictMode
  mem  : Mem

structure DictInv {T : Type} (cfg : DictConfig T) : Prop where
  up_ne_zero : ∀ t, cfg.up t ≠ 0
  up_inj     : ∀ t1 t2, cfg.up t1 = cfg.up t2 → t1 = t2
  own_mem    : ∀ t, cfg.mode t = .owned → rd cfg.mem (kernelAddr "dict-owner") 8 = cfg.up t
  mem_own    : rd cfg.mem (kernelAddr "dict-owner") 8 ≠ 0 →
                 ∃ t, cfg.mode t = .owned ∧ cfg.up t = rd cfg.mem (kernelAddr "dict-owner") 8

inductive DictStep {T : Type} [DecidableEq T] : DictConfig T → DictConfig T → Prop where
  | enterClaim (cfg : DictConfig T) (t : T) :
      cfg.mode t = .free →
      DictStep cfg { cfg with mode := fun t' => if t' = t then .claiming else cfg.mode t' }
  | waitPause (cfg : DictConfig T) (t : T) :
      cfg.mode t = .claiming →
      rd cfg.mem (kernelAddr "dict-owner") 8 ≠ 0 →
      rd cfg.mem (kernelAddr "dict-owner") 8 ≠ cfg.up t →
      DictStep cfg cfg
  | acquire (cfg : DictConfig T) (t : T) (s r : List Cell) (e : Nat) (m' : Mem) :
      cfg.mode t = .claiming →
      (rd cfg.mem (kernelAddr "dict-owner") 8 = 0 ∨ rd cfg.mem (kernelAddr "dict-owner") 8 = cfg.up t) →
      run Words.«claim».code 11 0 ⟨s, r, cfg.mem, cfg.up t, e⟩ = .ok ⟨s, r, m', cfg.up t, e⟩ →
      DictStep cfg { cfg with
        mode := fun t' => if t' = t then .owned else cfg.mode t'
        mem := m' }
  | unclaim (cfg : DictConfig T) (t : T) (s r : List Cell) (e : Nat) (m' : Mem) :
      Words.«unclaim» ⟨s, r, cfg.mem, cfg.up t, e⟩ = .ok ⟨s, r, m', cfg.up t, e⟩ →
      DictStep cfg { cfg with
        mode := fun t' => if t' = t then .free else cfg.mode t'
        mem := m' }

inductive DictReach {T : Type} [DecidableEq T] : DictConfig T → DictConfig T → Prop where
  | refl (cfg : DictConfig T) : DictReach cfg cfg
  | step {c1 c2 c3 : DictConfig T} : DictStep c1 c2 → DictReach c2 c3 → DictReach c1 c3

theorem dictStep_preserves {T : Type} [DecidableEq T] {c1 c2 : DictConfig T}
    (hinv : DictInv c1) (hstep : DictStep c1 c2) : DictInv c2 := by
  cases hstep with
  | enterClaim t hmode =>
    refine ⟨hinv.up_ne_zero, hinv.up_inj, ?_, ?_⟩
    · intro t' hm
      by_cases ht : t' = t
      · subst ht; simp at hm
      · simp [ht] at hm; exact hinv.own_mem t' hm
    · intro hnz
      obtain ⟨t', hm, hup⟩ := hinv.mem_own hnz
      have ht : t' ≠ t := by intro h; subst h; rw [hmode] at hm; cases hm
      exact ⟨t', by simp [ht, hm], hup⟩
  | waitPause t _ _ _ => exact hinv
  | acquire t s r e m' hmode hfree hrun =>
    rw [claim_acquire s r c1.mem (c1.up t) e hfree] at hrun; cases hrun
    have hwr : rd (wr c1.mem (kernelAddr "dict-owner") 8 (c1.up t)) (kernelAddr "dict-owner") 8 = c1.up t :=
      rd_wr_same _ _ _
    refine ⟨hinv.up_ne_zero, hinv.up_inj, ?_, ?_⟩
    · intro t' hm
      by_cases ht : t' = t
      · subst ht; exact hwr
      · simp [ht] at hm
        have hu' := hinv.own_mem t' hm
        rcases hfree with h0 | hu
        · rw [h0] at hu'; exact absurd hu'.symm (hinv.up_ne_zero t')
        · rw [hu] at hu'; exact absurd (hinv.up_inj t t' hu') (Ne.symm ht)
    · intro _
      exact ⟨t, by simp, hwr.symm⟩
  | unclaim t s r e m' hun =>
    rw [Semaphores.unclaim_frees s r c1.mem (c1.up t) e] at hun; cases hun
    refine ⟨hinv.up_ne_zero, hinv.up_inj, ?_, ?_⟩
    · intro t' hm
      by_cases ht : t' = t
      · subst ht; simp at hm
      · simp [ht] at hm
        have hu' := hinv.own_mem t' hm
        have hne : rd c1.mem (kernelAddr "dict-owner") 8 ≠ c1.up t := by
          rw [hu']; intro heq; exact ht (hinv.up_inj t' t heq)
        rw [if_neg hne]; exact hu'
    · intro hnz
      by_cases heq : rd c1.mem (kernelAddr "dict-owner") 8 = c1.up t
      · rw [if_pos heq, rd_wr_same] at hnz; exact absurd rfl hnz
      · rw [if_neg heq] at hnz
        obtain ⟨t', hm, hup⟩ := hinv.mem_own hnz
        have ht : t' ≠ t := by intro h; subst h; exact heq hup.symm
        exact ⟨t', by simp [ht, hm], by rw [if_neg heq]; exact hup⟩

theorem dictReach_preserves {T : Type} [DecidableEq T] {c1 c2 : DictConfig T}
    (hinv : DictInv c1) (hreach : DictReach c1 c2) : DictInv c2 := by
  induction hreach with
  | refl _ => exact hinv
  | step hs _ ih => exact ih (dictStep_preserves hinv hs)

/-- **Dictionary mutual exclusion (V6):** no two distinct tasks can simultaneously
hold the dictionary claim (`dict-owner`) at any reachable multi-task state. -/
theorem dict_mutual_exclusion {T : Type} [DecidableEq T] {c0 c : DictConfig T}
    (hinit : DictInv c0) (hreach : DictReach c0 c)
    {t1 t2 : T} (h1 : c.mode t1 = .owned) (h2 : c.mode t2 = .owned) :
    t1 = t2 := by
  have hinv := dictReach_preserves hinit hreach
  exact hinv.up_inj t1 t2 ((hinv.own_mem t1 h1).symm.trans (hinv.own_mem t2 h2))

/-! ## 4. Watchdog preemption window bug (proved on compiled code) -/

/-- **Watchdog mid-`get` corruption:** starting from a free semaphore
(`holder = 0, count = 0`), stepping `Words.«get».code` to PC 18 (right after
`up@ over !` at PC 17 and before `cell+ 1 swap !` at PC 21) leaves memory with
`holder = u` and `count = 0` — violating `SemInv` (`holder ≠ 0 → count > 0`).
If the watchdog throws `-262` at PC 18 and an inner `catch` swallows it (so
`release-all` does not run), the semaphore is left half-acquired. -/
theorem watchdog_mid_get_corrupts_sem (a : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hfree : rd m a 8 = 0) (hcnt0 : rd m (a + 8) 8 = 0) (hu : u ≠ 0) :
    ∃ st18,
      (∀ k, run Words.«get».code (k + 11) 0 ⟨a :: s, r, m, u, e⟩ =
        run Words.«get».code k 18 st18) ∧
      rd st18.mem a 8 = u ∧
      rd st18.mem (a + 8) 8 = 0 := by
  have hu' : 0#64 ≠ u := Ne.symm hu
  have hfree' : rd m a 8 = 0#64 := hfree
  have ⟨h1, h2⟩ := Semaphores.apart a
  refine ⟨⟨a :: s, r, wr m a 8 u, u, e⟩, ?_, rd_wr_same _ _ _, by rw [rd_wr_other _ _ _ _ h1 h2, hcnt0]⟩
  intro k
  simp [forth, hfree', hu']

/-- **Watchdog after-`get` / before-`catch` leak:** starting from a free semaphore,
stepping `Words.«locked».code` 3 instructions (to PC 3, right after `.call Words.«get»`
and before `.call catchM`) leaves `holder = u` and `count = 1` with `locked`'s
`catch` handler NOT YET INSTALLED. Any inner `catch` wrapping `locked` (such as
`net-loop`'s `['] frame-in catch` or `['] tcp-timers catch`, `open-file`/`read-file`'s
`['] lock-files catch`, or `record@`'s `catch`) catches `-262` and resumes running
without calling `release` or `release-all`, permanently leaking the semaphore. -/
theorem watchdog_after_get_before_catch_leaks (xt a : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hfree : rd m a 8 = 0) (hu : u ≠ 0) :
    Words.«locked».code[3]? = some (.call catchM) ∧
    ∃ st3,
      (∀ k, run Words.«locked».code (k + 3) 0 ⟨a :: xt :: s, r, m, u, e⟩ =
        run Words.«locked».code k 3 st3) ∧
      rd st3.mem a 8 = u ∧
      rd st3.mem (a + 8) 8 = 1 := by
  have ⟨h1, h2⟩ := Semaphores.apart a
  refine ⟨rfl, ⟨xt :: s, a :: r, wr (wr m a 8 u) (a + 8) 8 1, u, e⟩, ?_,
    by rw [rd_wr_other _ _ _ _ h2 h1, rd_wr_same], rd_wr_same _ _ _⟩
  intro k
  simp only [Words.«locked».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Prim.dup, Prim.tor, Semaphores.get_free a _ _ m u e hfree hu]

/-! ## 5. Task pool (`free-tasks`) atomic transitions -/

/-- `retire` (from PC 6, right after `unclaim`, `release-all`, `unpin-all`, `0 state !`)
for a pooled task atomically pushes `u` onto `free-tasks` and reaches PC 16 (`stop`)
in 10 steps with **no `pause`** in between, so no other task can `spawn` it before
`stop` marks it asleep. -/
theorem retire_push_free_tasks (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hpooled : rd m (Words.«pooled».off + u) 8 ≠ 0) :
    Words.«retire».code[16]? = some (.call Words.«stop») ∧
    ∀ k, run Words.«retire».code (k + 10) 6 ⟨s, r, m, u, e⟩ =
      run Words.«retire».code k 16
        ⟨s, r, wr (wr m (Words.«next-free».off + u) 8 (rd m Words.«free-tasks».val 8))
                 Words.«free-tasks».val 8 u, u, e⟩ := by
  refine ⟨rfl, fun k => ?_⟩
  have hpool' : rd m (304#64 + u) 8 ≠ 0#64 := hpooled
  simp [forth, hpool']

/-- `spawn` (fast path when `free-tasks` is non-empty, holding `t ≠ 0`) atomically
pops `t` off `free-tasks` and reaches PC 30 (just before `start-with`) in 11 steps
with **no `pause`**. -/
theorem spawn_pop_free_tasks (x xt t : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hhead : rd m Words.«free-tasks».val 8 = t) (ht : t ≠ 0) :
    Words.«spawn».code.drop 30 = [.call Prim.dup, .call Prim.tor, .call Words.«start-with», .call Prim.rfrom, .exit] ∧
    ∀ k, run Words.«spawn».code (k + 11) 0 ⟨xt :: x :: s, r, m, u, e⟩ =
      run Words.«spawn».code k 30
        ⟨t :: xt :: x :: s, r,
         wr m Words.«free-tasks».val 8 (rd m (t + (Words.«next-free».off + u - u)) 8), u, e⟩ := by
  have ht' : t ≠ 0#64 := ht
  refine ⟨rfl, fun k => ?_⟩
  simp [forth, hhead, ht']

end OS4.MultiTask
