import OS4.Machine
import OS4.Spec
import OS4.Loops
import OS4.Yield
import OS4.Runners

/-!
# Yield-to-Machine Semantic Equivalence (`OS4.YieldEquiv`)

Closes the model-drift trust gap noted in `docs/verification.md` ("Risks → Model drift"):
`OS4.Yield` defines a second, step-counted semantics (`runT`, `threadT`, `SemT`, `InsT`)
beside `OS4.Machine` (`run`, `thread`, `loopThread`, `Sem`, `Ins`).

This module proves that the two semantics **agree exactly** on every run that is not
stopped by the watchdog:

- **`runT_simulates_run`:** whenever `codeT : List InsT` and `code : List Ins` match
  instruction-for-instruction (`List.Forall₂ InsRel codeT code`, where each `.call fT`
  simulates `.call f`), `runT codeT n pc s b` produces the exact same `.ok s'` or
  `.error e` as `run code n pc s` whenever `runT` does not return `.watchdog`.
- **`runT_mono`:** more fuel never changes a non-`fuel` outcome of `runT`.
- **`threadT_simulates_loopThread`:** lifts `runT_simulates_run` from bounded `runT`/`run`
  to unbounded `threadT`/`loopThread` for every colon word with loops.
- **`threadT_simulates_thread`:** lifts `runT_simulates_run` to loop-free `thread`.
- **`cost_and_simulates_exact`:** combining a `Cost fT n m p` yield certificate with
  `Simulates fT f` guarantees that for any budget `n ≤ b ≤ allowance` (`m ≤ allowance`),
  `fT s b` **never** hits `.watchdog` and yields the **exact** result of `f s`.
-/

namespace OS4.YieldEquiv
open OS4

-- ============================================================================
-- 1. Agreement & Simulation Relation
-- ============================================================================

/-- A counted outcome `OutT` agrees with a plain `Machine` outcome `Except Fail S`
whenever the watchdog did not stop the run. -/
def OutAgree (o : OutT) (r : Except Fail S) : Prop :=
  match o with
  | .ok s' _ => r = .ok s'
  | .fail e _ => r = .error e
  | .watchdog => True

/-- `fT : SemT` simulates `f : Sem`: on every state `s` and step budget `b`,
if `fT s b` does not hit `.watchdog`, it produces the exact same state or failure as `f s`. -/
def Simulates (fT : SemT) (f : Sem) : Prop :=
  ∀ (s : S) (b : Nat), OutAgree (fT s b) (f s)

/-- Instruction-level correspondence between `InsT` (`OS4.Yield`) and `Ins` (`OS4.Machine`). -/
inductive InsRel : InsT → Ins → Prop where
  | call {fT : SemT} {f : Sem} (h : Simulates fT f) : InsRel (.call fT) (.call f)
  | lit (v : Cell) : InsRel (.lit v) (.lit v)
  | branch (t : Nat) : InsRel (.branch t) (.branch t)
  | zbranch (t : Nat) : InsRel (.zbranch t) (.zbranch t)
  | qdo (t : Nat) : InsRel (.qdo t) (.qdo t)
  | loop (t : Nat) : InsRel (.loop t) (.loop t)
  | ploop (t : Nat) : InsRel (.ploop t) (.ploop t)
  | exit : InsRel .exit .exit

-- ============================================================================
-- 2. Combinator Simulation Lemmas
-- ============================================================================

/-- `liftT f` simulates `f` for every primitive, constant, and uncounted word. -/
theorem simulates_liftT (f : Sem) : Simulates (liftT f) f := by
  intro s b
  unfold liftT OutAgree
  cases f s <;> rfl

/-- `pauseT` simulates `Prim.pause`. -/
theorem simulates_pauseT : Simulates pauseT Prim.pause := by
  intro s b
  unfold pauseT OutAgree
  cases Prim.pause s <;> rfl

/-- `doesChildT body codeT` simulates `doesChild body code`. -/
theorem simulates_doesChildT (body : Cell) {codeT : SemT} {code : Sem}
    (h : Simulates codeT code) :
    Simulates (doesChildT body codeT) (doesChild body code) :=
  fun s b => h { s with ds := body :: s.ds } b

/-- `catchT fT` simulates `catchM` when TOS is an `xt` with `dispatch xt = f`. -/
theorem catchT_simulates_catchM {fT : SemT} {f : Sem} (hsim : Simulates fT f)
    (xt : Cell) (hdisp : dispatch xt = f) (ds rs : List Cell) (m : Mem) (u : Cell) (e b : Nat) :
    OutAgree (catchT fT ⟨xt :: ds, rs, m, u, e⟩ b) (catchM ⟨xt :: ds, rs, m, u, e⟩) := by
  simp only [catchT, catchM, hdisp]
  have hf := hsim ⟨ds, rs, m, u, e⟩ b
  unfold OutAgree at hf ⊢
  cases hft : fT ⟨ds, rs, m, u, e⟩ b with
  | watchdog => trivial
  | ok s' b' =>
    rw [hft] at hf
    simp only [hf]
  | fail fl b' =>
    rw [hft] at hf
    simp only [hf]
    cases fl.err.code <;> rfl

/-- `executeT fT` simulates `executeM` when TOS is an `xt` with `dispatch xt = f`. -/
theorem executeT_simulates_executeM {fT : SemT} {f : Sem} (hsim : Simulates fT f)
    (xt : Cell) (hdisp : dispatch xt = f) (ds rs : List Cell) (m : Mem) (u : Cell) (e b : Nat) :
    OutAgree (executeT fT ⟨xt :: ds, rs, m, u, e⟩ b) (executeM ⟨xt :: ds, rs, m, u, e⟩) := by
  simp only [executeT, executeM, hdisp]
  exact hsim ⟨ds, rs, m, u, e⟩ b

-- ============================================================================
-- 3. Instruction-List Simulation (`runT` ↔ `run`)
-- ============================================================================

/-- Pointwise instruction correspondence between `codeT : List InsT` and `code : List Ins`. -/
def CodeRel (codeT : List InsT) (code : List Ins) : Prop :=
  ∀ (pc : Nat), (codeT[pc]? = none ∧ code[pc]? = none) ∨
    ∃ insT ins, codeT[pc]? = some insT ∧ code[pc]? = some ins ∧ InsRel insT ins

/-- **Core Simulation Theorem (`runT_simulates_run`):**
For any corresponding threads `codeT : List InsT` and `code : List Ins`,
and any fuel `n`, program counter `pc`, state `s`, and watchdog budget `b`,
`runT codeT n pc s b` agrees with `run code n pc s` whenever `runT` does not hit `.watchdog`. -/
theorem runT_simulates_run {codeT : List InsT} {code : List Ins}
    (hcode : CodeRel codeT code) :
    ∀ (n pc : Nat) (s : S) (b : Nat),
      OutAgree (runT codeT n pc s b) (run code n pc s) := by
  intro n
  induction n with
  | zero =>
    intro pc s b
    rfl
  | succ n ih =>
    intro pc s b
    cases b with
    | zero =>
      simp [runT, OutAgree]
    | succ b =>
      unfold runT run
      rcases hcode pc with ⟨h1, h2⟩ | ⟨insT, ins, h1, h2, hrel⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]
        cases hrel with
        | exit => rfl
        | lit v => exact ih (pc + 1) { s with ds := v :: s.ds } b
        | branch t => exact ih t s b
        | zbranch t =>
          rcases s with ⟨ds, rs, m, u, e⟩
          cases ds with
          | nil => rfl
          | cons x rest =>
            dsimp only
            by_cases hx : x = 0 <;> simp only [hx, ite_true, ite_false]
            · exact ih t ⟨rest, rs, m, u, e⟩ b
            · exact ih (pc + 1) ⟨rest, rs, m, u, e⟩ b
        | qdo t =>
          rcases s with ⟨ds, rs, m, u, e⟩
          cases ds with
          | nil => rfl
          | cons start rest =>
            cases rest with
            | nil => rfl
            | cons lim rest' =>
              dsimp only
              by_cases hls : lim = start <;> simp only [hls, ite_true, ite_false]
              · exact ih t ⟨rest', rs, m, u, e⟩ b
              · exact ih (pc + 1) ⟨rest', start :: lim :: rs, m, u, e⟩ b
        | loop t =>
          rcases s with ⟨ds, rs, m, u, e⟩
          cases rs with
          | nil => rfl
          | cons i rest =>
            cases rest with
            | nil => rfl
            | cons l rest' =>
              dsimp only
              by_cases hil : i + 1 = l <;> simp only [hil, ite_true, ite_false]
              · exact ih (pc + 1) ⟨ds, rest', m, u, e⟩ b
              · exact ih t ⟨ds, (i + 1) :: l :: rest', m, u, e⟩ b
        | ploop t =>
          rcases s with ⟨ds, rs, m, u, e⟩
          cases ds with
          | nil => rfl
          | cons k rest =>
            cases rs with
            | nil => rfl
            | cons i rrest =>
              cases rrest with
              | nil => rfl
              | cons l rrest' =>
                dsimp only
                by_cases hcr : BitVec.msb ((i - l ^^^ i - l + k) &&& (i - l ^^^ k)) = true <;>
                  simp only [hcr, ite_true, ite_false]
                · exact ih (pc + 1) ⟨rest, rrest', m, u, e⟩ b
                · exact ih t ⟨rest, (i + k) :: l :: rrest', m, u, e⟩ b
        | @call fT f hsim =>
          dsimp only
          have hf := hsim s b
          unfold OutAgree at hf
          cases hft : fT s b with
          | watchdog => trivial
          | fail fl b' =>
            rw [hft] at hf
            simp only [hf, OutAgree]
          | ok s' b' =>
            rw [hft] at hf
            simp only [hf]
            exact ih (pc + 1) s' b'

-- ============================================================================
-- 4. Fuel Monotonicity for `runT` & Lifting to `threadT` / `loopThread` / `thread`
-- ============================================================================

/-- More fuel never changes a non-`fuel` outcome of `runT` (counterpart of `Machine.run_mono`). -/
theorem runT_mono (code : List InsT) :
    ∀ {n m pc : Nat} {s : S} {b : Nat},
      n ≤ m → ¬ (runT code n pc s b).outOfFuel →
      runT code m pc s b = runT code n pc s b := by
  intro n
  induction n with
  | zero =>
    intro m pc s b _ hnof
    exfalso; exact hnof rfl
  | succ n ih =>
    intro m pc s b hnm hnof
    cases m with
    | zero => omega
    | succ m =>
      have hnm' : n ≤ m := by omega
      cases b with
      | zero => rfl
      | succ b =>
        unfold runT at hnof ⊢
        cases hget : code[pc]? with
        | none => rfl
        | some ins =>
          rw [hget] at hnof
          cases ins with
          | exit => rfl
          | lit v => exact ih hnm' hnof
          | branch t => exact ih hnm' hnof
          | zbranch t =>
            rcases s with ⟨ds, rs, m0, u, e⟩
            cases ds with
            | nil => rfl
            | cons x rest =>
              dsimp only at hnof ⊢
              by_cases hx : x = 0 <;> simp only [hx, ite_true, ite_false] at hnof ⊢
              · exact ih hnm' hnof
              · exact ih hnm' hnof
          | qdo t =>
            rcases s with ⟨ds, rs, m0, u, e⟩
            cases ds with
            | nil => rfl
            | cons start rest =>
              cases rest with
              | nil => rfl
              | cons lim rest' =>
                dsimp only at hnof ⊢
                by_cases hls : lim = start <;> simp only [hls, ite_true, ite_false] at hnof ⊢
                · exact ih hnm' hnof
                · exact ih hnm' hnof
          | loop t =>
            rcases s with ⟨ds, rs, m0, u, e⟩
            cases rs with
            | nil => rfl
            | cons i rest =>
              cases rest with
              | nil => rfl
              | cons l rest' =>
                dsimp only at hnof ⊢
                by_cases hil : i + 1 = l <;> simp only [hil, ite_true, ite_false] at hnof ⊢
                · exact ih hnm' hnof
                · exact ih hnm' hnof
          | ploop t =>
            rcases s with ⟨ds, rs, m0, u, e⟩
            cases ds with
            | nil => rfl
            | cons k rest =>
              cases rs with
              | nil => rfl
              | cons i rrest =>
                cases rrest with
                | nil => rfl
                | cons l rrest' =>
                  dsimp only at hnof ⊢
                  by_cases hcr : BitVec.msb ((i - l ^^^ i - l + k) &&& (i - l ^^^ k)) = true <;>
                    simp only [hcr, ite_true, ite_false] at hnof ⊢
                  · exact ih hnm' hnof
                  · exact ih hnm' hnof
          | call f =>
            dsimp only at hnof ⊢
            cases hf : f s b with
            | watchdog => rfl
            | fail fl b' => rfl
            | ok s' b' =>
              rw [hf] at hnof
              exact ih hnm' hnof

/-- **Colon-Word Simulation Theorem (`threadT_simulates_loopThread`):**
Whenever `codeT` and `code` correspond instruction-by-instruction, `threadT codeT`
simulates `loopThread code` on EVERY state and budget! -/
theorem threadT_simulates_loopThread {codeT : List InsT} {code : List Ins}
    (hcode : CodeRel codeT code) :
    Simulates (threadT codeT) (loopThread code) := by
  intro s b
  unfold threadT loopThread
  split
  · rename_i hT
    let nT := Classical.choose hT
    have hnT : ¬ (runT codeT nT 0 s b).outOfFuel := Classical.choose_spec hT
    have hsimT := runT_simulates_run hcode nT 0 s b
    split
    · rename_i hM
      let nM := Classical.choose hM
      have hnM : ¬ outOfFuel (run code nM 0 s) := Classical.choose_spec hM
      let N := max nT nM
      have hTeq : runT codeT N 0 s b = runT codeT nT 0 s b :=
        runT_mono codeT (Nat.le_max_left nT nM) hnT
      have hMeq : run code N 0 s = run code nM 0 s := by
        have h := run_mono code nM (N - nM) 0 s hnM
        rwa [show nM + (N - nM) = N by omega] at h
      have hsimN := runT_simulates_run hcode N 0 s b
      rw [hTeq, hMeq] at hsimN
      exact hsimN
    · rename_i hnoM
      -- `run code nT 0 s` must be `outOfFuel`, so `runT codeT nT 0 s b` can only be `.watchdog`
      -- (since `¬ outOfFuel (runT codeT nT 0 s b)` rules out `.fail ⟨.fuel, _⟩ _`).
      have hMfuel : outOfFuel (run code nT 0 s) := by
        cases Classical.em (outOfFuel (run code nT 0 s)) with
        | inl h => exact h
        | inr h => exfalso; exact hnoM ⟨nT, h⟩
      cases hrT : runT codeT nT 0 s b with
      | watchdog => trivial
      | ok s' b' =>
        rw [hrT] at hsimT
        simp only [OutAgree] at hsimT
        rw [hsimT] at hMfuel
        exact False.elim hMfuel
      | fail fl b' =>
        rw [hrT] at hsimT hnT
        simp only [OutAgree] at hsimT
        rw [hsimT] at hMfuel
        exact False.elim (hnT hMfuel)
  · rename_i hnoT
    -- `threadT` returned `.fail ⟨.fuel, s.mem, s.ext⟩ b`.
    -- Show `loopThread` cannot terminate with non-fuel either, or if it did, contradiction.
    split
    · rename_i hM
      let nM := Classical.choose hM
      have hnM : ¬ outOfFuel (run code nM 0 s) := Classical.choose_spec hM
      have hTfuel : (runT codeT nM 0 s b).outOfFuel := by
        cases Classical.em ((runT codeT nM 0 s b).outOfFuel) with
        | inl h => exact h
        | inr h => exfalso; exact hnoT ⟨nM, h⟩
      have hsimM := runT_simulates_run hcode nM 0 s b
      cases hrT : runT codeT nM 0 s b with
      | watchdog => rw [hrT] at hTfuel; exact False.elim hTfuel
      | ok _ _ => rw [hrT] at hTfuel; exact False.elim hTfuel
      | fail fl b' =>
        rw [hrT] at hsimM hTfuel
        simp only [OutAgree] at hsimM
        rw [hsimM] at hnM
        exact False.elim (hnM hTfuel)
    · rfl

/-- **Loop-Free Colon-Word Simulation (`threadT_simulates_thread`):**
For any loop-free thread whose `thread code s` finishes within `code.length` steps,
`threadT codeT s b` agrees with `thread code s` whenever it does not hit `.watchdog`. -/
theorem threadT_simulates_thread {codeT : List InsT} {code : List Ins}
    (hcode : CodeRel codeT code) (s : S) (b : Nat)
    (hnof : ¬ outOfFuel (thread code s)) :
    OutAgree (threadT codeT s b) (thread code s) := by
  have hloop : loopThread code s = thread code s :=
    loopThread_eq code s code.length (thread code s) rfl hnof
  rw [← hloop]
  exact threadT_simulates_loopThread hcode s b

/-- **End-to-End Yield + Machine Bridge (`cost_and_simulates_exact`):**
If `fT` has a proven yield certificate `Cost fT n m p` AND simulates `f`, then for any
initial budget `n ≤ b ≤ allowance` (with `m ≤ allowance`), `fT s b` NEVER hits `.watchdog`,
and its state/error outcome is **identical** to `f s`! -/
theorem cost_and_simulates_exact {fT : SemT} {f : Sem} {n m : Nat} {p : Bool}
    (hcost : Cost fT n m p) (hsim : Simulates fT f)
    (hm : m ≤ allowance) (s : S) (b : Nat) (hb : b ≤ allowance) (hnb : n ≤ b) :
    (∃ s' c, fT s b = .ok s' c ∧ f s = .ok s' ∧ Left n m p b c) ∨
    (∃ fl c, fT s b = .fail fl c ∧ f s = .error fl ∧ Left n m false b c) := by
  have hpost := hcost hm s b hb hnb
  have hagree := hsim s b
  cases hft : fT s b with
  | watchdog =>
    rw [hft] at hpost
    exact False.elim hpost
  | ok s' c =>
    rw [hft] at hpost hagree
    exact .inl ⟨s', c, rfl, hagree, hpost⟩
  | fail fl c =>
    rw [hft] at hpost hagree
    exact .inr ⟨fl, c, rfl, hagree, hpost⟩

end OS4.YieldEquiv
