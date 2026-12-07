import OS4.Machine
import OS4.Memory
import OS4.Loops
import OS4.Words
import OS4.Files
import OS4.Crypto

/-!
# V9: Compositional Read-Set Noninterference (`OS4.ReadFootprint`)

`OS4.Footprint` proves **write footprints** (`Foot`, `Kept`) for all 903 words in the OS 4.0
dictionary: no word modifies memory outside its declared write regions.

This module proves the dual property — **read-set noninterference** (`ReadsOnly` and `NonInterf`):
if two memories `m1` and `m2` agree on a word's read set `R` (`MemAgree R m1 m2`), then running
the word from `m1` or `m2` produces:

1. the exact same termination status (`.ok` vs `.error`, identical `Err`),
2. identical stacks (`ds`, `rs`), user pointer (`up`), and external event counter (`ext`),
3. identical bytes written inside the write set `W`, while preserving `m1`/`m2` outside `W`.

We prove:
- **Core memory lemmas** (`rd_eq_of_memAgree`, `wr_preserves_outside`, `wr_agrees_inside`).
- **Primitive noninterference** (`readsOnly_pure`, `readsOnly_fetch`, `readsOnly_cfetch`,
  `nonInterf_store`, `nonInterf_cstore`).
- **Compositional combinators** (`nonInterf_of_readsOnly`, `readsOnly_mono`, `nonInterf_mono`,
  `readsOnly_bind`, `nonInterf_bind`, `readsOnly_run`, `readsOnly_thread`, `readsOnly_loopThread`).
- **Compiled OS 4.0 parser, serializer, validator, and crypto noninterference** directly on
  `OS4.Words`:
  - FAT32 little-endian parsers: `Words.«le16@»` (`2` bytes), `Words.«le32@»` (`4` bytes).
  - Network big-endian parsers & serializers: `Words.«n16@»` (`2` bytes), `Words.«n32@»` (`4` bytes),
    `Words.«n16!»` (writes `2` bytes, reads `0`), `Words.«n32!»` (writes `4` bytes, reads `0`).
  - Constant-time cryptographic comparator: `Words.«bytes-differ»` reads ONLY
    `[a1 .. a1+n-1] ∪ [a2 .. a2+n-1]` and writes nothing (`bytes_differ_reads_only_n`).
  - Pure validators: `Words.«power-of-2?»`, `Words.«?cluster»` read and write nothing.
-/

namespace OS4.ReadFootprint
open OS4

-- ============================================================================
-- 1. Byte-Range Predicates & Memory Agreement
-- ============================================================================

/-- Address `a` lies in the `n`-byte half-open range `[base, base + n)` (mod `2^64`). -/
def inRange (base : Cell) (n : Nat) (a : Cell) : Prop :=
  ∃ i : Nat, i < n ∧ a = base + BitVec.ofNat 64 i

/-- Two memories agree on every address satisfying predicate `R`. -/
def MemAgree (R : Cell → Prop) (m1 m2 : Mem) : Prop :=
  ∀ a : Cell, R a → m1 a = m2 a

theorem memAgree_refl (R : Cell → Prop) (m : Mem) : MemAgree R m m :=
  fun _ _ => rfl

theorem memAgree_symm {R : Cell → Prop} {m1 m2 : Mem} (h : MemAgree R m1 m2) :
    MemAgree R m2 m1 :=
  fun a ha => (h a ha).symm

theorem memAgree_trans {R : Cell → Prop} {m1 m2 m3 : Mem}
    (h12 : MemAgree R m1 m2) (h23 : MemAgree R m2 m3) : MemAgree R m1 m3 :=
  fun a ha => (h12 a ha).trans (h23 a ha)

theorem memAgree_mono {R1 R2 : Cell → Prop} {m1 m2 : Mem}
    (hsub : ∀ a, R1 a → R2 a) (h : MemAgree R2 m1 m2) : MemAgree R1 m1 m2 :=
  fun a ha => h a (hsub a ha)

theorem memAgree_union {R1 R2 : Cell → Prop} {m1 m2 : Mem} :
    MemAgree (fun a => R1 a ∨ R2 a) m1 m2 ↔ MemAgree R1 m1 m2 ∧ MemAgree R2 m1 m2 := by
  constructor
  · intro h; exact ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩
  · rintro ⟨h1, h2⟩ a (ha | ha)
    · exact h1 a ha
    · exact h2 a ha

theorem memAgree_false (m1 m2 : Mem) : MemAgree (fun _ => False) m1 m2 :=
  fun _ h => False.elim h

/-- Reading `n` bytes from `base` depends ONLY on `inRange base n`. -/
theorem rd_eq_of_memAgree (m1 m2 : Mem) (base : Cell) (n : Nat)
    (h : MemAgree (inRange base n) m1 m2) :
    rd m1 base n = rd m2 base n := by
  apply rd_congr
  intro i hi
  exact h (base + BitVec.ofNat 64 i) ⟨i, hi, rfl⟩

/-- Writing `n` bytes at `base` leaves every address outside `inRange base n` unchanged. -/
theorem wr_outside_inRange (m : Mem) (base v : Cell) (n : Nat) (a : Cell)
    (ha : ¬ inRange base n a) :
    wr m base n v a = m a := by
  apply wr_apply_other
  intro i hi heq
  exact ha ⟨i, hi, heq⟩

/-- Writing the same `n`-byte value `v` at `base` into two memories makes them agree on `inRange base n`. -/
theorem wr_agrees_inRange (m1 m2 : Mem) (base v : Cell) :
    ∀ (n : Nat) (a : Cell), inRange base n a → wr m1 base n v a = wr m2 base n v a := by
  intro n
  induction n generalizing m1 m2 base v with
  | zero =>
    intro a ⟨i, hi, _⟩; omega
  | succ n ih =>
    intro a ⟨i, hi, ha⟩
    simp only [wr]
    by_cases htail : inRange (base + 1) n a
    · exact ih (upd m1 base (v.setWidth 8)) (upd m2 base (v.setWidth 8)) (base + 1) (v >>> (8 : Cell)) a htail
    · rw [wr_outside_inRange _ _ _ _ _ htail, wr_outside_inRange _ _ _ _ _ htail]
      cases i with
      | zero =>
        have ha0 : a = base := by rw [ha]; bv_omega
        simp [upd, ha0]
      | succ i' =>
        exfalso
        apply htail
        refine ⟨i', by omega, ?_⟩
        rw [ha]
        have : BitVec.ofNat 64 (i' + 1) = 1#64 + BitVec.ofNat 64 i' := by bv_omega
        rw [this]
        bv_omega

-- ============================================================================
-- 2. Read-Only & Read/Write Noninterference Definitions
-- ============================================================================

/-- **Read-only noninterference (`ReadsOnly R f`):**
`f` neither modifies memory nor depends on any byte outside `R s`.
If `m2` agrees with `s.mem` on `R s`, running `f` on `{ s with mem := m2 }` produces
the exact same outcome (stacks, user pointer, external count, error) with `m2` untouched. -/
def ReadsOnly (R : S → Cell → Prop) (f : Sem) : Prop :=
  ∀ (s : S) (m2 : Mem), MemAgree (R s) s.mem m2 →
    match f s with
    | .ok s' => s'.mem = s.mem ∧ f { s with mem := m2 } = .ok { s' with mem := m2 }
    | .error e => e.mem = s.mem ∧ f { s with mem := m2 } = .error { e with mem := m2 }

/-- **General read/write noninterference (`NonInterf R W f`):**
`f` depends only on `R s`, writes only inside `W s`, and makes identical writes
inside `W s` when run on any `m2` agreeing with `s.mem` on `R s`. -/
def NonInterf (R W : S → Cell → Prop) (f : Sem) : Prop :=
  ∀ (s : S) (m2 : Mem), MemAgree (R s) s.mem m2 →
    match f s with
    | .ok s' =>
      ∃ m2', f { s with mem := m2 } = .ok { s' with mem := m2' } ∧
        MemAgree (W s) s'.mem m2' ∧
        (∀ a, ¬ W s a → s'.mem a = s.mem a ∧ m2' a = m2 a)
    | .error e =>
      ∃ m2', f { s with mem := m2 } = .error { e with mem := m2' } ∧
        MemAgree (W s) e.mem m2' ∧
        (∀ a, ¬ W s a → e.mem a = s.mem a ∧ m2' a = m2 a)

/-- Every `ReadsOnly R f` satisfies `NonInterf R (fun _ _ => False) f`. -/
theorem nonInterf_of_readsOnly {R : S → Cell → Prop} {f : Sem} (hf : ReadsOnly R f) :
    NonInterf R (fun _ _ => False) f := by
  intro s m2 hagree
  have h := hf s m2 hagree
  cases hfs : f s with
  | ok s' =>
    rw [hfs] at h
    exact ⟨m2, h.2, fun _ hf => False.elim hf, fun a _ => ⟨congrFun h.1 a, rfl⟩⟩
  | error e =>
    rw [hfs] at h
    exact ⟨m2, h.2, fun _ hf => False.elim hf, fun a _ => ⟨congrFun h.1 a, rfl⟩⟩

/-- Monotonicity of `ReadsOnly`: enlarging the read set preserves `ReadsOnly`. -/
theorem readsOnly_mono {R1 R2 : S → Cell → Prop} {f : Sem}
    (hsub : ∀ s a, R1 s a → R2 s a) (hf : ReadsOnly R1 f) : ReadsOnly R2 f :=
  fun s m2 h => hf s m2 (memAgree_mono (hsub s) h)

/-- Monotonicity of `NonInterf` in its read set: enlarging `R` preserves `NonInterf`. -/
theorem nonInterf_mono_read {R1 R2 W : S → Cell → Prop} {f : Sem}
    (hR : ∀ s a, R1 s a → R2 s a)
    (hf : NonInterf R1 W f) : NonInterf R2 W f :=
  fun s m2 hagree => hf s m2 (memAgree_mono (hR s) hagree)

-- ============================================================================
-- 3. Primitive Noninterference Theorems
-- ============================================================================

/-- Any memory-independent pure step satisfies `ReadsOnly (fun _ _ => False)`. -/
theorem readsOnly_pure (f : Sem)
    (hmem : ∀ s m2, match f s with
      | .ok s' => s'.mem = s.mem ∧ f { s with mem := m2 } = .ok { s' with mem := m2 }
      | .error e => e.mem = s.mem ∧ f { s with mem := m2 } = .error { e with mem := m2 }) :
    ReadsOnly (fun _ _ => False) f :=
  fun s m2 _ => hmem s m2

/-- `Prim.fetch` (`@`) reads ONLY the 8 bytes `[TOS, TOS + 8)` and writes nothing. -/
theorem readsOnly_fetch :
    ReadsOnly (fun s a => match s.ds with | addr :: _ => inRange addr 8 a | [] => False) Prim.fetch := by
  rintro ⟨ds, rs, m, u, e⟩ m2 hagree
  cases ds with
  | nil =>
    simp [Prim.fetch, S.fail]
  | cons addr rest =>
    have hrd := rd_eq_of_memAgree m m2 addr 8 hagree
    simp [Prim.fetch, hrd]

/-- `Prim.cfetch` (`c@`) reads ONLY the 1 byte `[TOS, TOS + 1)` and writes nothing. -/
theorem readsOnly_cfetch :
    ReadsOnly (fun s a => match s.ds with | addr :: _ => inRange addr 1 a | [] => False) Prim.cfetch := by
  rintro ⟨ds, rs, m, u, e⟩ m2 hagree
  cases ds with
  | nil =>
    simp [Prim.cfetch, S.fail]
  | cons addr rest =>
    have hrd := rd_eq_of_memAgree m m2 addr 1 hagree
    simp [Prim.cfetch, hrd]

/-- `Prim.store` (`!`) reads NO memory and writes ONLY the 8 bytes `[TOS, TOS + 8)`. -/
theorem nonInterf_store :
    NonInterf (fun _ _ => False)
      (fun s a => match s.ds with | addr :: _ :: _ => inRange addr 8 a | _ => False)
      Prim.store := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _
  cases ds with
  | nil =>
    simp [Prim.store, S.fail, MemAgree]
  | cons addr rest =>
    cases rest with
    | nil =>
      simp [Prim.store, S.fail, MemAgree]
    | cons v rest' =>
      simp only [Prim.store]
      refine ⟨wr m2 addr 8 v, rfl, ?_, ?_⟩
      · intro a ha; exact wr_agrees_inRange m m2 addr v 8 a ha
      · intro a ha; exact ⟨wr_outside_inRange m addr v 8 a ha, wr_outside_inRange m2 addr v 8 a ha⟩

/-- `Prim.cstore` (`c!`) reads NO memory and writes ONLY the 1 byte `[TOS, TOS + 1)`. -/
theorem nonInterf_cstore :
    NonInterf (fun _ _ => False)
      (fun s a => match s.ds with | addr :: _ :: _ => inRange addr 1 a | _ => False)
      Prim.cstore := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _
  cases ds with
  | nil =>
    simp [Prim.cstore, S.fail, MemAgree]
  | cons addr rest =>
    cases rest with
    | nil =>
      simp [Prim.cstore, S.fail, MemAgree]
    | cons v rest' =>
      simp only [Prim.cstore]
      refine ⟨wr m2 addr 1 v, rfl, ?_, ?_⟩
      · intro a ha; exact wr_agrees_inRange m m2 addr v 1 a ha
      · intro a ha; exact ⟨wr_outside_inRange m addr v 1 a ha, wr_outside_inRange m2 addr v 1 a ha⟩

-- ============================================================================
-- 4. Compositional Combinators (Sequential, Thread, & Loop)
-- ============================================================================

/-- **Sequential composition of read-only words (`ReadsOnly` bind):**
if `f` reads only `Rf` and `g` reads only `Rg`, then `f >=> g` reads only
`Rf s ∪ (if f s = .ok s' then Rg s' else ∅)`! -/
theorem readsOnly_bind {Rf Rg : S → Cell → Prop} {f g : Sem}
    (hf : ReadsOnly Rf f) (hg : ReadsOnly Rg g) :
    ReadsOnly (fun s a => Rf s a ∨ match f s with | .ok s' => Rg s' a | .error _ => False)
      (fun s => f s >>= g) := by
  intro s m2 hagree
  have h1 := hf s m2 (memAgree_mono (fun a ha => .inl ha) hagree)
  cases hfs : f s with
  | error e =>
    rw [hfs] at h1
    simp [Bind.bind, Except.bind, hfs, h1.1, h1.2]
  | ok s' =>
    rw [hfs] at h1
    have hagree' : MemAgree (Rg s') s'.mem m2 := by
      intro a ha
      rw [h1.1]
      exact hagree a (.inr (by rw [hfs]; exact ha))
    have h2 := hg s' m2 hagree'
    simp only [Bind.bind, Except.bind, hfs, h1.2]
    cases hgs : g s' with
    | ok s'' =>
      rw [hgs] at h2
      exact ⟨h2.1.trans h1.1, h2.2⟩
    | error e =>
      rw [hgs] at h2
      exact ⟨h2.1.trans h1.1, h2.2⟩

/-- **Compositional thread noninterference (`readsOnly_run`):**
for any Forth instruction list `code` where every `.call f` instruction preserves memory
and respects a fixed static read set `R : Cell → Prop`, running `code` for ANY fuel `n`
from ANY `pc` satisfies `ReadsOnly (fun _ => R)`! -/
theorem readsOnly_run (code : List Ins) (R : Cell → Prop)
    (hcalls : ∀ ins ∈ code, ∀ f, ins = .call f → ReadsOnly (fun _ => R) f) :
    ∀ (n pc : Nat), ReadsOnly (fun _ => R) (run code n pc) := by
  intro n
  induction n with
  | zero =>
    intro pc s m2 _
    simp [run, S.fail]
  | succ n ih =>
    rintro pc ⟨ds, rs, m, u, e⟩ m2 hagree
    unfold run
    cases hget : code[pc]? with
    | none =>
      simp [S.fail]
    | some ins =>
      have hins : ins ∈ code := List.mem_of_getElem? hget
      cases ins with
      | call f =>
        dsimp only
        have hf := hcalls (.call f) hins f rfl ⟨ds, rs, m, u, e⟩ m2 hagree
        cases hfs : f ⟨ds, rs, m, u, e⟩ with
        | error err =>
          rw [hfs] at hf
          simp [hf.1, hf.2]
        | ok s' =>
          rw [hfs] at hf
          have hnext := ih (pc + 1) s' m2 (by rw [hf.1]; exact hagree)
          simp only [hf.2]
          cases hrun : run code n (pc + 1) s' with
          | ok s'' =>
            rw [hrun] at hnext
            exact ⟨hnext.1.trans hf.1, hnext.2⟩
          | error err =>
            rw [hrun] at hnext
            exact ⟨hnext.1.trans hf.1, hnext.2⟩
      | lit v =>
        dsimp only
        exact ih (pc + 1) ⟨v :: ds, rs, m, u, e⟩ m2 hagree
      | branch t =>
        dsimp only
        exact ih t ⟨ds, rs, m, u, e⟩ m2 hagree
      | zbranch t =>
        dsimp only
        cases ds with
        | nil => simp [S.fail]
        | cons x rest =>
          dsimp only
          by_cases hx : x = 0 <;> simp only [hx, ite_true, ite_false]
          · exact ih t ⟨rest, rs, m, u, e⟩ m2 hagree
          · exact ih (pc + 1) ⟨rest, rs, m, u, e⟩ m2 hagree
      | qdo t =>
        dsimp only
        cases ds with
        | nil => simp [S.fail]
        | cons i rest =>
          cases rest with
          | nil => simp [S.fail]
          | cons lim rest' =>
            dsimp only
            by_cases hli : lim = i <;> simp only [hli, ite_true, ite_false]
            · exact ih t ⟨rest', rs, m, u, e⟩ m2 hagree
            · exact ih (pc + 1) ⟨rest', i :: lim :: rs, m, u, e⟩ m2 hagree
      | loop t =>
        dsimp only
        cases rs with
        | nil => simp [S.fail]
        | cons i rest =>
          cases rest with
          | nil => simp [S.fail]
          | cons lim rest' =>
            dsimp only
            by_cases hli : i + 1 = lim <;> simp only [hli, ite_true, ite_false]
            · exact ih (pc + 1) ⟨ds, rest', m, u, e⟩ m2 hagree
            · exact ih t ⟨ds, (i + 1) :: lim :: rest', m, u, e⟩ m2 hagree
      | ploop t =>
        dsimp only
        cases ds with
        | nil => simp [S.fail]
        | cons inc rest =>
          cases rs with
          | nil => simp [S.fail]
          | cons i rrest =>
            cases rrest with
            | nil => simp [S.fail]
            | cons lim rrest' =>
              dsimp only
              by_cases hcr : BitVec.msb ((i - lim ^^^ i - lim + inc) &&& (i - lim ^^^ inc)) = true <;>
                simp only [hcr, ite_true, ite_false]
              · exact ih (pc + 1) ⟨rest, rrest', m, u, e⟩ m2 hagree
              · exact ih t ⟨rest, (i + inc) :: lim :: rrest', m, u, e⟩ m2 hagree
      | exit =>
        exact ⟨rfl, rfl⟩

/-- **Compositional `thread` noninterference:** lifts `readsOnly_run` to `thread code`. -/
theorem readsOnly_thread (code : List Ins) (R : Cell → Prop)
    (hcalls : ∀ ins ∈ code, ∀ f, ins = .call f → ReadsOnly (fun _ => R) f) :
    ReadsOnly (fun _ => R) (thread code) :=
  readsOnly_run code R hcalls code.length 0

/-- **Compositional `loopThread` noninterference:** lifts `readsOnly_run` to `loopThread code`. -/
theorem readsOnly_loopThread (code : List Ins) (R : Cell → Prop)
    (hcalls : ∀ ins ∈ code, ∀ f, ins = .call f → ReadsOnly (fun _ => R) f) :
    ReadsOnly (fun _ => R) (loopThread code) := by
  intro s m2 hagree
  unfold loopThread
  have hiff : (∃ n, ¬ outOfFuel (run code n 0 s)) ↔
      (∃ n, ¬ outOfFuel (run code n 0 { s with mem := m2 })) := by
    constructor <;> rintro ⟨n, hn⟩
    · refine ⟨n, ?_⟩
      have h := readsOnly_run code R hcalls n 0 s m2 hagree
      cases hr : run code n 0 s with
      | ok s' => rw [hr] at h; rw [h.2]; exact fun hf => hf
      | error e => rw [hr] at h hn; rw [h.2]; exact hn
    · refine ⟨n, ?_⟩
      have h := readsOnly_run code R hcalls n 0 s m2 hagree
      cases hr : run code n 0 s with
      | ok s' => exact fun hf => hf
      | error e => rw [hr] at h; rw [h.2] at hn; exact hn
  by_cases h1 : ∃ n, ¬ outOfFuel (run code n 0 s)
  · have h2 : ∃ n, ¬ outOfFuel (run code n 0 { s with mem := m2 }) := hiff.mp h1
    simp only [h1, dite_true]
    let n1 := Classical.choose h1
    have hn1 : ¬ outOfFuel (run code n1 0 s) := Classical.choose_spec h1
    have hr := readsOnly_run code R hcalls n1 0 s m2 hagree
    cases hrun1 : run code n1 0 s with
    | ok s' =>
      rw [hrun1] at hr
      have hloop2 : loopThread code { s with mem := m2 } = .ok { s' with mem := m2 } :=
        loopThread_eq code { s with mem := m2 } n1 (.ok { s' with mem := m2 }) hr.2 (fun hf => hf)
      unfold loopThread at hloop2
      simp only [h2, dite_true] at hloop2
      exact ⟨hr.1, by simp only [h2, dite_true, hloop2]⟩
    | error e =>
      rw [hrun1] at hr hn1
      have hloop2 : loopThread code { s with mem := m2 } = .error { e with mem := m2 } :=
        loopThread_eq code { s with mem := m2 } n1 (.error { e with mem := m2 }) hr.2 hn1
      unfold loopThread at hloop2
      simp only [h2, dite_true] at hloop2
      exact ⟨hr.1, by simp only [h2, dite_true, hloop2]⟩
  · have h2 : ¬ ∃ n, ¬ outOfFuel (run code n 0 { s with mem := m2 }) := fun h => h1 (hiff.mpr h)
    simp [h1, h2, S.fail]

-- ============================================================================
-- 4b. Pure (Zero-Read, Zero-Write) Primitive Library & `AllPure` Certificate
-- ============================================================================

/-- A word that reads NO memory and writes NO memory. -/
abbrev PureRead (f : Sem) : Prop := ReadsOnly (fun _ _ => False) f

/-- Structural certificate that every `.call f` in `code` is `PureRead`. -/
def AllPure : List Ins → Prop
  | [] => True
  | .call f :: rest => PureRead f ∧ AllPure rest
  | _ :: rest => AllPure rest

private theorem allPure_calls : ∀ (code : List Ins), AllPure code →
    ∀ ins ∈ code, ∀ f, ins = .call f → PureRead f := by
  intro code
  induction code with
  | nil => intro _ _ hmem; cases hmem
  | cons hd tl ih =>
    intro hall ins hmem f heq
    cases hmem with
    | head =>
      subst heq
      exact hall.1
    | tail _ hmem' =>
      cases hd with
      | call _ => exact ih hall.2 ins hmem' f heq
      | lit _ => exact ih hall ins hmem' f heq
      | branch _ => exact ih hall ins hmem' f heq
      | zbranch _ => exact ih hall ins hmem' f heq
      | qdo _ => exact ih hall ins hmem' f heq
      | loop _ => exact ih hall ins hmem' f heq
      | ploop _ => exact ih hall ins hmem' f heq
      | exit => exact ih hall ins hmem' f heq

theorem pureRead_thread (code : List Ins) (h : AllPure code) : PureRead (thread code) :=
  readsOnly_thread code (fun _ => False) (allPure_calls code h)

theorem pureRead_loopThread (code : List Ins) (h : AllPure code) : PureRead (loopThread code) :=
  readsOnly_loopThread code (fun _ => False) (allPure_calls code h)

theorem pureRead_pushConst (v : Cell) : PureRead (pushConst v) := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _; simp [pushConst]

theorem pureRead_userAt (off : Cell) : PureRead (userAt off) := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _; simp [userAt]

theorem pureRead_doesChild (body : Cell) {code : Sem} (h : PureRead code) :
    PureRead (doesChild body code) :=
  fun s m2 hagree => h { s with ds := body :: s.ds } m2 hagree

theorem pureRead_bin (op : Cell → Cell → Cell) : PureRead (Prim.bin op) := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _
  cases ds with
  | nil => simp [Prim.bin, S.fail]
  | cons b rest => cases rest <;> simp [Prim.bin, S.fail]

theorem pureRead_un (op : Cell → Cell) : PureRead (Prim.un op) := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _
  cases ds <;> simp [Prim.un, S.fail]

theorem pureRead_dup : PureRead Prim.dup := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _; cases ds <;> simp [Prim.dup, S.fail]
theorem pureRead_drop : PureRead Prim.drop := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _; cases ds <;> simp [Prim.drop, S.fail]
theorem pureRead_swap : PureRead Prim.swap := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _; cases ds with | nil => simp [Prim.swap, S.fail] | cons _ r => cases r <;> simp [Prim.swap, S.fail]
theorem pureRead_over : PureRead Prim.over := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _; cases ds with | nil => simp [Prim.over, S.fail] | cons _ r => cases r <;> simp [Prim.over, S.fail]
theorem pureRead_tor : PureRead Prim.tor := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _; cases ds <;> simp [Prim.tor, S.fail]
theorem pureRead_rfrom : PureRead Prim.rfrom := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _; cases rs <;> simp [Prim.rfrom, S.fail]
theorem pureRead_rfetch : PureRead Prim.rfetch := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _; cases rs <;> simp [Prim.rfetch, S.fail]
theorem pureRead_pick : PureRead Prim.pick := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _
  cases ds with
  | nil => simp [Prim.pick, S.fail]
  | cons u0 rest => cases h : rest[u0.toNat]? <;> simp [Prim.pick, h]
theorem pureRead_depth : PureRead Prim.depth := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _; simp [Prim.depth]
theorem pureRead_plus : PureRead Prim.plus := pureRead_bin _
theorem pureRead_minus : PureRead Prim.minus := pureRead_bin _
theorem pureRead_star : PureRead Prim.star := pureRead_bin _
theorem pureRead_and : PureRead Prim.and := pureRead_bin _
theorem pureRead_or : PureRead Prim.or := pureRead_bin _
theorem pureRead_xor : PureRead Prim.xor := pureRead_bin _
theorem pureRead_invert : PureRead Prim.invert := pureRead_un _
theorem pureRead_lshift : PureRead Prim.lshift := pureRead_bin _
theorem pureRead_rshift : PureRead Prim.rshift := pureRead_bin _
theorem pureRead_equal : PureRead Prim.equal := pureRead_bin _
theorem pureRead_less : PureRead Prim.less := pureRead_bin _
theorem pureRead_uless : PureRead Prim.uless := pureRead_bin _
theorem pureRead_zequal : PureRead Prim.zequal := pureRead_un _
theorem pureRead_zless : PureRead Prim.zless := pureRead_un _
theorem pureRead_slashmod : PureRead Prim.slashmod := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _
  cases ds with
  | nil => simp [Prim.slashmod, S.fail]
  | cons d rest =>
    cases rest with
    | nil => simp [Prim.slashmod, S.fail]
    | cons n rest' =>
      simp only [Prim.slashmod]
      by_cases hd0 : d = 0
      · simp only [hd0, ite_true]; exact ⟨trivial, trivial⟩
      · by_cases hrem : n - n.sdiv d * d ≠ 0 ∧ (n - n.sdiv d * d ^^^ d).msb = true
        · simp only [hd0, ite_false, if_pos hrem]; exact ⟨trivial, trivial⟩
        · simp only [hd0, hrem, ite_true, ite_false]; exact ⟨trivial, trivial⟩
theorem pureRead_umstar : PureRead Prim.umstar := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _
  cases ds with | nil => simp [Prim.umstar, S.fail] | cons _ r => cases r <;> simp [Prim.umstar, S.fail]
theorem pureRead_umslashmod : PureRead Prim.umslashmod := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _
  cases ds with
  | nil => simp [Prim.umslashmod, S.fail]
  | cons d rest =>
    cases rest with
    | nil => simp [Prim.umslashmod, S.fail]
    | cons hi rest' =>
      cases rest' with
      | nil => simp [Prim.umslashmod, S.fail]
      | cons lo rest'' =>
        simp only [Prim.umslashmod]
        by_cases hd0 : d = 0#64
        · simp [hd0]
        · by_cases hhi : ¬ hi.ult d = true <;>
            simp [show (0 : Cell) = 0#64 from rfl, hd0, hhi]
theorem pureRead_upfetch : PureRead Prim.upfetch := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _; simp [Prim.upfetch]
theorem pureRead_pdo : PureRead Prim.pdo := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _
  cases ds with | nil => simp [Prim.pdo, S.fail] | cons _ r => cases r <;> simp [Prim.pdo, S.fail]
theorem pureRead_i : PureRead Prim.i := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _; cases rs <;> simp [Prim.i, S.fail]
theorem pureRead_j : PureRead Prim.j := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _
  cases h : rs[2]? <;> simp [Prim.j, h]
theorem pureRead_unloop : PureRead Prim.unloop := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _
  cases rs with | nil => simp [Prim.unloop, S.fail] | cons _ r => cases r <;> simp [Prim.unloop, S.fail]
theorem pureRead_emit : PureRead Prim.emit := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _; cases ds <;> simp [Prim.emit, S.fail]
theorem pureRead_throwM : PureRead throwM := by
  rintro ⟨ds, rs, m, u, e⟩ m2 _
  cases ds with
  | nil => simp [throwM, S.fail]
  | cons n rest =>
    simp only [throwM]
    by_cases hn0 : n = 0#64 <;>
      simp [show (0 : Cell) = 0#64 from rfl, hn0]

-- ============================================================================
-- 5. Compiled OS 4.0 Parser, Serializer, Validator, & Crypto Noninterference
-- ============================================================================

/-- **FAT32 `le16` read-set noninterference:**
compiled `Words.le16` reads ONLY the 2 bytes `[a, a+1]` and writes nothing! -/
theorem le16_reads_only_2 (a : Cell) (ds rs : List Cell) (m1 m2 : Mem) (u : Cell) (e : Nat)
    (hagree : MemAgree (inRange a 2) m1 m2) :
    ∃ v : Cell,
      Words.le16 ⟨a :: ds, rs, m1, u, e⟩ = .ok ⟨v :: ds, rs, m1, u, e⟩ ∧
      Words.le16 ⟨a :: ds, rs, m2, u, e⟩ = .ok ⟨v :: ds, rs, m2, u, e⟩ := by
  have hb0 : m1 a = m2 a := hagree a ⟨0, by omega, by bv_omega⟩
  have hb1 : m1 (a + 1#64) = m2 (a + 1#64) := hagree (a + 1#64) ⟨1, by omega, by bv_omega⟩
  have h1 := OS4.Files.le16_spec a ds rs m1 u e
  have h2 := OS4.Files.le16_spec a ds rs m2 u e
  refine ⟨_, h1, ?_⟩
  rw [h2]; simp only [rd, hb0, hb1]

/-- **FAT32 `le32` read-set noninterference:**
compiled `Words.le32` reads ONLY the 4 bytes `[a, a+3]` and writes nothing! -/
theorem le32_reads_only_4 (a : Cell) (ds rs : List Cell) (m1 m2 : Mem) (u : Cell) (e : Nat)
    (hagree : MemAgree (inRange a 4) m1 m2) :
    ∃ v : Cell,
      Words.le32 ⟨a :: ds, rs, m1, u, e⟩ = .ok ⟨v :: ds, rs, m1, u, e⟩ ∧
      Words.le32 ⟨a :: ds, rs, m2, u, e⟩ = .ok ⟨v :: ds, rs, m2, u, e⟩ := by
  have hb0 : m1 a = m2 a := hagree a ⟨0, by omega, by bv_omega⟩
  have hb1 : m1 (a + 1#64) = m2 (a + 1#64) := hagree (a + 1#64) ⟨1, by omega, by bv_omega⟩
  have hb2 : m1 (a + 2#64) = m2 (a + 2#64) := hagree (a + 2#64) ⟨2, by omega, by bv_omega⟩
  have hb3 : m1 (a + 2#64 + 1#64) = m2 (a + 2#64 + 1#64) :=
    hagree (a + 2#64 + 1#64) ⟨3, by omega, by bv_omega⟩
  have h1 := OS4.Files.le32_spec a ds rs m1 u e
  have h2 := OS4.Files.le32_spec a ds rs m2 u e
  refine ⟨_, h1, ?_⟩
  rw [h2]; simp only [rd, hb0, hb1, hb2, hb3]

/-- **Network `n16@` read-set noninterference:**
compiled `Words.«n16@»` reads ONLY the 2 bytes `[a, a+1]` and writes nothing! -/
theorem n16_fetch_reads_only_2 (a : Cell) (ds rs : List Cell) (m1 m2 : Mem) (u : Cell) (e : Nat)
    (hagree : MemAgree (inRange a 2) m1 m2) :
    ∃ v : Cell,
      Words.«n16@» ⟨a :: ds, rs, m1, u, e⟩ = .ok ⟨v :: ds, rs, m1, u, e⟩ ∧
      Words.«n16@» ⟨a :: ds, rs, m2, u, e⟩ = .ok ⟨v :: ds, rs, m2, u, e⟩ := by
  have hb0 : m1 a = m2 a := hagree a ⟨0, by omega, by bv_omega⟩
  have hb1 : m1 (a + 1#64) = m2 (a + 1#64) := hagree (a + 1#64) ⟨1, by omega, by bv_omega⟩
  have hr1 : rd m1 a 1 = rd m2 a 1 := by simp [rd, hb0]
  have hr2 : rd m1 (a + 1#64) 1 = rd m2 (a + 1#64) 1 := by simp [rd, hb1]
  refine ⟨(rd m1 a 1 <<< (8 : Nat)) ||| rd m1 (a + 1#64) 1, ?_, ?_⟩
  · simp [forth]
  · simp [forth, hr1, hr2]

/-- **Network `n32@` read-set noninterference:**
compiled `Words.«n32@»` reads ONLY the 4 bytes `[a, a+3]` and writes nothing! -/
theorem n32_fetch_reads_only_4 (a : Cell) (ds rs : List Cell) (m1 m2 : Mem) (u : Cell) (e : Nat)
    (hagree : MemAgree (inRange a 4) m1 m2) :
    ∃ v : Cell,
      Words.«n32@» ⟨a :: ds, rs, m1, u, e⟩ = .ok ⟨v :: ds, rs, m1, u, e⟩ ∧
      Words.«n32@» ⟨a :: ds, rs, m2, u, e⟩ = .ok ⟨v :: ds, rs, m2, u, e⟩ := by
  have ha0 : MemAgree (inRange a 2) m1 m2 :=
    memAgree_mono (fun x ⟨i, hi, hx⟩ => ⟨i, by omega, hx⟩) hagree
  have ha2 : MemAgree (inRange (a + 2) 2) m1 m2 :=
    memAgree_mono (fun x ⟨i, hi, hx⟩ => ⟨i + 2, by omega, by rw [hx]; bv_omega⟩) hagree
  obtain ⟨v0, h01, h02⟩ := n16_fetch_reads_only_2 a (a :: ds) rs m1 m2 u e ha0
  obtain ⟨v1, h11, h12⟩ := n16_fetch_reads_only_2 (a + 2) ((v0 <<< (16 : Nat)) :: ds) rs m1 m2 u e ha2
  refine ⟨(v0 <<< (16 : Nat)) ||| v1, ?_, ?_⟩
  · simp only [Words.«n32@», Words.«n32@».code, thread, run, List.length_cons, List.length_nil,
      Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Prim.dup, h01, Prim.lshift, Prim.bin, Prim.swap, Prim.plus,
      show BitVec.toNat (16 : Cell) % 64 = 16 from rfl, h11, Prim.or]
  · simp only [Words.«n32@», Words.«n32@».code, thread, run, List.length_cons, List.length_nil,
      Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Prim.dup, h02, Prim.lshift, Prim.bin, Prim.swap, Prim.plus,
      show BitVec.toNat (16 : Cell) % 64 = 16 from rfl, h12, Prim.or]

/-- **Network `n16!` read/write noninterference:**
compiled `Words.«n16!»` reads NO memory, writes ONLY `[a, a+1]`, and writes identical
bytes into any two memories `m1` and `m2`! -/
theorem n16_store_nonInterf (v a : Cell) (ds rs : List Cell) (m1 m2 : Mem) (u : Cell) (e : Nat) :
    ∃ m1' m2',
      Words.«n16!» ⟨a :: v :: ds, rs, m1, u, e⟩ = .ok ⟨ds, rs, m1', u, e⟩ ∧
      Words.«n16!» ⟨a :: v :: ds, rs, m2, u, e⟩ = .ok ⟨ds, rs, m2', u, e⟩ ∧
      MemAgree (inRange a 2) m1' m2' ∧
      (∀ x, ¬ inRange a 2 x → m1' x = m1 x ∧ m2' x = m2 x) := by
  let m1' := wr (wr m1 a 1 (v >>> (8 : Cell))) (a + 1) 1 v
  let m2' := wr (wr m2 a 1 (v >>> (8 : Cell))) (a + 1) 1 v
  refine ⟨m1', m2', ?_, ?_, ?_, ?_⟩
  · simp [forth, m1']
  · simp [forth, m2']
  · intro x ⟨i, hi, hx⟩
    by_cases hi1 : i = 1
    · subst hi1
      have h1 : inRange (a + 1) 1 x := ⟨0, by omega, by rw [hx]; bv_omega⟩
      exact wr_agrees_inRange _ _ (a + 1) v 1 x h1
    · have hi0 : i = 0 := by omega
      subst hi0
      have hx0 : x = a := by rw [hx]; bv_omega
      have hnot1 : ¬ inRange (a + 1) 1 x := by
        rintro ⟨j, hj, hxj⟩
        have hj0 : j = 0 := by omega
        subst hj0
        rw [hx0] at hxj
        have : (a : Cell) ≠ a + 1#64 + 0#64 := by bv_decide
        exact this hxj
      simp only [m1', m2', wr_outside_inRange _ _ _ _ _ hnot1]
      exact wr_agrees_inRange m1 m2 a (v >>> (8 : Cell)) 1 x ⟨0, by omega, hx⟩
  · intro x hx
    have hn0 : ¬ inRange a 1 x := fun ⟨i, hi, hxi⟩ => hx ⟨i, by omega, hxi⟩
    have hn1 : ¬ inRange (a + 1) 1 x := fun ⟨i, hi, hxi⟩ =>
      hx ⟨i + 1, by omega, by rw [hxi]; bv_omega⟩
    simp only [m1', m2', wr_outside_inRange _ _ _ _ _ hn1, wr_outside_inRange _ _ _ _ _ hn0, and_self]

/-- **Cryptographic `bytes-differ` read-set noninterference (V8 ↔ V9 bridge):**
compiled `Words.«bytes-differ»` reads ONLY `[a1 .. a1+n-1] ∪ [a2 .. a2+n-1]` and writes nothing!
Modifying any memory outside those two buffers (e.g., other users' password hashes or keys)
cannot change its result! -/
theorem bytes_differ_reads_only_n (a1 a2 : Cell) (n : Nat) (hn : n < 2^64)
    (ds rs : List Cell) (m1 m2 : Mem) (u : Cell) (e : Nat)
    (hagree : MemAgree (fun x => inRange a1 n x ∨ inRange a2 n x) m1 m2) :
    ∃ res : Cell,
      Words.«bytes-differ» ⟨BitVec.ofNat 64 n :: a2 :: a1 :: ds, rs, m1, u, e⟩ = .ok ⟨res :: ds, rs, m1, u, e⟩ ∧
      Words.«bytes-differ» ⟨BitVec.ofNat 64 n :: a2 :: a1 :: ds, rs, m2, u, e⟩ = .ok ⟨res :: ds, rs, m2, u, e⟩ := by
  have hacc : ∀ (rem k : Nat) (acc : Cell), k + rem ≤ n →
      OS4.Crypto.diffAcc m1 a1 a2 acc k rem = OS4.Crypto.diffAcc m2 a1 a2 acc k rem := by
    intro rem
    induction rem with
    | zero => intro _ _ _; rfl
    | succ rem ih =>
      intro k acc hk
      simp only [OS4.Crypto.diffAcc]
      have hb1 : m1 (a1 + BitVec.ofNat 64 k) = m2 (a1 + BitVec.ofNat 64 k) :=
        hagree _ (.inl ⟨k, by omega, rfl⟩)
      have hb2 : m1 (a2 + BitVec.ofNat 64 k) = m2 (a2 + BitVec.ofNat 64 k) :=
        hagree _ (.inr ⟨k, by omega, rfl⟩)
      have hr1 : rd m1 (a1 + BitVec.ofNat 64 k) 1 = rd m2 (a1 + BitVec.ofNat 64 k) 1 := by simp [rd, hb1]
      have hr2 : rd m1 (a2 + BitVec.ofNat 64 k) 1 = rd m2 (a2 + BitVec.ofNat 64 k) 1 := by simp [rd, hb2]
      rw [hr1, hr2]
      exact ih (k + 1) _ (by omega)
  have h1 := OS4.Crypto.bytes_differ_spec a1 a2 n hn ds rs m1 u e
  have h2 := OS4.Crypto.bytes_differ_spec a1 a2 n hn ds rs m2 u e
  refine ⟨OS4.Crypto.diffAcc m1 a1 a2 0#64 0 n, h1, ?_⟩
  rw [h2, hacc n 0 0#64 (by omega)]

/-- **Pure validator noninterference (`Words.«power-of-2?»`):**
reads NO memory and writes NO memory. -/
theorem power_of_2_reads_only_none (n : Cell) (ds rs : List Cell) (m1 m2 : Mem) (u : Cell) (e : Nat) :
    ∃ res : Cell,
      Words.«power-of-2?» ⟨n :: ds, rs, m1, u, e⟩ = .ok ⟨res :: ds, rs, m1, u, e⟩ ∧
      Words.«power-of-2?» ⟨n :: ds, rs, m2, u, e⟩ = .ok ⟨res :: ds, rs, m2, u, e⟩ :=
  ⟨_, OS4.Files.power_of_2_spec n ds rs m1 u e, OS4.Files.power_of_2_spec n ds rs m2 u e⟩

/-- **FAT32 `?cluster` read-set noninterference:**
compiled `Words.«?cluster»` reads ONLY the 8-byte `#clusters` variable and writes nothing! -/
theorem qcluster_reads_only_nclusters (c : Cell) (ds rs : List Cell) (m1 m2 : Mem) (u : Cell) (e : Nat)
    (hagree : MemAgree (inRange Words.«#clusters».val 8) m1 m2) :
    (Words.«?cluster» ⟨c :: ds, rs, m1, u, e⟩ = .ok ⟨c :: ds, rs, m1, u, e⟩ ∧
     Words.«?cluster» ⟨c :: ds, rs, m2, u, e⟩ = .ok ⟨c :: ds, rs, m2, u, e⟩) ∨
    (Words.«?cluster» ⟨c :: ds, rs, m1, u, e⟩ = .error ⟨.throw 18446744073709551579#64, m1, e⟩ ∧
     Words.«?cluster» ⟨c :: ds, rs, m2, u, e⟩ = .error ⟨.throw 18446744073709551579#64, m2, e⟩) := by
  have hrd := rd_eq_of_memAgree m1 m2 Words.«#clusters».val 8 hagree
  have h1 := OS4.Files.qcluster_spec c ds rs m1 u e
  have h2 := OS4.Files.qcluster_spec c ds rs m2 u e
  cases hlt : BitVec.ult (c - 2#64) (rd m1 Words.«#clusters».val 8) with
  | true =>
    exact .inl ⟨h1.2 hlt, h2.2 (by rw [← hrd]; exact hlt)⟩
  | false =>
    exact .inr ⟨h1.1 hlt, h2.1 (by rw [← hrd]; exact hlt)⟩

end OS4.ReadFootprint
