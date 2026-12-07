import OS4.Words.Records
import OS4.Words.Blocks
import OS4.Records
import OS4.RecordSeq
import OS4.Loops
import OS4.Memory

/-!
# V3 End-to-End: Compiled `record!`, `record@`, `blocks.fs` Crash-Safety & New-Player Ordering

Links the **compiled** Forth dictionary words in `forth/records.fs` and
`forth/blocks.fs` directly to the crash-safety protocol model in `OS4.Records`:

1. **Compiled `(record!)` protocol refinement:**
   - `record_put_oversized_throws`: `len > 1000` throws `-274` before any write.
   - `record_put_syncs_when_unsynced`: if `unsynced ≠ 0`, calls `sync` before
     reading `copy-seq` or modifying any buffer (enforcing DECISIONS.md #118).
   - `record_put_skips_sync_when_synced`: if `unsynced = 0`, skips `sync` and
     goes straight to `copy-seq`.
   - `record_put_picks_older_copy`: chooses `(n, next-seq s1)` when
     `newer? s0 s1` and `(n + 1, next-seq s0)` otherwise, matching
     `OS4.Records.write` for all 64-bit sequence numbers `< 2^63`.
2. **Compiled `(record@)` protocol refinement:**
   - `record_get_none`: when `s0 = 0 ∧ s1 = 0`, returns `-1` without reading.
   - `record_get_picks_newer_copy`: chooses block `n + 1` when `newer? s0 s1`
     and `n` otherwise, matching `OS4.Records.read`.
3. **Compiled `blocks.fs` durability & dirty-flag ordering:**
   - `write_buf_clean_noop`: clean buffer is a no-op.
   - `write_buf_dirty_clears_only_after_write`: `buf-dirty[i]` is cleared only
     after `blk-write` succeeds.
   - `update_sets_dirty_and_unsynced`: `(update)` sets both `buf-dirty` and
     `unsynced` to `true` after `?writable`.
   - `sync_clears_unsynced_only_after_flush`: `(sync)` clears `unsynced` only
     after both `(save-buffers)` and `blk-flush` succeed.
4. **New-player two-`sync` ordering (`new_player_no_dangling_index`):**
   writing the player record with `record!` (which syncs), then writing the
   index record with `record!`, guarantees that after a crash at **any** point,
   if the index points to the new player then the player record is durable and
   readable by `record@`.
-/

namespace OS4.RecordCrash
open OS4

/-! ## 1. Serial-number agreement with `OS4.Records` (`Nat` model) -/

/-- When both sequence numbers fit in `< 2^63`, compiled `Words.«newer?»`
agrees with `Nat` `<` (`s0 < s1`), matching `OS4.Records.read` and `OS4.Records.write`. -/
theorem newer_iff_lt (s0 s1 : Cell) (h0 : s0.toNat < 2^63) (h1 : s1.toNat < 2^63)
    (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«newer?» ⟨s1 :: s0 :: s, r, m, u, e⟩ =
      .ok ⟨(if s0.toNat < s1.toNat then 18446744073709551615#64 else 0#64) :: s, r, m, u, e⟩ := by
  by_cases hs0 : s0 = 0#64
  · subst hs0
    by_cases hs1 : s1 = 0#64
    · subst hs1; simp [forth]
    · have hlt : 0 < s1.toNat := by bv_omega
      simp [forth, hs1, hlt]
  · by_cases hs1 : s1 = 0#64
    · subst hs1
      have hnlt : ¬ s0.toNat < 0 := by omega
      simp [forth, hs0, hnlt]
    · have hsub : (BitVec.slt 0#64 (s1 - s0)) ↔ s0.toNat < s1.toNat := by
        have h0' : s0 < 9223372036854775808#64 := by
          simp only [BitVec.lt_def]; exact h0
        have h1' : s1 < 9223372036854775808#64 := by
          simp only [BitVec.lt_def]; exact h1
        have hlt_bv : s0 < s1 ↔ s0.toNat < s1.toNat := by simp [BitVec.lt_def]
        rw [← hlt_bv]; bv_decide
      by_cases hlt : s0.toNat < s1.toNat
      · have hslt : BitVec.slt 0#64 (s1 - s0) = true := by
          cases h : BitVec.slt 0#64 (s1 - s0)
          · exact absurd hlt (by rw [← hsub, h]; decide)
          · rfl
        simp [forth, hs0, hs1, hslt, hlt]
      · have hslt : BitVec.slt 0#64 (s1 - s0) = false := by
          cases h : BitVec.slt 0#64 (s1 - s0)
          · rfl
          · exact absurd (hsub.mp h) hlt
        simp [forth, hs0, hs1, hslt, hlt]

/-- When `s < 2^63`, `Words.«next-seq»` equals `s + 1` (never wraps to `0`). -/
theorem next_seq_small (x : Cell) (hx : x.toNat < 2^63)
    (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«next-seq» ⟨x :: s, r, m, u, e⟩ = .ok ⟨(x + 1#64) :: s, r, m, u, e⟩ := by
  have hne : x + 1#64 ≠ 0#64 := by bv_omega
  simp [forth, hne]

/-- **64-bit serial-number wraparound safety (DECISIONS.md #146):**
For ANY 64-bit sequence number `x` (including `x = 2^63 - 1` and `x = 2^64 - 1`,
where `next-seq` wraps to `1` skipping `0`):
- `next-seq x ≠ 0`;
- if written over copy 1, compiled `Words.«newer?»` returns `true` (`-1`), so `record@` selects copy 1;
- if written over copy 0, compiled `Words.«newer?»` returns `false` (`0`), so `record@` selects copy 0. -/
theorem compiled_wraparound_agree (x : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    RecordSeq.nextSeq x ≠ 0#64 ∧
    Words.«newer?» ⟨RecordSeq.nextSeq x :: x :: s, r, m, u, e⟩ = .ok ⟨(-1#64) :: s, r, m, u, e⟩ ∧
    Words.«newer?» ⟨x :: RecordSeq.nextSeq x :: s, r, m, u, e⟩ = .ok ⟨0#64 :: s, r, m, u, e⟩ := by
  refine ⟨RecordSeq.nextSeq_ne x, ?_, ?_⟩
  · rw [RecordSeq.newer_eq, RecordSeq.newer_next]; rfl
  · rw [RecordSeq.newer_eq, RecordSeq.next_not_older]; rfl

/-! ## 1b. Compiled `blocks.fs` guards, pins, and 8-buffer cache -/

/-- `?writable` throws `-258` with zero memory writes when `disk-ok = 0` (read-only disk). -/
theorem qwritable_readonly_throws (blk : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hro : rd m Words.«disk-ok».val 8 = 0) :
    Words.«?writable» ⟨blk :: s, r, m, u, e⟩ =
      .error ⟨.throw 18446744073709551358#64, m, e⟩ := by
  have hro' : rd m Words.«disk-ok».val 8 = 0#64 := hro
  simp [forth, hro']

/-- `?writable` throws `-259` with zero memory writes when `blk = 0` (disk header block 0
is NEVER writable). -/
theorem qwritable_block0_throws (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hok : rd m Words.«disk-ok».val 8 ≠ 0) :
    Words.«?writable» ⟨0#64 :: s, r, m, u, e⟩ =
      .error ⟨.throw 18446744073709551357#64, m, e⟩ := by
  have hok' : rd m Words.«disk-ok».val 8 ≠ 0#64 := hok
  simp [forth, hok']

/-- `?writable` succeeds with zero memory writes when `disk-ok ≠ 0` and `blk ≠ 0`. -/
theorem qwritable_ok (blk : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hok : rd m Words.«disk-ok».val 8 ≠ 0) (hne : blk ≠ 0) :
    Words.«?writable» ⟨blk :: s, r, m, u, e⟩ = .ok ⟨blk :: s, r, m, u, e⟩ := by
  have hok' : rd m Words.«disk-ok».val 8 ≠ 0#64 := hok
  have hne' : blk ≠ 0#64 := hne
  simp [forth, hok', hne']

/-- `?block` throws `-35` with zero memory writes when `mounted ≠ 0` and `blk ≥ #blocks`. -/
theorem qblock_oob_throws (blk : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hmnt : rd m Words.«mounted».val 8 ≠ 0)
    (hoob : ¬ blk.toNat < (rd m Words.«#blocks».val 8).toNat) :
    Words.«?block» ⟨blk :: s, r, m, u, e⟩ =
      .error ⟨.throw 18446744073709551581#64, m, e⟩ := by
  have hmnt' : rd m Words.«mounted».val 8 ≠ 0#64 := hmnt
  have hult : BitVec.ult blk (rd m Words.«#blocks».val 8) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]; exact hoob
  simp [forth, hmnt', hult]

/-- `?block` succeeds with zero memory writes when `mounted ≠ 0` and `blk < #blocks`. -/
theorem qblock_ok (blk : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hmnt : rd m Words.«mounted».val 8 ≠ 0)
    (hin : blk.toNat < (rd m Words.«#blocks».val 8).toNat) :
    Words.«?block» ⟨blk :: s, r, m, u, e⟩ = .ok ⟨blk :: s, r, m, u, e⟩ := by
  have hmnt' : rd m Words.«mounted».val 8 ≠ 0#64 := hmnt
  have hult : BitVec.ult blk (rd m Words.«#blocks».val 8) = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; exact hin
  simp [forth, hmnt', hult]

/-- `pin` throws `-5` without modifying memory if the task's pin byte for buffer `i`
is already `255`, preventing 8-bit wraparound to `0` (defect 46). -/
theorem pin_overflow_throws (i : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hmax : rd m (i + (Words.«my-pins».off + u)) 1 = 255#64) :
    Words.«pin» ⟨i :: s, r, m, u, e⟩ =
      .error ⟨.throw 18446744073709551611#64, m, e⟩ := by
  have hmax' : rd m (i + (216#64 + u)) 1 = 255#64 := hmax
  simp [forth, hmax']

/-- `pin` increments the task's pin byte for buffer `i` when its value is `< 255`. -/
theorem pin_ok (i : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hlt : (rd m (i + (Words.«my-pins».off + u)) 1).toNat < 255) :
    Words.«pin» ⟨i :: s, r, m, u, e⟩ =
      .ok ⟨s, r, wr m (i + (Words.«my-pins».off + u)) 1
        (rd m (i + (Words.«my-pins».off + u)) 1 + 1#64), u, e⟩ := by
  have hslt : BitVec.slt 255#64 (rd m (i + (216#64 + u)) 1 + 1#64) = false := by
    have hlt' : rd m (i + (216#64 + u)) 1 < 255#64 := by
      simp only [BitVec.lt_def]; exact hlt
    bv_decide
  simp [forth, hslt]

/-- `unpin` decrements the task's pin byte for buffer `i`. -/
theorem unpin_ok (i : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«unpin» ⟨i :: s, r, m, u, e⟩ =
      .ok ⟨s, r, wr m (i + (Words.«my-pins».off + u)) 1
        (rd m (i + (Words.«my-pins».off + u)) 1 - 1#64), u, e⟩ := by
  simp [forth]

/-- Helper: running `buf-of`'s loop body from index `i < 8` finds the smallest `j ∈ [i, 8)`
with `buf-blocks[j] = blk`, or returns `-1` if none, with zero memory writes. -/
private theorem buf_of_loop (blk : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∀ (rem i : Nat), i + rem = 8 → rem > 0 →
      ∃ fuel,
        run Words.«buf-of».code fuel 3 ⟨blk :: s, BitVec.ofNat 64 i :: 8#64 :: r, m, u, e⟩ =
          .ok ⟨(match (List.range rem).find? (fun k => rd m ((BitVec.ofNat 64 (i + k) <<< 3) + Words.«buf-blocks».val) 8 == blk) with
                | some k => BitVec.ofNat 64 (i + k)
                | none => 18446744073709551615#64) :: s, r, m, u, e⟩ := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro i hi _
    by_cases hhit : rd m ((BitVec.ofNat 64 i <<< 3) + Words.«buf-blocks».val) 8 = blk
    · refine ⟨12, ?_⟩
      have hfind : (List.range (rem + 1)).find?
          (fun k => rd m ((BitVec.ofNat 64 (i + k) <<< 3) + Words.«buf-blocks».val) 8 == blk) = some 0 := by
        rw [List.range_succ_eq_map, List.find?_cons_of_pos (by simp [hhit])]
      rw [hfind]; simp [forth, hhit]
    · by_cases hlast : rem = 0
      · subst hlast
        have hi7 : i = 7 := by omega
        subst hi7
        have hhit56 : rd m (56#64 + Words.«buf-blocks».val) 8 ≠ blk := by simpa using hhit
        refine ⟨15, ?_⟩
        have hfind : (List.range 1).find?
            (fun k => rd m ((BitVec.ofNat 64 (7 + k) <<< 3) + Words.«buf-blocks».val) 8 == blk) = none := by
          simp [hhit56]
        rw [hfind]; simp [forth, Ne.symm hhit56]
      · have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by bv_omega
        have hne8 : BitVec.ofNat 64 (i + 1) ≠ 8#64 := by bv_omega
        obtain ⟨f, hf⟩ := ih (i + 1) (by omega) (by omega)
        refine ⟨f + 7, ?_⟩
        have hfind : (List.range (rem + 1)).find?
            (fun k => rd m ((BitVec.ofNat 64 (i + k) <<< 3) + Words.«buf-blocks».val) 8 == blk) =
            ((List.range rem).find?
              (fun k => rd m ((BitVec.ofNat 64 ((i + 1) + k) <<< 3) + Words.«buf-blocks».val) 8 == blk)).map (· + 1) := by
          rw [List.range_succ_eq_map, List.find?_cons_of_neg (by simp [hhit])]
          rw [List.find?_map]
          have hfn : (fun x => (rd m ((BitVec.ofNat 64 (i + (x + 1)) <<< 3) + Words.«buf-blocks».val) 8 == blk)) =
                     (fun x => (rd m ((BitVec.ofNat 64 ((i + 1) + x) <<< 3) + Words.«buf-blocks».val) 8 == blk)) := by
            funext x; rw [show i + (x + 1) = i + 1 + x by omega]
          simp only [Function.comp_def, Nat.succ_eq_add_one]
          rw [hfn]
        rw [hfind]
        have hstep : run Words.«buf-of».code (f + 7) 3 ⟨blk :: s, BitVec.ofNat 64 i :: 8#64 :: r, m, u, e⟩ =
            run Words.«buf-of».code f 3 ⟨blk :: s, BitVec.ofNat 64 (i + 1) :: 8#64 :: r, m, u, e⟩ := by
          simp [forth, Ne.symm hhit, hi1, hne8]
        rw [hstep, hf]
        cases (List.range rem).find? (fun k => rd m ((BitVec.ofNat 64 ((i + 1) + k) <<< 3) + Words.«buf-blocks».val) 8 == blk) with
        | none => rfl
        | some k => dsimp only [Option.map]; rw [show i + (k + 1) = i + 1 + k by omega]

/-- **Full compiled `buf-of` theorem:** scans all 8 buffer slots `0..7` with zero memory writes,
returning the smallest slot `i < 8` holding `blk`, or `-1` if `blk` is not cached. -/
theorem buf_of_spec (blk : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«buf-of» ⟨blk :: s, r, m, u, e⟩ =
      .ok ⟨(match (List.range 8).find? (fun k => rd m ((BitVec.ofNat 64 k <<< 3) + Words.«buf-blocks».val) 8 == blk) with
            | some k => BitVec.ofNat 64 k
            | none => 18446744073709551615#64) :: s, r, m, u, e⟩ := by
  obtain ⟨f, hf⟩ := buf_of_loop blk s r m u e 8 0 rfl (by omega)
  simp only [Nat.zero_add] at hf
  apply loopThread_eq Words.«buf-of».code _ (f + 3) _ _ (by simp [outOfFuel])
  have hinit : run Words.«buf-of».code (f + 3) 0 ⟨blk :: s, r, m, u, e⟩ =
      run Words.«buf-of».code f 3 ⟨blk :: s, 0#64 :: 8#64 :: r, m, u, e⟩ := by
    simp [forth]
  rw [hinit, hf]

/-- **Compiled `(buffer)` cache hit:** when `blk` is valid (`mounted ≠ 0`, `blk < #blocks`)
and already cached in slot `i < 8` (`buf-of blk = i`), `(buffer)` sets `last-buf := i`
and returns `buf i` without calling `victim` or touching any buffer's `buf-blocks`/`buf-dirty`. -/
theorem buffer_hit_ok (blk : Cell) (i : Nat) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hmnt : rd m Words.«mounted».val 8 ≠ 0)
    (hin : blk.toNat < (rd m Words.«#blocks».val 8).toNat)
    (hi : i < 8)
    (hhit : (List.range 8).find? (fun k => rd m ((BitVec.ofNat 64 k <<< 3) + Words.«buf-blocks».val) 8 == blk) = some i) :
    Words.«(buffer)» ⟨blk :: s, r, m, u, e⟩ =
      .ok ⟨(BitVec.ofNat 64 i * 1024#64 + Words.buffers.val) :: s, r,
           wr m (Words.«last-buf».off + u) 8 (BitVec.ofNat 64 i), u, e⟩ := by
  have hqb := qblock_ok blk s r m u e hmnt hin
  have hbo := buf_of_spec blk (blk :: s) r m u e
  rw [hhit] at hbo
  have hnneg : (BitVec.ofNat 64 i).sshiftRight 63 = 0 := by
    have : BitVec.ofNat 64 i < 8#64 := by simp [BitVec.lt_def]; omega
    bv_decide
  simp only [Words.«(buffer)», Words.«(buffer)».code, thread, run, List.length_cons, List.length_nil,
    Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hqb, Prim.dup, hbo, Prim.zless, Prim.un, hnneg, ite_true, ite_false,
    Words.«nip», Words.«nip».code, Prim.swap, Prim.drop,
    Words.«last-buf», Words.«last-buf».code, Prim.upfetch, Prim.plus, Prim.bin, Prim.store,
    Words.buf, Words.buf.code, Words.«b/buf», pushConst, Prim.star, Words.buffers]
  rfl

/-- **Compiled `(block)` cache hit:** when `blk` is valid and already cached in slot `i < 8`,
`(block)` returns `buf i` directly without calling `blk-read`. -/
theorem block_hit_no_read (blk : Cell) (i : Nat) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hmnt : rd m Words.«mounted».val 8 ≠ 0)
    (hin : blk.toNat < (rd m Words.«#blocks».val 8).toNat)
    (hi : i < 8)
    (hhit : (List.range 8).find? (fun k => rd m ((BitVec.ofNat 64 k <<< 3) + Words.«buf-blocks».val) 8 == blk) = some i) :
    Words.«(block)» ⟨blk :: s, r, m, u, e⟩ =
      .ok ⟨(BitVec.ofNat 64 i * 1024#64 + Words.buffers.val) :: s, r,
           wr m (Words.«last-buf».off + u) 8 (BitVec.ofNat 64 i), u, e⟩ := by
  have hbo := buf_of_spec blk (blk :: s) r m u e
  rw [hhit] at hbo
  have hnneg : (BitVec.ofNat 64 i).sshiftRight 63 = 0 := by
    have : BitVec.ofNat 64 i < 8#64 := by simp [BitVec.lt_def]; omega
    bv_decide
  have hbuf := buffer_hit_ok blk i s r m u e hmnt hin hi hhit
  simp only [Words.«(block)», Words.«(block)».code, thread, run, List.length_cons, List.length_nil,
    Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Prim.dup, hbo, Prim.zless, Prim.un, hnneg, ite_true, hbuf]

/-- **Compiled `(block)` read-failure invalidation:** when `blk-read` throws a catchable
error code `errCode` (e.g. `-33`), `(block)` (from PC 10 after `(buffer)` and `data-disk @`)
invalidates `buf-blocks[last-buf] := -1` BEFORE re-throwing `errCode`, so a failed or partial
disk read NEVER leaves stale/corrupt data cached as valid. -/
theorem block_miss_read_fail_invalidates (disk blk bufAddr : Cell) (s r : List Cell)
    (m m' : Mem) (u : Cell) (e e' : Nat) (errCode : Cell) (hne0 : errCode ≠ 0#64)
    (hfail : dispatch (wordAddr "blk-read") ⟨disk :: blk :: bufAddr :: blk :: s, r, m, u, e⟩ =
      .error ⟨.throw errCode, m', e'⟩) :
    run Words.«(block)».code 15 10 ⟨disk :: blk :: bufAddr :: blk :: s, r, m, u, e⟩ =
      .error ⟨.throw errCode,
        wr m' (((rd m' (Words.«last-buf».off + u) 8) <<< 3) + Words.«buf-blocks».val) 8
          18446744073709551615#64, e'⟩ := by
  have hcode : (Err.throw errCode).code = some errCode := by simp [Err.code, hne0]
  have hne0' : errCode ≠ 0 := hne0
  simp only [Words.«(block)».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
    catchM, hfail, hcode, Words.«?dup», Words.«?dup».code, thread, List.length_cons, List.length_nil,
    Nat.reduceAdd, Prim.dup, hne0', ite_false,
    Words.«nip», Words.«nip».code, Prim.swap, Prim.drop,
    Words.«last-buf», Words.«last-buf».code, Prim.upfetch, Prim.plus, Prim.bin, Prim.fetch,
    Words.«'blk», Words.«'blk».code, Words.cells, Words.cells.code, Prim.lshift,
    Words.«buf-blocks», pushConst, Prim.store, throwM,
    show (3#64 : Cell).toNat % 64 = 3 from rfl,
    List.length_cons, List.range_succ_eq_map, List.map_cons]
  rfl

/-! ## 2. Compiled `(record!)` protocol refinement -/

/-- Oversized records (`len > 1000`) immediately throw `-274` with no memory writes. -/
theorem record_put_oversized_throws (addr len n : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hbig : len.toNat > 1000) :
    Words.«(record!)» ⟨n :: len :: addr :: s, r, m, u, e⟩ =
      .error ⟨.throw 18446744073709551342#64, m, e⟩ := by
  have hlt : BitVec.ult 1000#64 len = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; exact hbig
  simp [forth, hlt]

/-- When `len ≤ 1000` and `unsynced ≠ 0`, `(record!)` calls `sync` (at PC 9)
BEFORE reading `copy-seq` or writing any buffer (DECISIONS.md #118). -/
theorem record_put_syncs_when_unsynced (addr len n : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hok : len.toNat ≤ 1000) (huns : rd m Words.«unsynced».val 8 ≠ 0) :
    Words.«(record!)».code[9]? = some (.call Words.«sync») ∧
    ∀ k, run Words.«(record!)».code (k + 7) 0 ⟨n :: len :: addr :: s, r, m, u, e⟩ =
      run Words.«(record!)».code k 9 ⟨n :: len :: addr :: s, r, m, u, e⟩ := by
  have hlt : BitVec.ult 1000#64 len = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, show (1000#64 : Cell).toNat = 1000 from rfl]; omega
  have huns' : rd m Words.«unsynced».val 8 ≠ 0#64 := huns
  refine ⟨rfl, fun k => ?_⟩
  simp [forth, hlt, huns']

/-- When `len ≤ 1000` and `unsynced = 0`, `(record!)` skips `sync` and steps directly
to PC 10 (`copy-seq` on `n`). -/
theorem record_put_skips_sync_when_synced (addr len n : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hok : len.toNat ≤ 1000) (hsync : rd m Words.«unsynced».val 8 = 0) :
    Words.«(record!)».code[10]? = some (.call Prim.dup) ∧
    Words.«(record!)».code[11]? = some (.call Words.«copy-seq») ∧
    ∀ k, run Words.«(record!)».code (k + 7) 0 ⟨n :: len :: addr :: s, r, m, u, e⟩ =
      run Words.«(record!)».code k 10 ⟨n :: len :: addr :: s, r, m, u, e⟩ := by
  have hlt : BitVec.ult 1000#64 len = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, show (1000#64 : Cell).toNat = 1000 from rfl]; omega
  have hsync' : rd m Words.«unsynced».val 8 = 0#64 := hsync
  refine ⟨rfl, rfl, fun k => ?_⟩
  simp [forth, hlt, hsync']

/-- After `copy-seq` on `n` and `n + 1` (at PC 15 of `(record!)`), `(record!)`
computes the next sequence number and targets the **older** copy, then calls
`['] fill-copy blocks-lock locked` followed by `sync` — matching `OS4.Records.write`. -/
theorem record_put_picks_older_copy (addr len n s0 s1 : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (h0 : s0.toNat < 2^63) (h1 : s1.toNat < 2^63) :
    Words.«(record!)».code.drop 26 =
      [.lit (wordAddr "fill-copy"), .call Words.«blocks-lock», .call Words.«locked», .call Words.«sync», .exit] ∧
    ∀ k,
      (s0.toNat < s1.toNat →
        run Words.«(record!)».code (k + 7) 15 ⟨s1 :: s0 :: n :: len :: addr :: s, r, m, u, e⟩ =
          run Words.«(record!)».code k 26 ⟨n :: (s1 + 1#64) :: len :: addr :: s, r, m, u, e⟩) ∧
      (¬ s0.toNat < s1.toNat →
        run Words.«(record!)».code (k + 7) 15 ⟨s1 :: s0 :: n :: len :: addr :: s, r, m, u, e⟩ =
          run Words.«(record!)».code k 26 ⟨(n + 1#64) :: (s0 + 1#64) :: len :: addr :: s, r, m, u, e⟩) := by
  refine ⟨rfl, fun k => ⟨fun hlt => ?_, fun hnlt => ?_⟩⟩
  · have hnew := newer_iff_lt s0 s1 h0 h1 (s1 :: s0 :: n :: len :: addr :: s) r m u e
    rw [if_pos hlt] at hnew
    have hns := next_seq_small s1 h1 (n :: len :: addr :: s) r m u e
    simp only [Words.«(record!)».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.«2dup», Words.«2dup».code, thread, List.length_cons, List.length_nil, Nat.reduceAdd,
      Prim.over, hnew, Words.«nip», Words.«nip».code, Prim.swap, Prim.drop, hns,
      show (18446744073709551615#64 : Cell) ≠ 0 by decide, ite_false]
  · have hnew := newer_iff_lt s0 s1 h0 h1 (s1 :: s0 :: n :: len :: addr :: s) r m u e
    rw [if_neg hnlt] at hnew
    have hns := next_seq_small s0 h0 (n :: len :: addr :: s) r m u e
    simp only [Words.«(record!)».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.«2dup», Words.«2dup».code, thread, List.length_cons, List.length_nil, Nat.reduceAdd,
      Prim.over, hnew, Prim.drop, hns, Prim.swap, Words.«1+», Words.«1+».code, Prim.plus,
      Prim.bin, show (0#64 : Cell) = 0 from rfl, ite_true]
    rfl

/-! ## 3. Compiled `(record@)` protocol refinement -/

/-- When both copies have sequence number `0` (no valid copy), `(record@)` returns `-1`
with zero memory writes. -/
theorem record_get_none (addr max n : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    run Words.«(record@)».code 10 5 ⟨0#64 :: 0#64 :: n :: max :: addr :: s, r, m, u, e⟩ =
      .ok ⟨18446744073709551615#64 :: s, r, m, u, e⟩ := by
  simp [forth]

/-- When at least one copy is valid (`s0 ≠ 0 ∨ s1 ≠ 0`), `(record@)` selects block
`n + 1` if `s0 < s1` and block `n` otherwise — matching `OS4.Records.read` — and
steps to PC 17 (`block`). -/
theorem record_get_picks_newer_copy (addr max n s0 s1 : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (h0 : s0.toNat < 2^63) (h1 : s1.toNat < 2^63) (hvalid : s0 ≠ 0 ∨ s1 ≠ 0) :
    Words.«(record@)».code[17]? = some (.call Words.«block») ∧
    ∀ k,
      (s0.toNat < s1.toNat →
        run Words.«(record@)».code (k + 7) 5 ⟨s1 :: s0 :: n :: max :: addr :: s, r, m, u, e⟩ =
          run Words.«(record@)».code k 17 ⟨(n + 1#64) :: max :: addr :: s, r, m, u, e⟩) ∧
      (¬ s0.toNat < s1.toNat →
        run Words.«(record@)».code (k + 6) 5 ⟨s1 :: s0 :: n :: max :: addr :: s, r, m, u, e⟩ =
          run Words.«(record@)».code k 17 ⟨n :: max :: addr :: s, r, m, u, e⟩) := by
  have hor_nz : (s0 ||| s1) ≠ 0 := by
    rcases hvalid with h | h <;> bv_decide
  refine ⟨rfl, fun k => ⟨fun hlt => ?_, fun hnlt => ?_⟩⟩
  · have hnew := newer_iff_lt s0 s1 h0 h1 (n :: max :: addr :: s) r m u e
    rw [if_pos hlt] at hnew
    simp only [Words.«(record@)».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.«2dup», Words.«2dup».code, thread, List.length_cons, List.length_nil, Nat.reduceAdd,
      Prim.over, Prim.or, Prim.zequal, Prim.bin, Prim.un, flag, beq_iff_eq, hor_nz, hnew,
      Words.«1+», Words.«1+».code, Prim.plus,
      show (18446744073709551615#64 : Cell) ≠ 0 by decide, ite_false, ite_true]
    rfl
  · have hnew := newer_iff_lt s0 s1 h0 h1 (n :: max :: addr :: s) r m u e
    rw [if_neg hnlt] at hnew
    simp only [Words.«(record@)».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.«2dup», Words.«2dup».code, thread, List.length_cons, List.length_nil, Nat.reduceAdd,
      Prim.over, Prim.or, Prim.zequal, Prim.bin, Prim.un, flag, beq_iff_eq, hor_nz, hnew,
      show (0#64 : Cell) = 0 from rfl, ite_false, ite_true]

/-! ## 3b. Compiled `copy-seq`, `fill-copy`, and `(record@)` tail -/

/-- **`copy-seq` rejects oversized length (`r.len > 1000`):** from PC 1 (after `block`
returns `buf`), if `r.len > 1000`, `copy-seq` immediately returns `0` with zero memory writes
and without calling `siphash`. -/
theorem copy_seq_len_oob_zero (buf : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hbig : (rd m (buf + Words.«r.len».off) 8).toNat > 1000) :
    run Words.«copy-seq».code 10 1 ⟨buf :: s, r, m, u, e⟩ = .ok ⟨0#64 :: s, r, m, u, e⟩ := by
  have hlt : BitVec.ult 1000#64 (rd m (buf + 16#64) 8) = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; exact hbig
  simp [forth, hlt]

/-- **`copy-seq` rejects corrupt/torn checksums:** when `r.len ≤ 1000` and `record-sum`
returns `sum ≠ r.check`, `copy-seq` returns `0` (so a torn write is never trusted!). -/
theorem copy_seq_bad_checksum_zero (buf sum : Cell) (s r : List Cell) (m m' : Mem)
    (u : Cell) (e e' : Nat)
    (hok : (rd m (buf + Words.«r.len».off) 8).toNat ≤ 1000)
    (hsum : Words.«record-sum» ⟨buf :: buf :: s, r, m, u, e⟩ = .ok ⟨sum :: buf :: s, r, m', u, e'⟩)
    (hne : sum ≠ rd m' (buf + Words.«r.check».off) 8) :
    run Words.«copy-seq».code 25 1 ⟨buf :: s, r, m, u, e⟩ = .ok ⟨0#64 :: s, r, m', u, e'⟩ := by
  have hlt : BitVec.ult Words.«/record».val (rd m (buf + Words.«r.len».off) 8) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, show (Words.«/record».val : Cell).toNat = 1000 from rfl]; omega
  simp only [Words.«copy-seq».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Prim.dup, Words.«r.len», Words.«r.len».code, thread, List.length_cons, List.length_nil,
    Nat.reduceAdd, Prim.plus, Prim.bin, Prim.fetch, Words.«/record», pushConst,
    Words.«u>», Words.«u>».code, Prim.swap, Prim.uless, flag, hlt, Bool.false_eq_true,
    show (0#64 : Cell) = 0 from rfl, ite_true, ite_false,
    hsum, Prim.over, Words.«r.check», Words.«r.check».code, Prim.equal,
    beq_iff_eq, hne, Prim.drop]

/-- **`copy-seq` accepts valid copies:** when `r.len ≤ 1000` and `record-sum` matches
`r.check`, `copy-seq` returns `r.seq`. -/
theorem copy_seq_valid (buf sum : Cell) (s r : List Cell) (m m' : Mem)
    (u : Cell) (e e' : Nat)
    (hok : (rd m (buf + Words.«r.len».off) 8).toNat ≤ 1000)
    (hsum : Words.«record-sum» ⟨buf :: buf :: s, r, m, u, e⟩ = .ok ⟨sum :: buf :: s, r, m', u, e'⟩)
    (heq : sum = rd m' (buf + Words.«r.check».off) 8) :
    run Words.«copy-seq».code 25 1 ⟨buf :: s, r, m, u, e⟩ =
      .ok ⟨rd m' (buf + Words.«r.seq».off) 8 :: s, r, m', u, e'⟩ := by
  have hlt : BitVec.ult Words.«/record».val (rd m (buf + Words.«r.len».off) 8) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, show (Words.«/record».val : Cell).toNat = 1000 from rfl]; omega
  simp only [Words.«copy-seq».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Prim.dup, Words.«r.len», Words.«r.len».code, thread, List.length_cons, List.length_nil,
    Nat.reduceAdd, Prim.plus, Prim.bin, Prim.fetch, Words.«/record», pushConst,
    Words.«u>», Words.«u>».code, Prim.swap, Prim.uless, flag, hlt, Bool.false_eq_true,
    show (0#64 : Cell) = 0 from rfl, show (-1 : Cell) ≠ 0 by decide,
    ite_true, ite_false, hsum, Prim.over, Words.«r.check», Words.«r.check».code, Prim.equal,
    beq_iff_eq, heq, Words.«r.seq», Words.«r.seq».code]

/-- **`fill-copy` rejects unwritable blocks BEFORE mutating any buffer (defect 39):**
- If `blk ≥ #blocks`, throws `-35` with zero memory writes.
- If `disk-ok = 0` (read-only disk), throws `-258` with zero memory writes.
- If `blk = 0` (disk header), throws `-259` with zero memory writes.
In all three cases, `(buffer)` is never called and no buffer is dirtied. -/
theorem fill_copy_rejects_before_mutating (addr len seq blk : Cell) (s r : List Cell)
    (m : Mem) (u : Cell) (e : Nat)
    (hmnt : rd m Words.«mounted».val 8 ≠ 0) :
    (¬ blk.toNat < (rd m Words.«#blocks».val 8).toNat →
      Words.«fill-copy» ⟨blk :: seq :: len :: addr :: s, r, m, u, e⟩ =
        .error ⟨.throw 18446744073709551581#64, m, e⟩) ∧
    (blk.toNat < (rd m Words.«#blocks».val 8).toNat → rd m Words.«disk-ok».val 8 = 0 →
      Words.«fill-copy» ⟨blk :: seq :: len :: addr :: s, r, m, u, e⟩ =
        .error ⟨.throw 18446744073709551358#64, m, e⟩) ∧
    (blk.toNat < (rd m Words.«#blocks».val 8).toNat → rd m Words.«disk-ok».val 8 ≠ 0 → blk = 0#64 →
      Words.«fill-copy» ⟨blk :: seq :: len :: addr :: s, r, m, u, e⟩ =
        .error ⟨.throw 18446744073709551357#64, m, e⟩) := by
  refine ⟨fun hoob => ?_, fun hin hro => ?_, fun hin hok h0 => ?_⟩
  · have hqb := qblock_oob_throws blk (seq :: len :: addr :: s) r m u e hmnt hoob
    simp only [Words.«fill-copy», Words.«fill-copy».code, thread, run, List.length_cons,
      List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ, hqb]
  · have hqb := qblock_ok blk (seq :: len :: addr :: s) r m u e hmnt hin
    have hqw := qwritable_readonly_throws blk (seq :: len :: addr :: s) r m u e hro
    simp only [Words.«fill-copy», Words.«fill-copy».code, thread, run, List.length_cons,
      List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ, hqb, hqw]
  · subst h0
    have hqb := qblock_ok 0#64 (seq :: len :: addr :: s) r m u e hmnt hin
    have hqw := qwritable_block0_throws (seq :: len :: addr :: s) r m u e hok
    simp only [Words.«fill-copy», Words.«fill-copy».code, thread, run, List.length_cons,
      List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ, hqb, hqw]

/-- **`fill-copy` writes header + payload + checksum and calls `(update)` (PC 3..exit):**
after `(buffer)` returns `buf`, `fill-copy` zero-fills `buf` (1024 bytes), writes
`r.seq := seq`, `r.len := len`, copies `len` bytes from `addr` to `buf + 24`, computes
`record-sum` and writes `r.check := sum`, and finally runs `(update)` (marking both
`buf-dirty[last-buf] := true` and `unsynced := true`). -/
theorem fill_copy_writes_and_updates (addr len seq buf sum : Cell) (s r : List Cell)
    (m mMove mSum : Mem) (u : Cell) (e eMove eSum : Nat)
    (m3 : Mem)
    (hm3 : m3 = wr (wr (Prim.fillM 1024 m buf 0#8) (buf + Words.«r.seq».off) 8 seq)
                    (buf + Words.«r.len».off) 8 len)
    (hmove : Words.move ⟨len :: (buf + Words.«r.data».off) :: addr :: s, buf :: r, m3, u, e⟩ =
      .ok ⟨s, buf :: r, mMove, u, eMove⟩)
    (hsum : Words.«record-sum» ⟨buf :: s, buf :: r, mMove, u, eMove⟩ =
      .ok ⟨sum :: s, buf :: r, mSum, u, eSum⟩)
    (mChk : Mem)
    (hmChk : mChk = wr mSum (buf + Words.«r.check».off) 8 sum)
    (hdisk : rd mChk Words.«disk-ok».val 8 ≠ 0)
    (hblk : rd mChk (((rd mChk (Words.«last-buf».off + u) 8) <<< 3) + Words.«buf-blocks».val) 8 ≠ 0) :
    let idx := rd mChk (Words.«last-buf».off + u) 8
    run Words.«fill-copy».code 25 3 ⟨buf :: seq :: len :: addr :: s, r, m, u, e⟩ =
      .ok ⟨s, r, wr (wr mChk ((idx <<< 3) + Words.«buf-dirty».val) 8 18446744073709551615#64)
                    Words.«unsynced».val 8 18446744073709551615#64, u, eSum⟩ := by
  intro idx
  have hfill : Prim.fill ⟨0 :: Words.«b/buf».val :: buf :: buf :: seq :: len :: addr :: s, r, m, u, e⟩ =
      .ok ⟨buf :: seq :: len :: addr :: s, r, Prim.fillM 1024 m buf 0#8, u, e⟩ := by
    simp only [Prim.fill, show (Words.«b/buf».val : Cell).toNat = 1024 from rfl,
               show (0 : Cell).setWidth 8 = 0#8 from rfl]
  have hupd : Words.«(update)» ⟨s, r, mChk, u, eSum⟩ =
      .ok ⟨s, r, wr (wr mChk ((idx <<< 3) + Words.«buf-dirty».val) 8 18446744073709551615#64)
                    Words.«unsynced».val 8 18446744073709551615#64, u, eSum⟩ := by
    have hdisk' : rd mChk Words.«disk-ok».val 8 ≠ 0#64 := hdisk
    have hblk' : rd mChk ((rd mChk (208#64 + u) 8 <<< 3) + Words.«buf-blocks».val) 8 ≠ 0#64 := hblk
    simp [forth, hdisk', hblk', idx]
  subst hm3 hmChk
  simp only [Words.«fill-copy».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Prim.dup, Words.«b/buf», pushConst, hfill,
    Words.tuck, Words.tuck.code, thread, List.length_cons, List.length_nil, Nat.reduceAdd,
    Prim.swap, Prim.over, Words.«r.seq», Words.«r.seq».code, Prim.plus, Prim.bin, Prim.store,
    Words.«2dup», Words.«2dup».code, Words.«r.len», Words.«r.len».code,
    Prim.tor, Prim.rfetch, Words.«r.data», Words.«r.data».code,
    hmove, hsum, Prim.rfrom, Words.«r.check», Words.«r.check».code, hupd]

/-- **`(record@)` buffer-overflow safety (tail from PC 18):** after `block` returns `buf`,
`(record@)` clamps the copy count to `n = min (min r.len 1000) max`, copies exact `n` bytes
from `buf + 24` (`r.data`) to `addr` via `move`, and returns `n` with `n ≤ 1000` and `n ≤ max`. -/
theorem record_get_clamps_copy_len (addr max buf : Cell) (s r : List Cell)
    (m m' : Mem) (u : Cell) (e e' : Nat)
    (n : Cell)
    (hn : n =
      let rlen := rd m (buf + Words.«r.len».off) 8
      let c1 := if BitVec.ult rlen Words.«/record».val then rlen else Words.«/record».val
      if BitVec.ult c1 max then c1 else max)
    (hmove : Words.move ⟨n :: addr :: (buf + Words.«r.data».off) :: s, n :: r, m, u, e⟩ =
      .ok ⟨s, n :: r, m', u, e'⟩) :
    n.toNat ≤ 1000 ∧ n.toNat ≤ max.toNat ∧
    run Words.«(record@)».code 16 18 ⟨buf :: max :: addr :: s, r, m, u, e⟩ =
      .ok ⟨n :: s, r, m', u, e'⟩ := by
  have hbound : n.toNat ≤ 1000 ∧ n.toNat ≤ max.toNat := by
    subst hn
    dsimp only
    by_cases h1 : BitVec.ult (rd m (buf + Words.«r.len».off) 8) Words.«/record».val = true
    · rw [if_pos h1]
      have h1' : (rd m (buf + Words.«r.len».off) 8).toNat < 1000 := by
        simp only [BitVec.ult, decide_eq_true_eq] at h1; exact h1
      by_cases h2 : BitVec.ult (rd m (buf + Words.«r.len».off) 8) max = true
      · rw [if_pos h2]
        simp only [BitVec.ult, decide_eq_true_eq] at h2
        exact ⟨by omega, by omega⟩
      · rw [if_neg h2]
        simp only [BitVec.ult, decide_eq_true_eq] at h2
        have h1000 : (Words.«/record».val : Cell).toNat = 1000 := rfl
        exact ⟨by omega, Nat.le_refl _⟩
    · rw [if_neg h1]
      by_cases h2 : BitVec.ult Words.«/record».val max = true
      · rw [if_pos h2]
        simp only [BitVec.ult, decide_eq_true_eq] at h2
        exact ⟨Nat.le_refl _, by omega⟩
      · rw [if_neg h2]
        simp only [BitVec.ult, decide_eq_true_eq] at h2
        have h1000 : (Words.«/record».val : Cell).toNat = 1000 := rfl
        exact ⟨by omega, Nat.le_refl _⟩
  refine ⟨hbound.1, hbound.2, ?_⟩
  have humin : ∀ (a b : Cell) (st : List Cell),
      Words.umin ⟨b :: a :: st, r, m, u, e⟩ =
        .ok ⟨(if BitVec.ult a b then a else b) :: st, r, m, u, e⟩ := by
    intro a b st
    cases h : BitVec.ult a b <;> simp [forth, h]
  have h1 := humin (rd m (buf + Words.«r.len».off) 8) Words.«/record».val (buf :: max :: addr :: s)
  have h2 := humin (if BitVec.ult (rd m (buf + Words.«r.len».off) 8) Words.«/record».val then rd m (buf + Words.«r.len».off) 8 else Words.«/record».val) max (buf :: addr :: s)
  have hn' : (if BitVec.ult (if BitVec.ult (rd m (buf + Words.«r.len».off) 8) Words.«/record».val then rd m (buf + Words.«r.len».off) 8 else Words.«/record».val) max
      then (if BitVec.ult (rd m (buf + Words.«r.len».off) 8) Words.«/record».val then rd m (buf + Words.«r.len».off) 8 else Words.«/record».val) else max) = n := hn.symm
  rw [hn'] at h2
  simp only [Words.«(record@)».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Prim.dup, Words.«r.len», Words.«r.len».code, thread, List.length_cons, List.length_nil,
    Nat.reduceAdd, Prim.plus, Prim.bin, Prim.fetch, Words.«/record», pushConst,
    h1, Words.rot, Words.rot.code, Prim.tor, Prim.swap, Prim.rfrom, h2,
    Words.«r.data», Words.«r.data».code, Prim.rfetch, hmove]

/-! ## 4. Compiled `blocks.fs` durability & dirty-flag ordering -/

/-- `write-buf` on a clean buffer (`buf-dirty[i] = 0`) is a pure no-op. -/
theorem write_buf_clean_noop (i : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hclean : rd m ((i <<< 3) + Words.«buf-dirty».val) 8 = 0) :
    Words.«write-buf» ⟨i :: s, r, m, u, e⟩ = .ok ⟨s, r, m, u, e⟩ := by
  have hclean' : rd m ((i <<< 3) + Words.«buf-dirty».val) 8 = 0#64 := hclean
  simp [forth, hclean']

/-- Helper: when all buffers `i..7` are clean (`buf-dirty[j] = 0`), `(save-buffers)` finishes
the loop with zero memory writes and zero disk calls. -/
private theorem save_buffers_clean_loop (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hclean : ∀ j : Nat, j < 8 → rd m ((BitVec.ofNat 64 j <<< 3) + Words.«buf-dirty».val) 8 = 0) :
    ∀ (rem i : Nat), i + rem = 8 → rem > 0 →
      ∃ fuel,
        run Words.«(save-buffers)».code fuel 3 ⟨s, BitVec.ofNat 64 i :: 8#64 :: r, m, u, e⟩ =
          .ok ⟨s, r, m, u, e⟩ := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro i hi _
    have hci : rd m ((BitVec.ofNat 64 i <<< 3) + Words.«buf-dirty».val) 8 = 0#64 := hclean i (by omega)
    have hwb := write_buf_clean_noop (BitVec.ofNat 64 i) s (BitVec.ofNat 64 i :: 8#64 :: r) m u e hci
    by_cases hlast : rem = 0
    · subst hlast
      have hi7 : i = 7 := by omega
      subst hi7
      refine ⟨4, ?_⟩
      simp only [Words.«(save-buffers)».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Prim.i, hwb, show (7#64 : Cell) + 1 = 8#64 by decide, ite_true]
    · have hi1 : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by bv_omega
      have hne8 : BitVec.ofNat 64 (i + 1) ≠ 8#64 := by bv_omega
      obtain ⟨f, hf⟩ := ih (i + 1) (by omega) (by omega)
      refine ⟨f + 3, ?_⟩
      have hstep : run Words.«(save-buffers)».code (f + 3) 3 ⟨s, BitVec.ofNat 64 i :: 8#64 :: r, m, u, e⟩ =
          run Words.«(save-buffers)».code f 3 ⟨s, BitVec.ofNat 64 (i + 1) :: 8#64 :: r, m, u, e⟩ := by
        simp only [Words.«(save-buffers)».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Prim.i, hwb, hi1, hne8, ite_false]
      rw [hstep, hf]

/-- **Compiled `(save-buffers)` on a clean cache:** when all 8 buffers are clean,
`(save-buffers)` terminates with `.ok` and performs zero writes. -/
theorem save_buffers_clean_noop (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hclean : ∀ j : Nat, j < 8 → rd m ((BitVec.ofNat 64 j <<< 3) + Words.«buf-dirty».val) 8 = 0) :
    Words.«(save-buffers)» ⟨s, r, m, u, e⟩ = .ok ⟨s, r, m, u, e⟩ := by
  obtain ⟨f, hf⟩ := save_buffers_clean_loop s r m u e hclean 8 0 rfl (by omega)
  apply loopThread_eq Words.«(save-buffers)».code _ (f + 3) _ _ (by simp [outOfFuel])
  have hinit : run Words.«(save-buffers)».code (f + 3) 0 ⟨s, r, m, u, e⟩ =
      run Words.«(save-buffers)».code f 3 ⟨s, 0#64 :: 8#64 :: r, m, u, e⟩ := by
    simp [forth]
  rw [hinit, hf]

/-- `write-buf` on a dirty buffer (`buf-dirty[i] ≠ 0`) calls `blk-write` at PC 12
and clears `buf-dirty[i] := 0` only at PC 16 (after `blk-write` succeeds). If
`blk-write` throws (e.g. `-34`), `buf-dirty[i]` is never cleared. -/
theorem write_buf_dirty_clears_only_after_write (i : Cell) :
    Words.«write-buf».code[12]? = some (.call Words.«blk-write») ∧
    Words.«write-buf».code.drop 13 =
      [.lit 0, .call Prim.swap, .call Words.«'dirty», .call Prim.store, .branch 19, .call Prim.drop, .exit] ∧
    (∀ (s' r' : List Cell) (m' : Mem) (u' : Cell) (e' : Nat),
      run Words.«write-buf».code 6 13 ⟨i :: s', r', m', u', e'⟩ =
        .ok ⟨s', r', wr m' ((i <<< 3) + Words.«buf-dirty».val) 8 0#64, u', e'⟩) := by
  refine ⟨rfl, rfl, fun s' r' m' u' e' => ?_⟩
  simp [forth]

/-- `(update)` sets BOTH `buf-dirty[last-buf] := true` AND `unsynced := true`
immediately after `?writable` succeeds. -/
theorem update_sets_dirty_and_unsynced (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hdisk : rd m Words.«disk-ok».val 8 ≠ 0)
    (hblk : rd m (((rd m (Words.«last-buf».off + u) 8) <<< 3) + Words.«buf-blocks».val) 8 ≠ 0) :
    let i := rd m (Words.«last-buf».off + u) 8
    Words.«(update)» ⟨s, r, m, u, e⟩ =
      .ok ⟨s, r, wr (wr m ((i <<< 3) + Words.«buf-dirty».val) 8 18446744073709551615#64)
                    Words.«unsynced».val 8 18446744073709551615#64, u, e⟩ := by
  intro i
  have hdisk' : rd m Words.«disk-ok».val 8 ≠ 0#64 := hdisk
  have hblk' : rd m ((rd m (208#64 + u) 8 <<< 3) + Words.«buf-blocks».val) 8 ≠ 0#64 := hblk
  simp [forth, hdisk', hblk', i]

/-- `(sync)` runs `(save-buffers)` at PC 0, `blk-flush` at PC 3, and clears
`unsynced := 0` ONLY at PC 4..6 after BOTH succeed. If either `(save-buffers)`
or `blk-flush` throws, `unsynced` is never cleared. -/
theorem sync_clears_unsynced_only_after_flush :
    Words.«(sync)».code =
      [.call Words.«(save-buffers)», .call Words.«data-disk», .call Prim.fetch,
       .call Words.«blk-flush», .call Words.«false», .call Words.«unsynced», .call Prim.store, .exit] ∧
    (∀ (s r : List Cell) (m : Mem) (u : Cell) (e : Nat),
      run Words.«(sync)».code 4 4 ⟨s, r, m, u, e⟩ =
        .ok ⟨s, r, wr m Words.«unsynced».val 8 0#64, u, e⟩) := by
  refine ⟨rfl, fun s r m u e => ?_⟩
  simp [forth]

/-! ## 5. New-player two-`sync` ordering (no dangling index entry after crash) -/

/-- Two-record state for the new-player ordering pattern (`docs/verification.md` V3):
a player record (`player`) and an index record (`idx`), where `newId` is the new
player's record payload and `idxVal` is the new index payload referencing `newId`. -/
structure NewPlayerSt where
  player : Records.St
  idx    : Records.St

/-- Step 1 of creating a new player: write the player record with `record!` (which
ends with `sync`). Only if Step 1 returns `true` (player record is now durable)
does Step 2 write the index record with `record!`. -/
def createPlayer (newId idxVal : Nat)
    (pw0 pw1 pf pg0 pg1 pg : Bool)
    (iw0 iw1 ifl ig0 ig1 ig : Bool)
    (st : NewPlayerSt) : NewPlayerSt × Bool :=
  match Records.put newId pw0 pw1 pf pg0 pg1 pg st.player with
  | (p1, false) => (⟨p1, st.idx⟩, false)
  | (p1, true) =>
    let (i1, ok) := Records.put idxVal iw0 iw1 ifl ig0 ig1 ig st.idx
    (⟨p1, i1⟩, ok)

/-- **New-player ordering theorem (V3):**
Suppose before `createPlayer`:
- both `player` and `idx` satisfy `Records.Inv`;
- the index does not yet reference `newId` (neither its durable nor pending/cached
  copy holds `idxVal`).
Then at **every** possible crash point during `createPlayer` (whether Step 1 fails,
Step 2 fails, or both succeed):
1. If a crash leaves the index readable as `idxVal`, then the player record is
   **guaranteed** to be durable and readable as `newId` (never a dangling index
   entry pointing at a missing player record!).
2. If `createPlayer` returns `true`, then after any crash BOTH the player record
   (`newId`) AND the index (`idxVal`) are durable and readable. -/
theorem new_player_no_dangling_index (newId idxVal : Nat)
    (pw0 pw1 pf pg0 pg1 pg iw0 iw1 ifl ig0 ig1 ig : Bool)
    (st : NewPlayerSt)
    (hpInv : ∃ sL Wp, Records.Inv sL Wp st.player)
    (hiInv : ∃ sI Wi, Records.Inv sI Wi st.idx)
    (hnoIdx : ∀ o0 o1, Records.Outcome st.idx.c0 o0 → Records.Outcome st.idx.c1 o1 →
      ∀ s, Records.read o0 o1 ≠ some (s, idxVal)) :
    let (st', ok) := createPlayer newId idxVal pw0 pw1 pf pg0 pg1 pg iw0 iw1 ifl ig0 ig1 ig st
    -- (1) No dangling index entry after any crash (whether createPlayer succeeded or failed):
    (∀ po0 po1 io0 io1,
      Records.Outcome st'.player.c0 po0 → Records.Outcome st'.player.c1 po1 →
      Records.Outcome st'.idx.c0 io0 → Records.Outcome st'.idx.c1 io1 →
      (∃ si, Records.read io0 io1 = some (si, idxVal)) →
      ∃ sp, Records.read po0 po1 = some (sp, newId)) ∧
    -- (2) Durability: if createPlayer returns true, both records survive any crash:
    (ok = true →
      ∀ po0 po1 io0 io1,
        Records.Outcome st'.player.c0 po0 → Records.Outcome st'.player.c1 po1 →
        Records.Outcome st'.idx.c0 io0 → Records.Outcome st'.idx.c1 io1 →
        (∃ sp, Records.read po0 po1 = some (sp, newId)) ∧
        (∃ si, Records.read io0 io1 = some (si, idxVal))) := by
  obtain ⟨sL, Wp, hp⟩ := hpInv
  obtain ⟨sI, Wi, hi⟩ := hiInv
  obtain ⟨sp, _, hputP_ok, _⟩ := Records.put_keeps newId pw0 pw1 pf pg0 pg1 pg hp
  dsimp only [createPlayer]
  cases hp_res : Records.put newId pw0 pw1 pf pg0 pg1 pg st.player with
  | mk p1 ok1 =>
    rw [hp_res] at hputP_ok
    cases ok1 with
    | false =>
      -- Step 1 failed: index was never touched, so it cannot read as `idxVal`
      refine ⟨fun po0 po1 io0 io1 _ _ hio0 hio1 ⟨si, hread⟩ => ?_, fun h => by cases h⟩
      exact absurd hread (hnoIdx io0 io1 hio0 hio1 si)
    | true =>
      -- Step 1 succeeded: `p1` is durable with `newId`!
      have hpDur := (hputP_ok rfl).2
      obtain ⟨si, _, hputI_ok, _⟩ := Records.put_keeps idxVal iw0 iw1 ifl ig0 ig1 ig hi
      cases hi_res : Records.put idxVal iw0 iw1 ifl ig0 ig1 ig st.idx with
      | mk i1 ok2 =>
        rw [hi_res] at hputI_ok
        refine ⟨fun po0 po1 _ _ hpo0 hpo1 _ _ _ => ?_, fun hok2 po0 po1 io0 io1 hpo0 hpo1 hio0 hio1 => ?_⟩
        · exact ⟨sp, hpDur po0 po1 hpo0 hpo1⟩
        · exact ⟨⟨sp, hpDur po0 po1 hpo0 hpo1⟩, ⟨si, (hputI_ok hok2).2 io0 io1 hio0 hio1⟩⟩

/-! ## 6. Concrete 8-Buffer Cache + Crash-Recoverable Disk Refinement (`CacheDisk` → `OS4.Records`)

Bridges the 8-slot block cache (`blocks.fs`) + multi-block disk with pending/torn writes
directly to `OS4.Records.St`, under the explicit SipHash integrity assumption (`docs/verification.md` V3). -/

/-- Abstract 1024-byte on-disk/in-buffer record block layout (`records.fs`):
`r.check` (offset 0), `r.seq` (offset 8), `r.len` (offset 16), `r.data` (offset 24..1023). -/
structure BlockData where
  check   : Nat
  seq     : Nat
  len     : Nat
  payload : Nat
  deriving DecidableEq

/-- What `copy-seq` decodes from a 1024-byte block given checksum function `sip`:
`len ≤ 1000`, `seq ≠ 0`, and `check = sip seq len payload` (matching `copy_seq_len_oob_zero`,
`copy_seq_bad_checksum_zero`, and `copy_seq_valid`). -/
def BlockData.decode (sip : Nat → Nat → Nat → Nat) (b : BlockData) : Records.Val :=
  if b.len ≤ 1000 ∧ b.seq ≠ 0 ∧ b.check = sip b.seq b.len b.payload then
    some (b.seq, b.payload)
  else
    none

/-- Construct a valid checksummed block (what `fill-copy` produces). -/
def BlockData.mkValid (sip : Nat → Nat → Nat → Nat) (seq len payload : Nat) : BlockData :=
  ⟨sip seq len payload, seq, len, payload⟩

theorem BlockData.decode_mkValid (sip : Nat → Nat → Nat → Nat) (seq len payload : Nat)
    (hlen : len ≤ 1000) (hseq : seq ≠ 0) :
    (BlockData.mkValid sip seq len payload).decode sip = some (seq, payload) := by
  simp [BlockData.decode, BlockData.mkValid, hlen, hseq]

/-- Concrete 8-slot block cache + multi-block disk with durable and pending (unflushed) writes. -/
structure CacheDisk where
  durable  : Nat → BlockData
  pending  : Nat → Option BlockData
  slots    : Fin 8 → Option (Nat × BlockData × Bool)  -- (blk, data, dirty)
  unsynced : Bool

/-- Cache well-formedness: no two buffer slots cache the same block number (maintained by `buf-of`). -/
def CacheDisk.NoDupSlots (d : CacheDisk) : Prop :=
  ∀ i j : Fin 8, ∀ b d1 fl1 d2 fl2,
    d.slots i = some (b, d1, fl1) → d.slots j = some (b, d2, fl2) → i = j

/-- Concrete lookup of block `blk` across the 8 buffer slots (mirrors `buf-of`). -/
def CacheDisk.slotOf (d : CacheDisk) (blk : Nat) : Option (BlockData × Bool) :=
  match (List.finRange 8).find? (fun i =>
    match d.slots i with
    | some (b, _, _) => b == blk
    | none => false) with
  | some i =>
    match d.slots i with
    | some (_, bd, fl) => some (bd, fl)
    | none => none
  | none => none

/-- Under `NoDupSlots`, if slot `i` holds `(blk, bd, fl)`, `slotOf d blk` returns `some (bd, fl)`. -/
theorem CacheDisk.slotOf_some {d : CacheDisk} (hnd : d.NoDupSlots) (i : Fin 8)
    (blk : Nat) (bd : BlockData) (fl : Bool) (h : d.slots i = some (blk, bd, fl)) :
    d.slotOf blk = some (bd, fl) := by
  unfold CacheDisk.slotOf
  have hmem_fin : ∀ x : Fin 8, x ∈ List.finRange 8 := by decide
  have hex : ∃ j ∈ List.finRange 8,
      (match d.slots j with | some (b, _, _) => b == blk | none => false) = true :=
    ⟨i, hmem_fin i, by simp [h]⟩
  cases hf : (List.finRange 8).find? (fun j =>
      match d.slots j with | some (b, _, _) => b == blk | none => false) with
  | none =>
    obtain ⟨j, hmem, hpred⟩ := hex
    have := List.find?_eq_none.mp hf j hmem
    simp [hpred] at this
  | some j =>
    have hpred := List.find?_some hf
    cases hj : d.slots j with
    | none => simp [hj] at hpred
    | some triple =>
      obtain ⟨b', bd', fl'⟩ := triple
      simp only [hj, beq_iff_eq] at hpred
      subst hpred
      have hij : j = i := hnd j i b' bd' fl' bd fl hj h
      subst hij
      rw [h] at hj
      injection hj with hpair
      injection hpair with _ hpair2
      injection hpair2 with hbd hfl
      subst hbd; subst hfl
      simp [h]

/-- If no slot holds `blk`, `slotOf d blk = none`. -/
theorem CacheDisk.slotOf_none {d : CacheDisk} (blk : Nat)
    (hnone : ∀ i : Fin 8, ∀ bd fl, d.slots i ≠ some (blk, bd, fl)) :
    d.slotOf blk = none := by
  unfold CacheDisk.slotOf
  have hfn : (List.finRange 8).find? (fun i =>
      match d.slots i with | some (b, _, _) => b == blk | none => false) = none := by
    rw [List.find?_eq_none]
    intro i _
    cases hi : d.slots i with
    | none => simp
    | some triple =>
      obtain ⟨b', bd', fl'⟩ := triple
      simp only [beq_iff_eq]
      intro hb
      subst hb
      exact hnone i bd' fl' hi
  rw [hfn]

/-- Abstraction of one block `blk` in `CacheDisk` to `Records.Copy`. -/
def CacheDisk.absCopy (sip : Nat → Nat → Nat → Nat) (d : CacheDisk) (blk : Nat) : Records.Copy where
  durable := (d.durable blk).decode sip
  pending := (d.pending blk).map (BlockData.decode sip)
  cache   := (d.slotOf blk).map (fun p => p.1.decode sip)
  dirty   := ((d.slotOf blk).map Prod.snd).getD false

/-- Abstraction of a record pair `(n, n+1)` in `CacheDisk` to `Records.St`. -/
def CacheDisk.absSt (sip : Nat → Nat → Nat → Nat) (d : CacheDisk) (n : Nat) : Records.St :=
  ⟨d.absCopy sip n, d.absCopy sip (n + 1), d.unsynced⟩

/-- Power-loss disk outcome for block `blk` under the **named SipHash integrity assumption**
(`docs/verification.md` V3): after a crash, block `blk` on disk is either its last durable
contents, or (if an unflushed write `p` was pending) either `p` or a torn block whose
SipHash check fails (`decode sip b = none`). -/
def CacheDisk.DiskCrashOutcome (sip : Nat → Nat → Nat → Nat) (d : CacheDisk)
    (blk : Nat) (b : BlockData) : Prop :=
  b = d.durable blk ∨
    (∃ p, d.pending blk = some p ∧ (b.decode sip = none ∨ b = p))

/-- **Crash-outcome refinement:** any concrete disk crash outcome refines `Records.Outcome`. -/
theorem CacheDisk.refines_crash_outcome (sip : Nat → Nat → Nat → Nat) (d : CacheDisk)
    (blk : Nat) (b : BlockData) (h : d.DiskCrashOutcome sip blk b) :
    Records.Outcome (d.absCopy sip blk) (b.decode sip) := by
  rcases h with rfl | ⟨p, hp, htorn | rfl⟩
  · exact .inl rfl
  · exact .inr ⟨by simp [CacheDisk.absCopy, hp], .inl htorn⟩
  · exact .inr ⟨by simp [CacheDisk.absCopy, hp], .inr (by simp [CacheDisk.absCopy, hp])⟩

/-- Concrete `write-buf` on slot `i`: if slot `i` is dirty and `blk-write` succeeds (`ok`),
writes the buffer to `pending` and clears `buf-dirty[i] := false`. -/
def CacheDisk.writeBuf (d : CacheDisk) (i : Fin 8) (ok : Bool) : CacheDisk :=
  match d.slots i with
  | some (blk, bd, true) =>
    if ok then
      { d with
        pending := fun b => if b = blk then some bd else d.pending b
        slots   := fun j => if j = i then some (blk, bd, false) else d.slots j }
    else d
  | _ => d

/-- Concrete `blk-flush` + `false unsynced !`: commits all pending writes to `durable`,
clears `pending`, and clears `unsynced := false`. -/
def CacheDisk.flush (d : CacheDisk) : CacheDisk :=
  { d with
    durable  := fun b => (d.pending b).getD (d.durable b)
    pending  := fun _ => none
    unsynced := false }

/-- Concrete `fill-copy` + `(update)` into slot `i` for block `blk`. -/
def CacheDisk.fillCopy (d : CacheDisk) (i : Fin 8) (blk : Nat) (bd : BlockData) : CacheDisk :=
  { d with
    slots    := fun j => if j = i then some (blk, bd, true) else d.slots j
    unsynced := true }

/-- **Refinement of `write-buf` (target block):** `CacheDisk.writeBuf` on slot `i` holding `blk`
refines `Records.wb ok` on `absCopy sip d blk`. -/
theorem CacheDisk.refines_writeBuf_hit (sip : Nat → Nat → Nat → Nat) (d : CacheDisk)
    (hnd : d.NoDupSlots) (i : Fin 8) (blk : Nat) (bd : BlockData) (fl : Bool) (ok : Bool)
    (hi : d.slots i = some (blk, bd, fl)) :
    (d.writeBuf i ok).absCopy sip blk = Records.wb ok (d.absCopy sip blk) := by
  have hsl : d.slotOf blk = some (bd, fl) := d.slotOf_some hnd i blk bd fl hi
  cases fl with
  | false =>
    simp [CacheDisk.writeBuf, hi, CacheDisk.absCopy, hsl, Records.wb]
  | true =>
    cases ok with
    | false =>
      simp [CacheDisk.writeBuf, hi, CacheDisk.absCopy, hsl, Records.wb]
    | true =>
      have hnd' : (d.writeBuf i true).NoDupSlots := by
        intro j1 j2 b d1 f1 d2 f2 h1 h2
        simp only [CacheDisk.writeBuf, hi, if_true] at h1 h2
        by_cases hj1 : j1 = i <;> by_cases hj2 : j2 = i
        · exact hj1.trans hj2.symm
        · subst hj1; simp only [if_true] at h1; simp only [hj2, if_false] at h2
          injection h1 with h1'; injection h1' with hb1 _
          subst hb1; exact hnd j1 j2 blk bd true d2 f2 hi h2
        · subst hj2; simp only [hj1, if_false] at h1; simp only [if_true] at h2
          injection h2 with h2'; injection h2' with hb2 _
          subst hb2; exact hnd j1 j2 blk d1 f1 bd true h1 hi
        · simp only [hj1, if_false] at h1; simp only [hj2, if_false] at h2
          exact hnd j1 j2 b d1 f1 d2 f2 h1 h2
      have hi' : (d.writeBuf i true).slots i = some (blk, bd, false) := by
        simp [CacheDisk.writeBuf, hi]
      have hsl' := (d.writeBuf i true).slotOf_some hnd' i blk bd false hi'
      have hdur : (d.writeBuf i true).durable blk = d.durable blk := by simp [CacheDisk.writeBuf, hi]
      have hpend : (d.writeBuf i true).pending blk = some bd := by simp [CacheDisk.writeBuf, hi]
      simp only [CacheDisk.absCopy, hsl, hsl', hdur, hpend, Records.wb, Records.view,
        Option.map_some, Option.getD_some, Bool.and_self, if_true]
      rfl

/-- **Refinement of `blk-flush`:** `CacheDisk.flush` refines `Records.fl` for EVERY block `blk`. -/
theorem CacheDisk.refines_flush (sip : Nat → Nat → Nat → Nat) (d : CacheDisk) (blk : Nat) :
    (d.flush).absCopy sip blk = Records.fl (d.absCopy sip blk) := by
  have hsl : d.flush.slotOf blk = d.slotOf blk := rfl
  have hpend : d.flush.pending blk = none := rfl
  cases hp : d.pending blk with
  | none =>
    have hdur : d.flush.durable blk = d.durable blk := by simp [CacheDisk.flush, hp]
    simp only [CacheDisk.absCopy, hsl, hpend, hdur, hp, Records.fl]
    rfl
  | some p =>
    have hdur : d.flush.durable blk = p := by simp [CacheDisk.flush, hp]
    simp only [CacheDisk.absCopy, hsl, hpend, hdur, hp, Records.fl]
    rfl

/-- **Refinement of `fill-copy`:** `CacheDisk.fillCopy` into slot `i` for `blk` (when no other
slot caches `blk`) refines `Records.fill (bd.decode sip)` on `absCopy sip d blk`. -/
theorem CacheDisk.refines_fillCopy (sip : Nat → Nat → Nat → Nat) (d : CacheDisk)
    (hnd : d.NoDupSlots) (i : Fin 8) (blk : Nat) (bd : BlockData)
    (hother : ∀ j : Fin 8, j ≠ i → ∀ bd' fl', d.slots j ≠ some (blk, bd', fl')) :
    (d.fillCopy i blk bd).absCopy sip blk = Records.fill (bd.decode sip) (d.absCopy sip blk) := by
  have hnd' : (d.fillCopy i blk bd).NoDupSlots := by
    intro j1 j2 b d1 f1 d2 f2 h1 h2
    simp only [CacheDisk.fillCopy] at h1 h2
    by_cases hj1 : j1 = i <;> by_cases hj2 : j2 = i
    · exact hj1.trans hj2.symm
    · subst hj1; simp only [if_true] at h1; simp only [hj2, if_false] at h2
      injection h1 with h1'; injection h1' with hb1 _; subst hb1
      exact absurd h2 (hother j2 hj2 d2 f2)
    · subst hj2; simp only [hj1, if_false] at h1; simp only [if_true] at h2
      injection h2 with h2'; injection h2' with hb2 _; subst hb2
      exact absurd h1 (hother j1 hj1 d1 f1)
    · simp only [hj1, if_false] at h1; simp only [hj2, if_false] at h2
      exact hnd j1 j2 b d1 f1 d2 f2 h1 h2
  have hi' : (d.fillCopy i blk bd).slots i = some (blk, bd, true) := by
    simp [CacheDisk.fillCopy]
  have hsl' := (d.fillCopy i blk bd).slotOf_some hnd' i blk bd true hi'
  have hdur : (d.fillCopy i blk bd).durable blk = d.durable blk := rfl
  have hpend : (d.fillCopy i blk bd).pending blk = d.pending blk := rfl
  simp only [CacheDisk.absCopy, hsl', hdur, hpend, Records.fill]
  rfl

/-! ## 7. Arbitrary Interleaved Operation + Power-Loss Sequence Theorem -/

/-- Any storage operation that can happen to a record's two copies between power losses:
- `put d w0 w1 f g0 g1 g`: `record!` with payload `d` and arbitrary write/flush failures;
- `evict0` / `evict1`: another task's `victim` evicting copy 0 or copy 1 (writing it back);
- `dropClean`: another task's `(empty-buffers)` or `(buffer)` reusing clean buffers. -/
inductive CrashOp where
  | put (d : Nat) (w0 w1 f g0 g1 g : Bool)
  | evict0
  | evict1
  | dropClean

/-- **Arbitrary-sequence crash-consistency induction theorem:**
Starting from ANY state satisfying `Records.Inv sL0 W0 st0`, after ANY finite sequence
`ops : List CrashOp` of `record!` calls (with arbitrary write/flush failures at every step)
interleaved with arbitrary concurrent task evictions and clean-buffer drops:
1. There exists a new durable sequence floor `sL ≥ sL0` and a set `W` of written values
   (every element of `W` is either in `W0` or was passed to a `CrashOp.put` in `ops`)
   such that `Records.Inv sL W st'` holds.
2. **Power-loss safety at any point:** for ANY crash outcomes `(o0, o1)` (arbitrary subset
   of pending writes kept, lost, or torn to `none`), `record@` (`Records.read o0 o1`)
   returns a value with sequence number `≥ sL` (no rollback past any completed `record!`)
   that is either `none` or in `W` (no garbage, no torn data). -/
theorem crash_consistency_sequence (ops : List CrashOp) :
    ∀ (sL0 : Nat) (W0 : Records.Val → Prop) (st0 : Records.St),
      Records.Inv sL0 W0 st0 →
      ∃ (st' : Records.St) (sL : Nat) (W : Records.Val → Prop),
        sL0 ≤ sL ∧
        (∀ v, W v → W0 v ∨ ∃ s d w0 w1 f g0 g1 g,
          CrashOp.put d w0 w1 f g0 g1 g ∈ ops ∧ v = some (s, d)) ∧
        Records.Inv sL W st' ∧
        (∀ o0 o1, Records.Outcome st'.c0 o0 → Records.Outcome st'.c1 o1 →
          sL ≤ Records.seqOf (Records.read o0 o1) ∧
          (Records.read o0 o1 = none ∨ W (Records.read o0 o1))) := by
  induction ops with
  | nil =>
    intro sL0 W0 st0 hinv
    exact ⟨st0, sL0, W0, Nat.le_refl _, fun v hv => .inl hv, hinv,
      fun o0 o1 h0 h1 => Records.crash_reads hinv h0 h1⟩
  | cons op rest ih =>
    intro sL0 W0 st0 hinv
    cases op with
    | put d w0 w1 f g0 g1 g =>
      obtain ⟨s, hsle, hok, hfail⟩ := Records.put_keeps d w0 w1 f g0 g1 g hinv
      cases hres : Records.put d w0 w1 f g0 g1 g st0 with
      | mk st1 ok =>
        rw [hres] at hok hfail
        cases ok with
        | true =>
          have hinv1 := (hok rfl).1
          obtain ⟨st', sL', W', hsle', hW', hinv', hcrash'⟩ := ih s (Records.Also W0 s d) st1 hinv1
          refine ⟨st', sL', W', Nat.le_trans hsle hsle', fun v hv => ?_, hinv', hcrash'⟩
          rcases hW' v hv with hA | ⟨s', d', a0, a1, af, b0, b1, bg, hmem, rfl⟩
          · rcases hA with h0 | rfl
            · exact .inl h0
            · exact .inr ⟨s, d, w0, w1, f, g0, g1, g, List.mem_cons_self, rfl⟩
          · exact .inr ⟨s', d', a0, a1, af, b0, b1, bg, List.mem_cons_of_mem _ hmem, rfl⟩
        | false =>
          have hinv1 := hfail rfl
          obtain ⟨st', sL', W', hsle', hW', hinv', hcrash'⟩ := ih sL0 (Records.Also W0 s d) st1 hinv1
          refine ⟨st', sL', W', hsle', fun v hv => ?_, hinv', hcrash'⟩
          rcases hW' v hv with hA | ⟨s', d', a0, a1, af, b0, b1, bg, hmem, rfl⟩
          · rcases hA with h0 | rfl
            · exact .inl h0
            · exact .inr ⟨s, d, w0, w1, f, g0, g1, g, List.mem_cons_self, rfl⟩
          · exact .inr ⟨s', d', a0, a1, af, b0, b1, bg, List.mem_cons_of_mem _ hmem, rfl⟩
    | evict0 =>
      have hinv1 := Records.evict0_keeps hinv
      obtain ⟨st', sL', W', hsle', hW', hinv', hcrash'⟩ := ih sL0 W0 _ hinv1
      refine ⟨st', sL', W', hsle', fun v hv => ?_, hinv', hcrash'⟩
      rcases hW' v hv with h0 | ⟨s', d', a0, a1, af, b0, b1, bg, hmem, rfl⟩
      · exact .inl h0
      · exact .inr ⟨s', d', a0, a1, af, b0, b1, bg, List.mem_cons_of_mem _ hmem, rfl⟩
    | evict1 =>
      have hinv1 := Records.evict1_keeps hinv
      obtain ⟨st', sL', W', hsle', hW', hinv', hcrash'⟩ := ih sL0 W0 _ hinv1
      refine ⟨st', sL', W', hsle', fun v hv => ?_, hinv', hcrash'⟩
      rcases hW' v hv with h0 | ⟨s', d', a0, a1, af, b0, b1, bg, hmem, rfl⟩
      · exact .inl h0
      · exact .inr ⟨s', d', a0, a1, af, b0, b1, bg, List.mem_cons_of_mem _ hmem, rfl⟩
    | dropClean =>
      have hinv1 := Records.drop_keeps hinv
      obtain ⟨st', sL', W', hsle', hW', hinv', hcrash'⟩ := ih sL0 W0 _ hinv1
      refine ⟨st', sL', W', hsle', fun v hv => ?_, hinv', hcrash'⟩
      rcases hW' v hv with h0 | ⟨s', d', a0, a1, af, b0, b1, bg, hmem, rfl⟩
      · exact .inl h0
      · exact .inr ⟨s', d', a0, a1, af, b0, b1, bg, List.mem_cons_of_mem _ hmem, rfl⟩

/-- **Empty-disk corollary:** starting from a fresh empty disk (`Records.start`), after ANY
sequence `ops : List CrashOp` of writes/failures/evictions and a power loss at ANY point,
every non-`none` record returned by `record@` is guaranteed to be a payload that was actually
passed to a `CrashOp.put` in `ops` (never uninitialized garbage or torn data). -/
theorem crash_consistency_from_empty (ops : List CrashOp) :
    ∃ (st' : Records.St) (sL : Nat),
      ∀ o0 o1, Records.Outcome st'.c0 o0 → Records.Outcome st'.c1 o1 →
        sL ≤ Records.seqOf (Records.read o0 o1) ∧
        (Records.read o0 o1 = none ∨
          ∃ s d w0 w1 f g0 g1 g,
            CrashOp.put d w0 w1 f g0 g1 g ∈ ops ∧ Records.read o0 o1 = some (s, d)) := by
  have hstart : Records.Inv 0 (fun v => v = none) Records.start := by
    simp [Records.Inv, Records.Holds, Records.Clean, Records.From, Records.start, Records.empty, Records.seqOf]
  obtain ⟨st', sL, W, _, hW, _, hcrash⟩ := crash_consistency_sequence ops 0 _ Records.start hstart
  refine ⟨st', sL, fun o0 o1 h0 h1 => ?_⟩
  obtain ⟨hseq, hval⟩ := hcrash o0 o1 h0 h1
  refine ⟨hseq, ?_⟩
  rcases hval with hnone | hw
  · exact .inl hnone
  · rcases hW _ hw with hnone | hex
    · exact .inl hnone
    · exact .inr hex

/-! ## 8. Generalized Multi-Record Ordered Dependency Chain (`ordered_chain_no_dangling`) -/

/-- One record step in a multi-record ordered dependency chain (generalizing `createPlayer`
from 2 records to any `k` records). -/
structure ChainStep where
  st     : Records.St
  newVal : Nat
  w0     : Bool
  w1     : Bool
  f      : Bool
  g0     : Bool
  g1     : Bool
  g      : Bool

/-- Execute a dependency chain sequentially with `record!`, stopping at the first failure
and leaving all later records untouched. -/
def runChain : List ChainStep → List Records.St × Bool
  | [] => ([], true)
  | step :: rest =>
    match Records.put step.newVal step.w0 step.w1 step.f step.g0 step.g1 step.g step.st with
    | (st1, false) => (st1 :: rest.map ChainStep.st, false)
    | (st1, true) =>
      let (rest', ok) := runChain rest
      (st1 :: rest', ok)

/-- **Generalized multi-record ordered dependency theorem:**
Given ANY chain of `k` dependent records written in order with `record!` (each ending in `sync`):
1. If `runChain` returns `true`, then after ANY crash EVERY record `i < k` is durable and
   readable as its `newVal`.
2. At **every** crash point (whether `runChain` succeeded or failed midway): if ANY later
   record `j` is readable after a crash as its `newVal`, then EVERY earlier dependency
   record `i < j` is **guaranteed** to be durable and readable as its `newVal`! -/
theorem ordered_chain_no_dangling :
    ∀ (chain : List ChainStep),
      (∀ step ∈ chain, ∃ sL W, Records.Inv sL W step.st) →
      (∀ step ∈ chain, ∀ o0 o1,
        Records.Outcome step.st.c0 o0 → Records.Outcome step.st.c1 o1 →
        ∀ s, Records.read o0 o1 ≠ some (s, step.newVal)) →
      let (sts, ok) := runChain chain
      sts.length = chain.length ∧
      (ok = true →
        ∀ (i : Nat) (hi : i < chain.length) (hi' : i < sts.length),
          ∀ o0 o1, Records.Outcome sts[i].c0 o0 → Records.Outcome sts[i].c1 o1 →
            ∃ s, Records.read o0 o1 = some (s, chain[i].newVal)) ∧
      (∀ (i j : Nat) (hi : i < chain.length) (hj : j < chain.length)
         (hi' : i < sts.length) (hj' : j < sts.length),
        i < j →
        (∃ o0 o1 s, Records.Outcome sts[j].c0 o0 ∧ Records.Outcome sts[j].c1 o1 ∧
          Records.read o0 o1 = some (s, chain[j].newVal)) →
        ∀ po0 po1, Records.Outcome sts[i].c0 po0 → Records.Outcome sts[i].c1 po1 →
          ∃ sp, Records.read po0 po1 = some (sp, chain[i].newVal)) := by
  intro chain
  induction chain with
  | nil =>
    intro _ _
    simp [runChain]
  | cons step rest ih =>
    intro hInv hFresh
    obtain ⟨sL, W, hstInv⟩ := hInv step List.mem_cons_self
    obtain ⟨sp, _, hput_ok, _⟩ := Records.put_keeps step.newVal step.w0 step.w1 step.f step.g0 step.g1 step.g hstInv
    dsimp only [runChain]
    cases hres : Records.put step.newVal step.w0 step.w1 step.f step.g0 step.g1 step.g step.st with
    | mk st1 ok1 =>
      rw [hres] at hput_ok
      cases ok1 with
      | false =>
        dsimp only
        refine ⟨by simp, (fun h => by cases h), fun i j hi hj hi' hj' hij hex => ?_⟩
        -- j > i ≥ 0, so j = j' + 1; record j was never touched, contradicting hFresh
        cases j with
        | zero => omega
        | succ j' =>
          obtain ⟨o0, o1, s, ho0, ho1, hread⟩ := hex
          simp only [List.getElem_cons_succ, List.getElem_map] at ho0 ho1 hread
          have hmem : rest[j']'(Nat.lt_of_succ_lt_succ hj) ∈ step :: rest :=
            List.mem_cons_of_mem _ (List.getElem_mem _)
          exact absurd hread (hFresh _ hmem o0 o1 ho0 ho1 s)
      | true =>
        dsimp only
        have hDur1 := (hput_ok rfl).2
        have hInvRest : ∀ s ∈ rest, ∃ sL W, Records.Inv sL W s.st :=
          fun s hs => hInv s (List.mem_cons_of_mem _ hs)
        have hFreshRest : ∀ s ∈ rest, ∀ o0 o1,
            Records.Outcome s.st.c0 o0 → Records.Outcome s.st.c1 o1 →
            ∀ seq, Records.read o0 o1 ≠ some (seq, s.newVal) :=
          fun s hs => hFresh s (List.mem_cons_of_mem _ hs)
        have ih' := ih hInvRest hFreshRest
        cases hrc : runChain rest with
        | mk rest' ok' =>
          rw [hrc] at ih'
          obtain ⟨hlen, hall, hord⟩ := ih'
          refine ⟨by simp [hlen], fun hok i hi hi' o0 o1 ho0 ho1 => ?_,
                  fun i j hi hj hi' hj' hij hex po0 po1 hpo0 hpo1 => ?_⟩
          · cases i with
            | zero =>
              simp only [List.getElem_cons_zero] at ho0 ho1 ⊢
              exact ⟨sp, hDur1 o0 o1 ho0 ho1⟩
            | succ i' =>
              simp only [List.getElem_cons_succ] at ho0 ho1 ⊢
              exact hall hok i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi') o0 o1 ho0 ho1
          · cases i with
            | zero =>
              simp only [List.getElem_cons_zero] at hpo0 hpo1 ⊢
              exact ⟨sp, hDur1 po0 po1 hpo0 hpo1⟩
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hex hpo0 hpo1 ⊢
                exact hord i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hi') (Nat.lt_of_succ_lt_succ hj')
                  (Nat.lt_of_succ_lt_succ hij) hex po0 po1 hpo0 hpo1

end OS4.RecordCrash
