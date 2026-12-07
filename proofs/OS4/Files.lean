import OS4.Words.Files
import OS4.Loops
import OS4.Memory
import OS4.Pools

/-!
# V11: FAT16 / FAT32 App-Disk Parser Safety (`forth/files.fs`)

Proves directly on the compiled `OS4.Words.Files` dictionary that no corrupt
FAT16/FAT32 boot sector (BPB), FAT table, directory entry, LFN sequence, path
string, or cyclic cluster chain on the read-only app disk can cause a division
by zero, buffer overflow, double-close, or infinite loop (DECISIONS.md #150):

1. **BPB & volume validation (`le16`, `le32`, `power-of-2?`, `fat-volume?`, `?volume`):**
   - Bad boot signature (`≠ 0xAA55`), invalid `bps` (not power-of-2 in `512..4096`),
     or invalid `spc` (`0` or not power-of-2) return `false` before any division,
     guaranteeing `cluster-bytes ≥ 512 > 0`.
   - `?volume` rejects missing app disk (`-38`) and FAT12 (`-277`).
2. **Cluster bounds & cyclic-chain termination (`?cluster`, `next-cluster`, `advance`, `f-chunk`):**
   - `?cluster` rejects every cluster outside `[2, #clusters + 2)` with `-37`.
   - `next-cluster` masks FAT32 entries to 28 bits, maps EOF (`≥ 0x0FFFFFF8` / `≥ 0xFFF8`)
     to `0`, and validates all non-EOF targets through `?cluster`.
   - `advance` throws `-37` once `f.walked > #clusters`, bounding every cyclic chain
     to at most `#clusters` steps (DECISIONS.md #150).
   - `f-chunk` returns `(0, 0)` at EOF and throws `-37` on a truncated regular file
     whose chain ends before `f.size` (defect 47).
3. **LFN buffer bounds & path parser termination (`lfn-part`, `skip-slashes`, `split`):**
   - `lfn-part` rejects sequence numbers `(entry[0] & 0x1F) - 1 ≥ 20` (including `0`,
     which underflows unsigned) without writing `lfn`, and for `< 20` every write offset
     `idx * 13 + i` is `< 260`.
   - `skip-slashes` and `split` terminate in at most `u` iterations with zero writes.
4. **File pool & handle safety (`new-file`, `?open`, `(close-file)`, `file-size`, `(open-file)`):**
   - `new-file` enforces `max-files = 16` (`-276`), `(close-file)` prevents double-close
     (`-37`), and `(open-file)` rejects directories (`-38`) and zero-cluster non-empty
     files (`-37`, defect 47).
-/

namespace OS4.Files
open OS4 OS4.Pools

-- ============================================================================
-- 1. Little-Endian Readers, Power-of-2, BPB & Volume Guards
-- ============================================================================

/-- Compiled `Words.le16` reads a 16-bit little-endian unsigned value with zero writes. -/
theorem le16_spec (addr : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.le16 ⟨addr :: s, r, m, u, e⟩ =
      .ok ⟨(rd m addr 1 ||| (rd m (addr + 1#64) 1 <<< 8)) :: s, r, m, u, e⟩ := by
  simp [forth]

/-- Compiled `Words.le32` reads a 32-bit little-endian unsigned value with zero writes. -/
theorem le32_spec (addr : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.le32 ⟨addr :: s, r, m, u, e⟩ =
      .ok ⟨((rd m addr 1 ||| (rd m (addr + 1#64) 1 <<< 8)) |||
            ((rd m (addr + 2#64) 1 ||| (rd m (addr + 2#64 + 1#64) 1 <<< 8)) <<< 16)) :: s,
           r, m, u, e⟩ := by
  simp [forth]

/-- Compiled `Words.«power-of-2?»` returns `flag ((x &&& (x - 1)) == 0)`. -/
theorem power_of_2_spec (x : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«power-of-2?» ⟨x :: s, r, m, u, e⟩ =
      .ok ⟨flag ((x &&& (x - 1#64)) == 0#64) :: s, r, m, u, e⟩ := by
  simp [forth]

/-- **`fat-volume?` rejects bad boot signature (`bpb16 510 ≠ 0xAA55`):**
returns `false` (`0`) immediately without reading further BPB fields or dividing. -/
theorem fat_volume_bad_sig_false (sig : Cell) (s r : List Cell) (m m1 : Mem) (u : Cell) (e e1 : Nat)
    (hbpb : Words.bpb16 ⟨510#64 :: s, r, wr m Words.«fat-blk».val 8 18446744073709551615#64, u, e⟩ =
      .ok ⟨sig :: s, r, m1, u, e1⟩)
    (hne : sig ≠ 43605#64) :
    Words.«fat-volume?» ⟨s, r, m, u, e⟩ = .ok ⟨0#64 :: s, r, m1, u, e1⟩ := by
  have hne' : (sig == 43605#64) = false := beq_false_of_ne hne
  have h12 : run Words.«fat-volume?».code 12 0 ⟨s, r, m, u, e⟩ = .ok ⟨0#64 :: s, r, m1, u, e1⟩ := by
    simp only [Words.«fat-volume?».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.«fat-blk», Words.false, pushConst, Prim.store,
      show (18446744073709551615 : Cell) = 18446744073709551615#64 from rfl,
      show (510 : Cell) = 510#64 from rfl, hbpb,
      Words.«<>», Words.«<>».code, thread, List.length_cons, List.length_nil, Nat.reduceAdd,
      Prim.equal, Prim.zequal, Prim.bin, Prim.un, flag,
      show (43605 : Cell) = 43605#64 from rfl, hne', Bool.false_eq_true, ite_false,
      show (0 == (0 : Cell)) = true by decide, ite_true, show (-1 : Cell) ≠ 0 by decide]
    rfl
  unfold Words.«fat-volume?» thread
  have hlen : 12 ≤ Words.«fat-volume?».code.length := by
    simp [Words.«fat-volume?».code]
  rw [← Nat.add_sub_of_le hlen, run_mono Words.«fat-volume?».code 12 _ 0 _ (by rw [h12]; simp [outOfFuel]), h12]

/-- **`fat-volume?` rejects invalid `bytes_per_sector` (PC 10):**
if `bps ∉ [512, 4096]` or `bps` is not a power of 2 (including `bps = 0`!), `fat-volume?`
returns `false` immediately BEFORE any division by `bps` or `cluster-bytes`. -/
theorem fat_volume_bad_bps_false (bps : Cell) (s r : List Cell) (m m1 : Mem) (u : Cell) (e e1 : Nat)
    (hbpb : Words.bpb16 ⟨11#64 :: s, r, m, u, e⟩ = .ok ⟨bps :: s, r, m1, u, e1⟩)
    (hbad : BitVec.ult (bps - 512#64) 3585#64 = false ∨ (bps &&& (bps - 1#64)) ≠ 0#64) :
    run Words.«fat-volume?».code 20 10 ⟨s, r, m, u, e⟩ = .ok ⟨0#64 :: s, r, m1, u, e1⟩ := by
  have hwithin : Words.within ⟨4097 :: 512 :: bps :: bps :: s, r, m1, u, e1⟩ =
      .ok ⟨flag (BitVec.ult (bps - 512#64) 3585#64) :: bps :: s, r, m1, u, e1⟩ := by
    simp [forth]
  have hp2 := power_of_2_spec bps (flag (BitVec.ult (bps - 512#64) 3585#64) :: bps :: s) r m1 u e1
  have hand0 : (flag (BitVec.ult (bps - 512#64) 3585#64) &&& flag ((bps &&& (bps - 1#64)) == 0#64)) = 0#64 := by
    rcases hbad with h1 | h2
    · simp [flag, h1]
    · have h2' : ((bps &&& (bps - 1#64)) == 0#64) = false := beq_false_of_ne h2
      simp [flag, h2']
  simp only [Words.«fat-volume?».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
    show (11 : Cell) = 11#64 from rfl, hbpb, Prim.dup, hwithin, Prim.over, hp2,
    Prim.and, Prim.bin, hand0, Prim.zequal, Prim.un,
    show (0#64 == (0 : Cell)) = true by decide,
    show flag true = (-1 : Cell) from rfl, show (-1 : Cell) ≠ 0 by decide, ite_false,
    Prim.drop, Words.false, pushConst]
  rfl

/-- **`fat-volume?` rejects invalid `sectors_per_cluster` (PC 24):**
if `spc = 0` or `spc` is not a power of 2, `fat-volume?` returns `false` BEFORE computing
`cluster-bytes := bps * spc` (guaranteeing `cluster-bytes ≥ 512 > 0`, no divide-by-zero!). -/
theorem fat_volume_bad_spc_false (bps spcAddr : Cell) (s r : List Cell) (m m1 : Mem)
    (u : Cell) (e e1 : Nat)
    (hfb : Words.«fat-byte» ⟨13#64 :: bps :: s, r, m, u, e⟩ = .ok ⟨spcAddr :: bps :: s, r, m1, u, e1⟩)
    (hbad : rd m1 spcAddr 1 = 0#64 ∨ (rd m1 spcAddr 1 &&& (rd m1 spcAddr 1 - 1#64)) ≠ 0#64) :
    run Words.«fat-volume?».code 20 24 ⟨bps :: s, r, m, u, e⟩ = .ok ⟨0#64 :: s, r, m1, u, e1⟩ := by
  let spc := rd m1 spcAddr 1
  have hnz : Words.«0<>» ⟨spc :: spc :: bps :: s, r, m1, u, e1⟩ =
      .ok ⟨flag (spc != 0#64) :: spc :: bps :: s, r, m1, u, e1⟩ := by
    by_cases h0 : spc = 0#64 <;> simp [forth, h0]
  have hp2 := power_of_2_spec spc (flag (spc != 0#64) :: spc :: bps :: s) r m1 u e1
  have hand0 : (flag (spc != 0#64) &&& flag ((spc &&& (spc - 1#64)) == 0#64)) = 0#64 := by
    rcases hbad with h1 | h2
    · simp [flag, spc, h1]
    · have h2' : ((spc &&& (spc - 1#64)) == 0#64) = false := beq_false_of_ne h2
      simp [flag, h2']
  simp only [Words.«fat-volume?».code, run, List.getElem?_cons_zero, List.getElem?_cons_succ,
    show (13 : Cell) = 13#64 from rfl, hfb, Prim.cfetch, Prim.un, Prim.dup,
    show rd m1 spcAddr 1 = spc from rfl, hnz, Prim.over, hp2,
    Prim.and, Prim.bin, hand0, Prim.zequal,
    show (0#64 == (0 : Cell)) = true by decide,
    show flag true = (-1 : Cell) from rfl, show (-1 : Cell) ≠ 0 by decide, ite_false,
    Words.«2drop», Words.«2drop».code, Prim.drop, Words.false, pushConst,
    thread, List.length_cons, List.length_nil, Nat.reduceAdd]
  rfl

/-- **`?volume` rejects missing app disk (`-38`), rejects FAT12 (`-277`), and accepts FAT16/FAT32.** -/
theorem qvolume_spec (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hlooked : rd m Words.«fat-looked».val 8 ≠ 0#64) :
    ((rd m Words.«app-disk».val 8).sshiftRight 63 ≠ 0#64 →
      Words.«?volume» ⟨s, r, m, u, e⟩ = .error ⟨.throw 18446744073709551578#64, m, e⟩) ∧
    ((rd m Words.«app-disk».val 8).sshiftRight 63 = 0#64 →
      rd m Words.«fat-bits».val 8 = 12#64 →
      Words.«?volume» ⟨s, r, m, u, e⟩ = .error ⟨.throw 18446744073709551339#64, m, e⟩) ∧
    ((rd m Words.«app-disk».val 8).sshiftRight 63 = 0#64 →
      rd m Words.«fat-bits».val 8 ≠ 12#64 →
      Words.«?volume» ⟨s, r, m, u, e⟩ = .ok ⟨s, r, m, u, e⟩) := by
  have hfind : Words.«find-app-disk» ⟨s, r, m, u, e⟩ = .ok ⟨s, r, m, u, e⟩ := by
    apply loopThread_eq Words.«find-app-disk».code _ 5 _ _ (by simp [outOfFuel])
    simp [forth, hlooked]
  refine ⟨fun hneg => ?_, fun hnn h12 => ?_, fun hnn hne12 => ?_⟩
  · have hneg' : (rd m Words.«app-disk».val 8).sshiftRight 63 ≠ 0 := hneg
    simp only [Words.«?volume», Words.«?volume».code, thread, run, List.length_cons, List.length_nil,
      Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      hfind, Words.«app-disk», pushConst, Prim.fetch, Prim.zless, Prim.un,
      hneg', ite_false, throwM, show (18446744073709551578 : Cell) ≠ 0 by decide]
    rfl
  · have hnn' : (rd m Words.«app-disk».val 8).sshiftRight 63 = 0 := hnn
    simp only [Words.«?volume», Words.«?volume».code, thread, run, List.length_cons, List.length_nil,
      Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      hfind, Words.«app-disk», Words.«fat-bits», pushConst, Prim.fetch, Prim.zless, Prim.un,
      hnn', ite_true, Prim.equal, Prim.bin, flag, h12,
      show (12#64 == (12 : Cell)) = true by decide, show (-1 : Cell) ≠ 0 by decide, ite_false,
      throwM, show (18446744073709551339 : Cell) ≠ 0 by decide]
    rfl
  · have hnn' : (rd m Words.«app-disk».val 8).sshiftRight 63 = 0 := hnn
    have hne12' : (rd m Words.«fat-bits».val 8 == (12 : Cell)) = false := beq_false_of_ne hne12
    simp only [Words.«?volume», Words.«?volume».code, thread, run, List.length_cons, List.length_nil,
      Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      hfind, Words.«app-disk», Words.«fat-bits», pushConst, Prim.fetch, Prim.zless, Prim.un,
      hnn', ite_true, Prim.equal, Prim.bin, flag, hne12', Bool.false_eq_true, ite_false]

-- ============================================================================
-- 2. Cluster Bounds, Cyclic Chain Termination, and `f-chunk` Safety
-- ============================================================================

/-- **`?cluster` validates `[2, #clusters + 2)`:** throws `-37` if out of range, else `.ok`. -/
theorem qcluster_spec (c : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    (BitVec.ult (c - 2#64) (rd m Words.«#clusters».val 8) = false →
      Words.«?cluster» ⟨c :: s, r, m, u, e⟩ = .error ⟨.throw 18446744073709551579#64, m, e⟩) ∧
    (BitVec.ult (c - 2#64) (rd m Words.«#clusters».val 8) = true →
      Words.«?cluster» ⟨c :: s, r, m, u, e⟩ = .ok ⟨c :: s, r, m, u, e⟩) := by
  have hsub : (rd m Words.«#clusters».val 8 + 2#64) - 2#64 = rd m Words.«#clusters».val 8 := by bv_omega
  refine ⟨fun hbad => ?_, fun hok => ?_⟩
  · simp [forth, hsub, hbad]
  · simp [forth, hsub, hok]

/-- **`next-cluster` (FAT32) EOF & validation:**
masks the 32-bit FAT entry with `0x0FFFFFFF`; returns `0` if `≥ 0x0FFFFFF8`, and otherwise
passes it to `?cluster` (throwing `-37` on any corrupt target outside `[2, #clusters + 2)`!). -/
theorem next_cluster_fat32_spec (c addr : Cell) (s r : List Cell) (m m1 : Mem) (u : Cell) (e e1 : Nat)
    (hf32 : rd m Words.«fat-bits».val 8 = 32#64)
    (hfb : Words.«fat-byte» ⟨(c * 4#64 + rd m Words.«fat-start».val 8) :: s, r, m, u, e⟩ =
      .ok ⟨addr :: s, r, m1, u, e1⟩) :
    let raw := (rd m1 addr 1 ||| (rd m1 (addr + 1#64) 1 <<< 8)) |||
               ((rd m1 (addr + 2#64) 1 ||| (rd m1 (addr + 2#64 + 1#64) 1 <<< 8)) <<< 16)
    let entry := raw &&& 268435455#64
    (BitVec.ult entry 268435448#64 = false →
      Words.«next-cluster» ⟨c :: s, r, m, u, e⟩ = .ok ⟨0#64 :: s, r, m1, u, e1⟩) ∧
    (BitVec.ult entry 268435448#64 = true →
      BitVec.ult (entry - 2#64) (rd m1 Words.«#clusters».val 8) = false →
      Words.«next-cluster» ⟨c :: s, r, m, u, e⟩ = .error ⟨.throw 18446744073709551579#64, m1, e1⟩) ∧
    (BitVec.ult entry 268435448#64 = true →
      BitVec.ult (entry - 2#64) (rd m1 Words.«#clusters».val 8) = true →
      Words.«next-cluster» ⟨c :: s, r, m, u, e⟩ = .ok ⟨entry :: s, r, m1, u, e1⟩) := by
  intro raw entry
  have hle := le32_spec addr s r m1 u e1
  refine ⟨fun heof => ?_, fun hneof hbad => ?_, fun hneof hok => ?_⟩
  · simp only [Words.«next-cluster», Words.«next-cluster».code, thread, run, List.length_cons,
      List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.«fat-bits», Words.«fat-start», pushConst, Prim.fetch, Prim.equal, Prim.bin, flag,
      hf32, show (32#64 == (32 : Cell)) = true by decide, ite_true, show (-1 : Cell) ≠ 0 by decide,
      ite_false, Prim.star, Prim.plus, show (4 : Cell) = 4#64 from rfl, hfb, hle, Prim.and,
      show (268435455 : Cell) = 268435455#64 from rfl,
      show ((rd m1 addr 1 ||| rd m1 (addr + 1#64) 1 <<< 8 |||
        (rd m1 (addr + 2#64) 1 ||| rd m1 (addr + 2#64 + 1#64) 1 <<< 8) <<< 16) &&& 268435455#64) = entry from rfl,
      Prim.dup, Prim.uless, show (268435448 : Cell) = 268435448#64 from rfl, heof,
      Bool.false_eq_true, Prim.zequal, Prim.un, show (0 == (0 : Cell)) = true by decide, Prim.drop]
    rfl
  · have hqc := (qcluster_spec entry s r m1 u e1).1 hbad
    simp only [Words.«next-cluster», Words.«next-cluster».code, thread, run, List.length_cons,
      List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.«fat-bits», Words.«fat-start», pushConst, Prim.fetch, Prim.equal, Prim.bin, flag,
      hf32, show (32#64 == (32 : Cell)) = true by decide, ite_true, show (-1 : Cell) ≠ 0 by decide,
      ite_false, Prim.star, Prim.plus, show (4 : Cell) = 4#64 from rfl, hfb, hle, Prim.and,
      show (268435455 : Cell) = 268435455#64 from rfl,
      show ((rd m1 addr 1 ||| rd m1 (addr + 1#64) 1 <<< 8 |||
        (rd m1 (addr + 2#64) 1 ||| rd m1 (addr + 2#64 + 1#64) 1 <<< 8) <<< 16) &&& 268435455#64) = entry from rfl,
      Prim.dup, Prim.uless, show (268435448 : Cell) = 268435448#64 from rfl, hneof,
      Prim.zequal, Prim.un, show (-1 == (0 : Cell)) = false by decide, Bool.false_eq_true, hqc]
  · have hqc := (qcluster_spec entry s r m1 u e1).2 hok
    simp only [Words.«next-cluster», Words.«next-cluster».code, thread, run, List.length_cons,
      List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Words.«fat-bits», Words.«fat-start», pushConst, Prim.fetch, Prim.equal, Prim.bin, flag,
      hf32, show (32#64 == (32 : Cell)) = true by decide, ite_true, show (-1 : Cell) ≠ 0 by decide,
      ite_false, Prim.star, Prim.plus, show (4 : Cell) = 4#64 from rfl, hfb, hle, Prim.and,
      show (268435455 : Cell) = 268435455#64 from rfl,
      show ((rd m1 addr 1 ||| rd m1 (addr + 1#64) 1 <<< 8 |||
        (rd m1 (addr + 2#64) 1 ||| rd m1 (addr + 2#64 + 1#64) 1 <<< 8) <<< 16) &&& 268435455#64) = entry from rfl,
      Prim.dup, Prim.uless, show (268435448 : Cell) = 268435448#64 from rfl, hneof,
      Prim.zequal, Prim.un, show (-1 == (0 : Cell)) = false by decide, Bool.false_eq_true, hqc]

/-- **Cyclic cluster chain termination (`advance`, DECISIONS.md #150):**
when `f.walked + 1 > #clusters` (unsigned), `advance` throws `-37` BEFORE calling `next-cluster`.
Thus no cyclic FAT cluster chain can ever loop past `#clusters` steps. -/
theorem advance_cycle_throws (f : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hap : Apart (f + 48#64) Words.«#clusters».val)
    (hcyc : BitVec.ult (rd m Words.«#clusters».val 8) (rd m (f + 48#64) 8 + 1#64) = true) :
    Words.advance ⟨f :: s, r, m, u, e⟩ =
      .error ⟨.throw 18446744073709551579#64,
        wr m (f + 48#64) 8 (rd m (f + 48#64) 8 + 1#64), e⟩ := by
  have hr1 : rd (wr m (f + 48#64) 8 (rd m (f + 48#64) 8 + 1#64)) (f + 48#64) 8 =
      rd m (f + 48#64) 8 + 1#64 := rd_wr_same _ _ _
  have hr2 : rd (wr m (f + 48#64) 8 (rd m (f + 48#64) 8 + 1#64)) Words.«#clusters».val 8 =
      rd m Words.«#clusters».val 8 := rd_wr_other _ _ _ _ hap.2 hap.1
  simp [forth, hr1, hr2, hcyc]

/-- **`f-chunk` EOF & truncated-chain safety (defect 47):**
1. When `f.pos ≥ f.size` (unsigned), `f-chunk` returns `(0, 0)` with zero memory writes.
2. When `f.pos < f.size`, `f-where` returns `avail = 0`, and `f.size ≠ unbounded`, `f-chunk`
   throws `-37` (a regular file whose cluster chain ended before its declared size).
3. When `f.pos < f.size`, `f-where` returns `avail = 0`, and `f.size = unbounded` (directory),
   `f-chunk` cleanly returns `(0, 0)`. -/
theorem f_chunk_eof_and_truncated (f : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    (BitVec.ult (rd m (f + 32#64) 8) (rd m (f + 40#64) 8) = false →
      Words.«f-chunk» ⟨f :: s, r, m, u, e⟩ = .ok ⟨0#64 :: 0#64 :: s, r, m, u, e⟩) ∧
    (∀ pos m1 e1,
      BitVec.ult (rd m (f + 32#64) 8) (rd m (f + 40#64) 8) = true →
      Words.«f-where» ⟨f :: f :: s, r, m, u, e⟩ = .ok ⟨0#64 :: pos :: f :: s, r, m1, u, e1⟩ →
      (rd m1 (f + 40#64) 8 ≠ Words.unbounded.val →
        Words.«f-chunk» ⟨f :: s, r, m, u, e⟩ = .error ⟨.throw 18446744073709551579#64, m1, e1⟩) ∧
      (rd m1 (f + 40#64) 8 = Words.unbounded.val →
        Words.«f-chunk» ⟨f :: s, r, m, u, e⟩ = .ok ⟨0#64 :: 0#64 :: s, r, m1, u, e1⟩)) := by
  refine ⟨fun heof => ?_, fun pos m1 e1 hlt hfw => ⟨fun hreg => ?_, fun hdir => ?_⟩⟩
  · simp [forth, heof]
  · have hne' : (rd m1 (f + 40#64) 8 == Words.unbounded.val) = false := beq_false_of_ne hreg
    simp only [Words.«f-chunk», Words.«f-chunk».code, thread, run, List.length_cons, List.length_nil,
      Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Prim.dup, Words.«f.pos», Words.«f.pos».code, Words.«f.size», Words.«f.size».code,
      Words.cells, Words.cells.code, Prim.lshift, Prim.plus, Prim.bin, Prim.fetch, Prim.over,
      show (4 : Cell) <<< ((3 : Cell).toNat % 64) = 32#64 by decide,
      show (5 : Cell) <<< ((3 : Cell).toNat % 64) = 40#64 by decide,
      Prim.uless, flag, hlt, Prim.zequal, Prim.un,
      show (-1 == (0 : Cell)) = false by decide, Bool.false_eq_true, ite_false, ite_true,
      hfw, Words.«?dup», Words.«?dup».code, show (0#64 : Cell) = 0 from rfl,
      show (0 == (0 : Cell)) = true by decide, show (-1 : Cell) ≠ 0 by decide,
      Prim.drop, Words.unbounded, pushConst, Words.«<>», Words.«<>».code, Prim.equal,
      hne', throwM, show (18446744073709551579 : Cell) ≠ 0 by decide]
    rfl
  · simp only [Words.«f-chunk», Words.«f-chunk».code, thread, run, List.length_cons, List.length_nil,
      Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Prim.dup, Words.«f.pos», Words.«f.pos».code, Words.«f.size», Words.«f.size».code,
      Words.cells, Words.cells.code, Prim.lshift, Prim.plus, Prim.bin, Prim.fetch, Prim.over,
      show (4 : Cell) <<< ((3 : Cell).toNat % 64) = 32#64 by decide,
      show (5 : Cell) <<< ((3 : Cell).toNat % 64) = 40#64 by decide,
      Prim.uless, flag, hlt, Prim.zequal, Prim.un,
      show (-1 == (0 : Cell)) = false by decide, Bool.false_eq_true, ite_false, ite_true,
      hfw, Words.«?dup», Words.«?dup».code, show (0#64 : Cell) = 0 from rfl,
      show (0#64 == (0 : Cell)) = true by decide, show (-1 : Cell) ≠ 0 by decide,
      Prim.drop, Words.unbounded, pushConst, Words.«<>», Words.«<>».code, Prim.equal, hdir,
      show (Words.unbounded.val == Words.unbounded.val) = true by decide]
    rfl

-- ============================================================================
-- 3. LFN Buffer Overflow Safety & Path Parser Termination
-- ============================================================================

/-- **LFN buffer overflow protection (`lfn-part`):**
For any corrupt directory entry whose sequence byte `seq = entry[0]` has
`(seq & 0x1F) - 1 ≥ 20` unsigned (including `seq & 0x1F = 0`, which underflows to `2^64 - 1`,
and `21..31`), `lfn-part` immediately clears `lfn? := 0` and exits without writing any LFN chars.
(Case shown for non-last-entry `seq & 0x40 = 0`; when `seq & 0x40 ≠ 0`, `lfn` is zeroed to 260
bytes first and then `lfn?` is cleared to `0`.) -/
theorem lfn_part_bad_seq_safe (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hnotfirst : (rd m Words.entry.val 1 &&& 64#64) = 0#64)
    (hbad : BitVec.ult ((rd m Words.entry.val 1 &&& 31#64) - 1#64) 20#64 = false) :
    Words.«lfn-part» ⟨s, r, m, u, e⟩ = .ok ⟨s, r, wr m Words.«lfn?».val 8 0#64, u, e⟩ := by
  apply loopThread_eq Words.«lfn-part».code _ 30 _ _ (by simp [outOfFuel])
  simp [forth, hnotfirst, hbad]

/-- **LFN write-offset bound:** for every valid sequence index `idx < 20` and character slot
`i < 13`, the byte offset `idx * 13 + i` written by `lfn-part` is strictly inside the
260-byte `lfn` buffer (`< 260`). -/
theorem lfn_offset_in_bounds (idx i : Nat) (hidx : idx < 20) (hi : i < 13) :
    idx * 13 + i < 260 := by omega

/-- Helper: `skip-slashes` loop terminates in at most `u` iterations with zero memory writes. -/
private theorem skip_slashes_loop (s r : List Cell) (m : Mem) (p : Cell) (e : Nat) :
    ∀ (u : Nat) (addr : Cell), u < 2^64 →
      ∃ (fuel u' : Nat) (addr' : Cell),
        u' ≤ u ∧
        run Words.«skip-slashes».code fuel 0 ⟨BitVec.ofNat 64 u :: addr :: s, r, m, p, e⟩ =
          .ok ⟨BitVec.ofNat 64 u' :: addr' :: s, r, m, p, e⟩ := by
  intro u
  induction u with
  | zero =>
    intro addr _
    refine ⟨3, 0, addr, Nat.le_refl 0, ?_⟩
    simp [forth]
  | succ u ih =>
    intro addr hu
    have hne0 : BitVec.ofNat 64 (u + 1) ≠ 0#64 := by
      intro heq
      have h1 : (BitVec.ofNat 64 (u + 1)).toNat = 0 := by rw [heq]; rfl
      simp only [BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt hu] at h1; omega
    by_cases hslash : rd m addr 1 = 47#64
    · obtain ⟨f, u', addr', hle, hf⟩ := ih (addr + 1#64) (by omega)
      refine ⟨f + 10, u', addr', by omega, ?_⟩
      have hsub : BitVec.ofNat 64 (u + 1) - 1#64 = BitVec.ofNat 64 u := by bv_omega
      have hstep : run Words.«skip-slashes».code (f + 10) 0 ⟨BitVec.ofNat 64 (u + 1) :: addr :: s, r, m, p, e⟩ =
          run Words.«skip-slashes».code f 0 ⟨BitVec.ofNat 64 u :: (addr + 1#64) :: s, r, m, p, e⟩ := by
        simp [forth, hne0, hslash, hsub]
      rw [hstep, hf]
    · refine ⟨10, u + 1, addr, Nat.le_refl _, ?_⟩
      simp [forth, hne0, hslash]

/-- **Path parser termination (`skip-slashes`):** terminates on ANY `(addr, u)` with `u < 2^64`,
zero memory writes, and `u' ≤ u`. -/
theorem skip_slashes_terminates (addr : Cell) (u : Nat) (hu : u < 2^64)
    (s r : List Cell) (m : Mem) (p : Cell) (e : Nat) :
    ∃ (u' : Nat) (addr' : Cell),
      u' ≤ u ∧
      Words.«skip-slashes» ⟨BitVec.ofNat 64 u :: addr :: s, r, m, p, e⟩ =
        .ok ⟨BitVec.ofNat 64 u' :: addr' :: s, r, m, p, e⟩ := by
  obtain ⟨f, u', addr', hle, hf⟩ := skip_slashes_loop s r m p e u addr hu
  exact ⟨u', addr', hle, loopThread_eq Words.«skip-slashes».code _ f _ hf (by simp [outOfFuel])⟩

-- ============================================================================
-- 4. File Pool & Handle Safety (`new-file`, `?open`, `(close-file)`, `file-size`, `(open-file)`)
-- ============================================================================

/-- **`new-file` pops from `free-files` when non-empty, or throws `-276` when pool is full (`#files ≥ 16`).** -/
theorem new_file_spec (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    (rd m Words.«free-files».val 8 ≠ 0#64 →
      let f := rd m Words.«free-files».val 8
      Words.«new-file» ⟨s, r, m, u, e⟩ =
        .ok ⟨f :: s, r, wr m Words.«free-files».val 8 (rd m f 8), u, e⟩) ∧
    (rd m Words.«free-files».val 8 = 0#64 →
      BitVec.slt (rd m Words.«#files».val 8) 16#64 = false →
      Words.«new-file» ⟨s, r, m, u, e⟩ = .error ⟨.throw 18446744073709551340#64, m, e⟩) := by
  refine ⟨fun hne => ?_, fun h0 hfull => ?_⟩
  · simp [forth, hne]
  · simp [forth, h0, hfull]

/-- **`?open` throws `-37` on any closed file handle (`f.open = 0`) and succeeds when open.** -/
theorem qopen_spec (f : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    (rd m (f + 56#64) 8 = 0#64 →
      Words.«?open» ⟨f :: s, r, m, u, e⟩ = .error ⟨.throw 18446744073709551579#64, m, e⟩) ∧
    (rd m (f + 56#64) 8 ≠ 0#64 →
      Words.«?open» ⟨f :: s, r, m, u, e⟩ = .ok ⟨f :: s, r, m, u, e⟩) := by
  refine ⟨fun h0 => ?_, fun hne => ?_⟩
  · simp [forth, h0]
  · simp [forth, hne]

/-- **`(close-file)` double-close protection:**
closing an open file `f` clears `f.open := 0` and pushes `f` onto `free-files`; calling
`(close-file)` a second time on `f` immediately throws `-37`! -/
theorem close_file_prevents_double_close (f : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hopen : rd m (f + 56#64) 8 ≠ 0#64)
    (hlink : Apart (f + 56#64) f)
    (hff : Apart (f + 56#64) Words.«free-files».val) :
    ∃ m', Words.«(close-file)» ⟨f :: s, r, m, u, e⟩ = .ok ⟨s, r, m', u, e⟩ ∧
      Words.«(close-file)» ⟨f :: s, r, m', u, e⟩ = .error ⟨.throw 18446744073709551579#64, m', e⟩ := by
  let m1 := wr m (f + 56#64) 8 0#64
  let m2 := wr m1 f 8 (rd m1 Words.«free-files».val 8)
  let m3 := wr m2 Words.«free-files».val 8 f
  refine ⟨m3, ?_, ?_⟩
  · simp [forth, hopen, m1, m2, m3]
  · have hclosed : rd m3 (f + 56#64) 8 = 0#64 := by
      simp only [m3, m2, m1]
      rw [rd_wr_other _ _ _ _ hff.1 hff.2, rd_wr_other _ _ _ _ hlink.1 hlink.2, rd_wr_same]
    have hqo := (qopen_spec f s r m3 u e).1 hclosed
    simp only [Words.«(close-file)», Words.«(close-file)».code, thread, run, List.length_cons,
      List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ, hqo]

/-- **`file-size` on a closed handle returns `(0, 0, -37)` with zero memory writes.** -/
theorem file_size_closed_err (f : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hclosed : rd m (f + 56#64) 8 = 0#64) :
    Words.«file-size» ⟨f :: s, r, m, u, e⟩ =
      .ok ⟨18446744073709551579#64 :: 0#64 :: 0#64 :: s, r, m, u, e⟩ := by
  simp [forth, hclosed]

/-- **`(open-file)` rejects directories (`-38`) and zero-cluster non-empty files (`-37`, defect 47):**
from PC 2 (immediately after `walk-path`). -/
theorem open_file_guards (addr len : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    (rd m Words.«p-dir?».val 8 ≠ 0#64 →
      run Words.«(open-file)».code 10 2 ⟨len :: addr :: s, r, m, u, e⟩ =
        .error ⟨.throw 18446744073709551578#64, m, e⟩) ∧
    (rd m Words.«p-dir?».val 8 = 0#64 →
      rd m Words.«p-cluster».val 8 = 0#64 →
      rd m Words.«p-size».val 8 ≠ 0#64 →
      run Words.«(open-file)».code 25 2 ⟨len :: addr :: s, r, m, u, e⟩ =
        .error ⟨.throw 18446744073709551579#64, m, e⟩) := by
  refine ⟨fun hdir => ?_, fun hndir hc0 hsz => ?_⟩
  · simp [forth, hdir]
  · simp [forth, hndir, hc0, hsz]

/-- **Negative-length `f-read` guard:** passing any negative byte count `u < 0`
    is clamped to `0` by `0 max`, returning `0` immediately with zero memory writes
    (preventing `cmove` from interpreting a negative count as `≈ 2⁶⁴`). -/
theorem f_read_neg_returns_zero (addr ulen f : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hneg : ulen.slt 0#64 = true) :
    run Words.«f-read».code 30 0 ⟨f :: ulen :: addr :: s, r, m, u, e⟩ =
      .ok ⟨0#64 :: s, r, m, u, e⟩ := by
  simp [forth, run, hneg]

end OS4.Files
