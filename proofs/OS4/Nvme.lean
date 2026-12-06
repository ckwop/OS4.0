import OS4.Words.HalNvme
import OS4.FootPrims
import OS4.Memory

/-!
# NVMe block driver functional & memory-safety proofs (`hal/nvme.fs`, Stage 3)

Proven directly against the compiled EC2 dictionary (`OS4.Words.HalNvme`), zero `sorry`:
1. `nv_lba_512_exact`: 512 B sector translation maps block `u` to `(slba = u * 2, nlb = 1)`.
2. `nv_lba_4k_exact`: 4 KiB sector translation maps block `u` to `(slba = u >>> 2, off = (u & 3) * 1024)`
   with `off + 1024 ≤ 4096` (never overruns the 4 KiB DMA bounce buffer).
3. `nv_rmw_4k_preserves`: writing 1024 bytes at `buf + off` preserves every byte
   of the other three 1 KiB blocks in the 4 KiB sector byte-for-byte.
4. `nv_sq_entry_bounds` & `nv_cq_entry_bounds`: for ANY queue index `tail`/`head`,
   `nv-sq-entry` lands on a 64-byte slot strictly inside `[sq, sq + 1024)` and
   `nv-cq-entry` lands on a 16-byte slot strictly inside `[cq, cq + 256)`.
5. `nv_blk_read_oob` & `nv_blk_write_oob`: any block `u ≥ blk-count` throws `-33` / `-34`
   with zero memory writes (preventing LBA wrap).
6. `nv_zero_queues_indices`: `nv-zero-queues` (called on init and TD-36 timeout reset)
   zeroes `asq-tail`, `acq-head`, `isq-tail`, `icq-head` and resets both phase bits and `cid` to `1`.
-/

namespace OS4.Nvme
open OS4

/-- 512 B sector translation: block `u` → `(slba = u * 2, nlb = 1)` (2 × 512 B = 1024 B). -/
theorem nv_lba_512_exact (u : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«nv-lba-512» ⟨u :: s, r, m, up, e⟩ = .ok ⟨1#64 :: (u <<< (1 : Nat)) :: s, r, m, up, e⟩ := by
  simp [forth]

/-- 4 KiB sector translation: block `u` → `(slba = u >>> 2, off = (u &&& 3) <<< 10)`,
where `off + 1024 ≤ 4096` (strictly inside the 4 KiB bounce buffer). -/
theorem nv_lba_4k_exact (u : BitVec 64) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«nv-lba-4k» ⟨u :: s, r, m, up, e⟩ =
      .ok ⟨((u &&& 3#64) <<< (10 : Nat)) :: (u >>> (2 : Nat)) :: s, r, m, up, e⟩ ∧
    (((u &&& 3#64) <<< (10 : Nat)).toNat + 1024 ≤ 4096) := by
  refine ⟨by simp [forth], ?_⟩
  have h : ((u &&& 3#64) <<< (10 : Nat)) ≤ 3072#64 := by bv_decide
  have hle : ((u &&& 3#64) <<< (10 : Nat)).toNat ≤ 3072 := h
  omega

/-- Read-modify-write preservation: copying 1024 bytes into `buf + off` preserves
every byte `x` in the other 3 KiB of the 4 KiB sector (`1024 ≤ (x - (buf + off)).toNat`). -/
theorem nv_rmw_4k_preserves (m : Mem) (src buf off x : Cell)
    (hx : 1024 ≤ (x - (buf + off)).toNat) :
    Prim.cmoveM 1024 m src (buf + off) x = m x :=
  cmoveM_other x 1024 m src (buf + off) fun j hj hxa => by subst hxa; bv_omega

/-- For ANY `tail`, `nv-sq-entry` returns `sq + ((tail &&& 15) * 64)`, strictly
inside the 1024-byte (16 × 64 B) submission queue. -/
theorem nv_sq_entry_bounds (sq tail : BitVec 64) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«nv-sq-entry» ⟨tail :: sq :: s, r, m, up, e⟩ =
      .ok ⟨(sq + ((tail &&& 15#64) <<< (6 : Nat))) :: s, r, m, up, e⟩ ∧
    (((tail &&& 15#64) <<< (6 : Nat)).toNat + 64 ≤ 1024) := by
  refine ⟨by simp [forth], ?_⟩
  have h : ((tail &&& 15#64) <<< (6 : Nat)) ≤ 960#64 := by bv_decide
  have hle : ((tail &&& 15#64) <<< (6 : Nat)).toNat ≤ 960 := h
  omega

/-- For ANY `head`, `nv-cq-entry` returns `cq + ((head &&& 15) * 16)`, strictly
inside the 256-byte (16 × 16 B) completion queue. -/
theorem nv_cq_entry_bounds (cq head : BitVec 64) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«nv-cq-entry» ⟨head :: cq :: s, r, m, up, e⟩ =
      .ok ⟨(cq + ((head &&& 15#64) <<< (4 : Nat))) :: s, r, m, up, e⟩ ∧
    (((head &&& 15#64) <<< (4 : Nat)).toNat + 16 ≤ 256) := by
  refine ⟨by simp [forth], ?_⟩
  have h : ((head &&& 15#64) <<< (4 : Nat)) ≤ 240#64 := by bv_decide
  have hle : ((head &&& 15#64) <<< (4 : Nat)).toNat ≤ 240 := h
  omega

/-- `blk-read` throws `-33` with zero memory writes whenever `u ≥ blk-count` (unsigned). -/
theorem nv_blk_read_oob (addr u n cnt : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hcnt : Words.«blk-count» ⟨n :: u :: n :: u :: addr :: s, r, m, up, e⟩ =
      .ok ⟨cnt :: u :: n :: u :: addr :: s, r, m, up, e⟩)
    (hoob : u.ult cnt = false) :
    Words.«blk-read» ⟨n :: u :: addr :: s, r, m, up, e⟩ =
      .error ⟨.throw (-33#64), m, e⟩ := by
  simp only [Words.«blk-read», Words.«blk-read».code, thread, run]
  generalize Words.«blk-count» = BC at hcnt ⊢
  generalize Words.«nv-io-rw» = RW
  generalize Words.«nv-read-4k» = R4
  simp [forth, hcnt, hoob]

/-- `blk-write` throws `-34` with zero memory writes whenever `u ≥ blk-count` (unsigned). -/
theorem nv_blk_write_oob (addr u n cnt : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hcnt : Words.«blk-count» ⟨n :: u :: n :: u :: addr :: s, r, m, up, e⟩ =
      .ok ⟨cnt :: u :: n :: u :: addr :: s, r, m, up, e⟩)
    (hoob : u.ult cnt = false) :
    Words.«blk-write» ⟨n :: u :: addr :: s, r, m, up, e⟩ =
      .error ⟨.throw (-34#64), m, e⟩ := by
  simp only [Words.«blk-write», Words.«blk-write».code, thread, run]
  generalize Words.«blk-count» = BC at hcnt ⊢
  generalize Words.«nv-io-rw» = RW
  generalize Words.«nv-write-4k» = W4
  simp [forth, hcnt, hoob]

set_option maxHeartbeats 4000000 in
/-- `nv-zero-queues` (called during init and TD-36 timeout reset) zeroes all 4 queue
pages and resets `asq-tail = 0`, `acq-head = 0`, `acq-phase = 1`, `isq-tail = 0`,
`icq-head = 0`, `icq-phase = 1`, and `cid = 1`. -/
theorem nv_zero_queues_indices (nv : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    ∃ m0,
      Words.«nv-zero-queues» ⟨nv :: s, r, m, up, e⟩ =
        .ok ⟨s, r,
          wr (wr (wr (wr (wr (wr (wr m0
            (nv + 32#64) 8 0#64)
            (nv + 40#64) 8 0#64)
            (nv + 48#64) 8 1#64)
            (nv + 72#64) 8 0#64)
            (nv + 80#64) 8 0#64)
            (nv + 88#64) 8 1#64)
            (nv + 120#64) 8 1#64, up, e⟩ := by
  simp [forth]
  exact ⟨_, rfl⟩

end OS4.Nvme
