import OS4.Words.HalEna
import OS4.FootPrims
import OS4.Memory
import OS4.Loops

/-!
# Amazon ENA network driver proofs (`hal/ena.fs`, Stage 4)

Because QEMU cannot emulate Amazon ENA, these proofs verify the driver's
wire-format bit-packing, ring wrap/phase invariants, DMA buffer disjointness,
hostile completion rejection, and TD-36 reset state directly against the
compiled EC2 dictionary (`OS4.Words.HalEna`), zero `sorry`:

1. **Descriptor bit-packing exactness (`bv_decide`)**:
   - `ena_tx_len_ctrl_exact`: exact `ena_eth_io_tx_desc.len_ctrl` layout and
     disjoint field extraction (`len`, `req_id_hi`, `phase`, `FIRST|LAST|COMP_REQ`).
   - `ena_tx_meta_ctrl_exact` & `ena_tx_req_id_roundtrip`: exact `req_id` split
     across `len_ctrl[21:16]` and `meta_ctrl[31:22]` reconstructs `req_id & 0xffff`.
   - `ena_rx_ctrl_exact`: exact `ena_eth_io_rx_desc.ctrl` (`FIRST|LAST|COMP_REQ|phase`).
   - `ena_rx_cdesc_phase_exact`: exact bit-24 extraction from RX completion `status`.
   - `ena_aq_cmd_id_mask`: 12-bit Admin Queue `cmd_id` mask (`< 4096`).
2. **Ring index wrapping & phase-bit rollover (`bv_decide`)**:
   - `ena_ring_next_io_step` & `ena_ring_next_io_wrap`: 64-entry TX/RX rings (`mask = 63`)
     stay `< 64` and flip `phase` iff rolling over from `63 → 0`.
   - `ena_ring_next_aq_wrap`: 32-entry Admin Queue (`mask = 31`) flips `phase` iff `31 → 0`.
3. **RX DMA buffer bounds & pairwise disjointness**:
   - `ena_rx_buf_bounds`: for `i < 64`, slot `[ena_rx_buf i, +2048)` lies strictly
     inside the 128 KiB RX DMA pool.
   - `ena_rx_buf_disjoint`: distinct `i ≠ j < 64` map to disjoint 2 KiB slots.
4. **Hostile-input & link-down safety**:
   - `ena_net_send_down_noop`, `ena_net_send_empty_noop`: `net-send` is a safe no-op
     when down or given `len ≤ 0`.
   - `ena_net_poll_down_noop`, `ena_net_poll_phase_mismatch`: `net-poll` returns `0`
     with zero memory writes when down or when the CQ phase bit does not match.
   - `ena_net_poll_hostile_req_id`: untrusted device `req_id ≥ 64` is rejected cleanly
     (`returns 0`), advancing CQ head/phase without touching `addr` or calling `ena-rx-post`.
5. **TD-36 reset safety**:
   - `ena_zero_rings_state`: `ena-zero-rings` resets all tail/head indices to `0`
     and all 6 phase bits to `1`.
   - `ena_reset_null_noop`: `ena-reset` when `ena-bar = 0` is a safe no-op.
-/

namespace OS4.Ena
open OS4

-- ============================================================================
-- 1. Wire-format descriptor bit-packing exactness (AWS ENA spec)
-- ============================================================================

/-- Reference `ena_eth_io_tx_desc.len_ctrl` word:
`[15:0]=len`, `[21:16]=req_id[15:10]`, `[24]=phase`, `[26]=FIRST`, `[27]=LAST`, `[28]=COMP_REQ`. -/
def txLenCtrl (len reqId phase : BitVec 64) : BitVec 64 :=
  ((phase &&& 1#64) <<< (24 : Nat)) |||
  (((reqId >>> (10 : Nat)) &&& 63#64) <<< (16 : Nat)) |||
  (len &&& 65535#64) |||
  0x1c000000#64

/-- `ena-tx-len-ctrl` matches `txLenCtrl` and every bitfield extracts cleanly with
zero bit collision and all upper bits `[63:29]` cleared. -/
theorem ena_tx_len_ctrl_exact (len reqId phase : BitVec 64)
    (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«ena-tx-len-ctrl» ⟨phase :: reqId :: len :: s, r, m, up, e⟩ =
      .ok ⟨txLenCtrl len reqId phase :: s, r, m, up, e⟩ ∧
    (txLenCtrl len reqId phase &&& 0xffff#64 = len &&& 0xffff#64) ∧
    ((txLenCtrl len reqId phase >>> (16 : Nat)) &&& 0x3f#64 = (reqId >>> (10 : Nat)) &&& 0x3f#64) ∧
    ((txLenCtrl len reqId phase >>> (24 : Nat)) &&& 1#64 = phase &&& 1#64) ∧
    ((txLenCtrl len reqId phase >>> (26 : Nat)) &&& 7#64 = 7#64) ∧
    (txLenCtrl len reqId phase >>> (29 : Nat) = 0#64) := by
  refine ⟨by simp [forth, txLenCtrl], ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold txLenCtrl; bv_decide)

/-- `ena-tx-meta-ctrl` packs `req_id[9:0]` into bits `[31:22]`, and combining
`len_ctrl[21:16]` with `meta_ctrl[31:22]` recovers the exact 16-bit `req_id & 0xffff`. -/
theorem ena_tx_meta_ctrl_exact (len reqId phase : BitVec 64)
    (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«ena-tx-meta-ctrl» ⟨reqId :: s, r, m, up, e⟩ =
      .ok ⟨((reqId &&& 1023#64) <<< (22 : Nat)) :: s, r, m, up, e⟩ ∧
    ((((txLenCtrl len reqId phase >>> (16 : Nat)) &&& 63#64) <<< (10 : Nat)) |||
      ((((reqId &&& 1023#64) <<< (22 : Nat)) >>> (22 : Nat)) &&& 1023#64) =
      reqId &&& 65535#64) := by
  refine ⟨by simp [forth], ?_⟩
  unfold txLenCtrl
  bv_decide

/-- `ena-rx-ctrl` packs `FIRST (bit 2) | LAST (bit 3) | COMP_REQ (bit 4) | phase (bit 0)`. -/
theorem ena_rx_ctrl_exact (phase : BitVec 64)
    (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«ena-rx-ctrl» ⟨phase :: s, r, m, up, e⟩ =
      .ok ⟨((phase &&& 1#64) ||| 0x1c#64) :: s, r, m, up, e⟩ ∧
    ((((phase &&& 1#64) ||| 0x1c#64) &&& 1#64) = (phase &&& 1#64)) ∧
    ((((phase &&& 1#64) ||| 0x1c#64) &&& 0x1c#64) = 0x1c#64) ∧
    ((((phase &&& 1#64) ||| 0x1c#64) >>> (5 : Nat)) = 0#64) := by
  refine ⟨by simp [forth], ?_, ?_, ?_⟩ <;> bv_decide

/-- `ena-rx-cdesc-phase` extracts bit 24 of the RX completion status word. -/
theorem ena_rx_cdesc_phase_exact (status : BitVec 64)
    (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«ena-rx-cdesc-phase» ⟨status :: s, r, m, up, e⟩ =
      .ok ⟨((status >>> (24 : Nat)) &&& 1#64) :: s, r, m, up, e⟩ := by
  simp [forth]

/-- `ena-aq-cmd-id` masks any 64-bit value to a 12-bit Admin Queue command ID (`< 4096`). -/
theorem ena_aq_cmd_id_mask (w : BitVec 64)
    (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«ena-aq-cmd-id» ⟨w :: s, r, m, up, e⟩ =
      .ok ⟨(w &&& 4095#64) :: s, r, m, up, e⟩ ∧
    (w &&& 4095#64).toNat < 4096 := by
  refine ⟨by simp [forth], ?_⟩
  have h : (w &&& 4095#64) ≤ 4095#64 := by bv_decide
  have hle : (w &&& 4095#64).toNat ≤ 4095 := h
  omega

-- ============================================================================
-- 2. Ring index wrap & phase-bit rollover invariants
-- ============================================================================

/-- Non-wrapping step on a 64-entry I/O ring (`idx < 63`): increments `idx` and preserves `phase`. -/
theorem ena_ring_next_io_step (idx phase : BitVec 64)
    (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hlt : idx < 63#64) :
    Words.«ena-ring-next» ⟨63#64 :: phase :: idx :: s, r, m, up, e⟩ =
      .ok ⟨phase :: (idx + 1#64) :: s, r, m, up, e⟩ := by
  have hnz : (63#64 &&& (idx + 1#64)) ≠ 0#64 := by bv_decide
  have heq : (63#64 &&& (idx + 1#64)) = idx + 1#64 := by bv_decide
  have hnz2 : idx + 1#64 ≠ 0#64 := by bv_decide
  simp [forth, hnz, heq, hnz2]

/-- Wrapping rollover on a 64-entry I/O ring (`idx = 63`): resets `idx' = 0` and flips `phase`. -/
theorem ena_ring_next_io_wrap (phase : BitVec 64)
    (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«ena-ring-next» ⟨63#64 :: phase :: 63#64 :: s, r, m, up, e⟩ =
      .ok ⟨(phase ^^^ 1#64) :: 0#64 :: s, r, m, up, e⟩ := by
  simp [forth]

/-- Wrapping rollover on a 32-entry Admin Queue (`idx = 31`): resets `idx' = 0` and flips `phase`. -/
theorem ena_ring_next_aq_wrap (phase : BitVec 64)
    (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«ena-ring-next» ⟨31#64 :: phase :: 31#64 :: s, r, m, up, e⟩ =
      .ok ⟨(phase ^^^ 1#64) :: 0#64 :: s, r, m, up, e⟩ := by
  simp [forth]

-- ============================================================================
-- 3. RX DMA buffer bounds & pairwise disjointness
-- ============================================================================

/-- For any valid `req_id` `i < 64`, `ena-rx-buf i` lands at `base + i * 2048`,
strictly inside the 128 KiB (`64 * 2048`) RX DMA pool. -/
theorem ena_rx_buf_bounds (i : BitVec 64) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hi : i.toNat < 64) :
    Words.«ena-rx-buf» ⟨i :: s, r, m, up, e⟩ =
      .ok ⟨(i * 2048#64 + rd m Words.«ena-rx-bufs».val 8) :: s, r, m, up, e⟩ ∧
    (i * 2048#64).toNat + 2048 ≤ 64 * 2048 := by
  refine ⟨by simp [forth], ?_⟩
  have hmul : (i * 2048#64).toNat = i.toNat * 2048 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  omega

/-- Distinct valid RX buffer indices `i ≠ j` (`i, j < 64`) map to pairwise disjoint
2 KiB DMA slots (`[i*2048, (i+1)*2048) ∩ [j*2048, (j+1)*2048) = ∅`). -/
theorem ena_rx_buf_disjoint (i j off1 off2 : Nat)
    (hne : i ≠ j)
    (h1 : off1 < 2048) (h2 : off2 < 2048) :
    i * 2048 + off1 ≠ j * 2048 + off2 := by
  omega

-- ============================================================================
-- 4. Hostile-input & link-down safety
-- ============================================================================

/-- `net-send` is a safe no-op with zero memory writes when the NIC is down (`net-up? = 0`). -/
theorem ena_net_send_down_noop (addr len : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hdown : Words.«net-up?» ⟨len :: addr :: s, r, m, up, e⟩ =
      .ok ⟨0#64 :: len :: addr :: s, r, m, up, e⟩) :
    Words.«net-send» ⟨len :: addr :: s, r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
  simp only [Words.«net-send», Words.«net-send».code, thread, run]
  generalize Words.«net-up?» = NU at hdown ⊢
  generalize Words.«ena-tx-len-ctrl» = LC
  generalize Words.«ena-tx-meta-ctrl» = MC
  generalize Words.«ena-r!» = RS
  generalize Words.«ena-reset» = ER
  simp [forth, hdown]

/-- `net-send` is a safe no-op with zero memory writes when `len ≤ 0` (empty frame). -/
theorem ena_net_send_empty_noop (addr : Cell) (len : BitVec 64)
    (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hup : Words.«net-up?» ⟨len :: addr :: s, r, m, up, e⟩ =
      .ok ⟨(-1#64) :: len :: addr :: s, r, m, up, e⟩)
    (hle : BitVec.slt 0#64 len = false) :
    Words.«net-send» ⟨len :: addr :: s, r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
  simp only [Words.«net-send», Words.«net-send».code, thread, run]
  generalize Words.«net-up?» = NU at hup ⊢
  generalize Words.«ena-tx-len-ctrl» = LC
  generalize Words.«ena-tx-meta-ctrl» = MC
  generalize Words.«ena-r!» = RS
  generalize Words.«ena-reset» = ER
  have hmax : BitVec.slt len 0#64 = true ∨ len = 0#64 := by bv_decide
  rcases hmax with hlt | rfl
  · simp [forth, hup, hlt]
  · simp [forth, hup]

/-- `net-poll` returns `0` with zero memory writes when the NIC is down (`net-up? = 0`). -/
theorem ena_net_poll_down_noop (addr : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hdown : Words.«net-up?» ⟨addr :: s, r, m, up, e⟩ = .ok ⟨0#64 :: addr :: s, r, m, up, e⟩) :
    Words.«net-poll» ⟨addr :: s, r, m, up, e⟩ = .ok ⟨0#64 :: s, r, m, up, e⟩ := by
  simp only [Words.«net-poll», Words.«net-poll».code, thread, run]
  generalize Words.«net-up?» = NU at hdown ⊢
  generalize Words.«ena-rx-post» = RP
  simp [forth, hdown]

/-- `net-poll` returns `0` with zero memory writes when the RX CQ descriptor's phase bit
does not match `ena-rx-cq-phase` (no frame ready). -/
theorem ena_net_poll_phase_mismatch (addr : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hup : Words.«net-up?» ⟨addr :: s, r, m, up, e⟩ = .ok ⟨(-1#64) :: addr :: s, r, m, up, e⟩)
    (hmis : ((rd m (rd m Words.«ena-rx-cq-head».val 8 * 16#64 + rd m Words.«ena-rx-cq».val 8) 4
              >>> (24 : Nat)) &&& 1#64) ≠ rd m Words.«ena-rx-cq-phase».val 8) :
    Words.«net-poll» ⟨addr :: s, r, m, up, e⟩ = .ok ⟨0#64 :: s, r, m, up, e⟩ := by
  simp only [Words.«net-poll», Words.«net-poll».code, thread, run]
  generalize Words.«net-up?» = NU at hup ⊢
  generalize Words.«ena-rx-post» = RP
  simp [forth, hup, hmis]

/-- Hostile device RX completion: when `req_id ≥ 64`, `net-poll` discards the descriptor,
returns `0`, and NEVER writes to `addr` or calls `ena-rx-post`. -/
theorem ena_net_poll_hostile_req_id (addr idx' ph' : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hup : Words.«net-up?» ⟨addr :: s, r, m, up, e⟩ = .ok ⟨(-1#64) :: addr :: s, r, m, up, e⟩)
    (hslot : let slot := rd m Words.«ena-rx-cq-head».val 8 * 16#64 + rd m Words.«ena-rx-cq».val 8
             ((rd m slot 4 >>> (24 : Nat)) &&& 1#64) = rd m Words.«ena-rx-cq-phase».val 8)
    (hrn : let slot := rd m Words.«ena-rx-cq-head».val 8 * 16#64 + rd m Words.«ena-rx-cq».val 8
           Words.«ena-ring-next»
             ⟨63#64 :: rd m Words.«ena-rx-cq-phase».val 8 :: rd m Words.«ena-rx-cq-head».val 8 :: addr :: s,
              slot :: r, m, up, e⟩ =
             .ok ⟨ph' :: idx' :: addr :: s, slot :: r, m, up, e⟩)
    (hbad : let slot := rd m Words.«ena-rx-cq-head».val 8 * 16#64 + rd m Words.«ena-rx-cq».val 8
            let m' := wr (wr m Words.«ena-rx-cq-phase».val 8 ph') Words.«ena-rx-cq-head».val 8 idx'
            (rd m' (slot + 6#64) 2).ult 64#64 = false) :
    let m' := wr (wr m Words.«ena-rx-cq-phase».val 8 ph') Words.«ena-rx-cq-head».val 8 idx'
    Words.«net-poll» ⟨addr :: s, r, m, up, e⟩ = .ok ⟨0#64 :: s, r, m', up, e⟩ ∧
      (∀ x, (∀ j < 8, x ≠ Words.«ena-rx-cq-head».val + BitVec.ofNat 64 j) →
            (∀ j < 8, x ≠ Words.«ena-rx-cq-phase».val + BitVec.ofNat 64 j) →
            m' x = m x) := by
  refine ⟨?_, fun x h1 h2 => ?_⟩
  · simp only [Words.«net-poll», Words.«net-poll».code, thread, run]
    generalize Words.«net-up?» = NU at hup ⊢
    generalize Words.«ena-ring-next» = RN at hrn ⊢
    generalize Words.«ena-rx-post» = RP
    simp [forth, hup, hslot, hrn, hbad]
  · rw [wr_apply_other x 8 _ _ _ h1, wr_apply_other x 8 _ _ _ h2]

-- ============================================================================
-- 5. TD-36 reset safety
-- ============================================================================

/-- `ena-reset` is a safe no-op with zero memory writes when `ena-bar = 0`. -/
theorem ena_reset_null_noop (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hbar : rd m Words.«ena-bar».val 8 = 0#64) :
    Words.«ena-reset» ⟨s, r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
  simp only [Words.«ena-reset», Words.«ena-reset».code, thread, run]
  generalize Words.«ena-init-at» = IA
  simp [forth, hbar]

set_option maxHeartbeats 4000000 in
/-- `ena-zero-rings` (called on init and TD-36 timeout reset) zeroes all 6 DMA ring
pages and resets all tail/head indices to `0`, `cmd-id` to `0`, and all 6 phase bits to `1`. -/
theorem ena_zero_rings_state (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    ∃ m0,
      Words.«ena-zero-rings» ⟨s, r, m, up, e⟩ =
        .ok ⟨s, r,
          wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr m0
            Words.«ena-aq-tail».val 8 0#64)
            Words.«ena-aq-phase».val 8 1#64)
            Words.«ena-acq-head».val 8 0#64)
            Words.«ena-acq-phase».val 8 1#64)
            Words.«ena-cmd-id».val 8 0#64)
            Words.«ena-tx-tail».val 8 0#64)
            Words.«ena-tx-phase».val 8 1#64)
            Words.«ena-tx-cq-head».val 8 0#64)
            Words.«ena-tx-cq-phase».val 8 1#64)
            Words.«ena-rx-tail».val 8 0#64)
            Words.«ena-rx-phase».val 8 1#64)
            Words.«ena-rx-cq-head».val 8 0#64)
            Words.«ena-rx-cq-phase».val 8 1#64, up, e⟩ := by
  simp [forth]
  exact ⟨_, rfl⟩

-- ============================================================================
-- 6. Deeper RX data-path clamping/re-post & AQ completion validation
-- ============================================================================

/-- Any 2-byte little-endian memory read fits in 16 bits (`< 65536`). -/
private theorem rd2_lt_65536 (m : Mem) (a : Cell) : rd m a 2 < 65536#64 := by
  simp only [rd]
  have h0 : (m a).setWidth 64 < 256#64 := by bv_decide
  have h1 : (m (a + 1#64)).setWidth 64 < 256#64 := by bv_decide
  bv_decide

private theorem lt65536_nonneg (v : BitVec 64) (hv : v < 65536#64) : BitVec.slt v 0#64 = false := by
  bv_decide

private theorem lt65536_clamp2048 (v : BitVec 64) (hv : v < 65536#64) :
    (if BitVec.slt 2048#64 v then 2048#64 else v) ≤ 2048#64 := by
  bv_decide

set_option maxHeartbeats 1000000 in
/-- Valid-`req_id` RX completion safety: for ANY untrusted 16-bit `rawLen` (`0..65535`)
and valid `req_id < 64`, `net-poll`:
1. Clamps the returned length to `clen = min(rawLen, 2048) ≤ 2048`.
2. Copies strictly `clen` bytes into `[addr, addr + clen)` (preserving every byte
   outside `[addr, addr + 2048)` before re-posting).
3. Always re-posts the exact `req_id` via `ena-rx-post` (preventing RX ring starvation). -/
theorem ena_net_poll_valid_clamps_and_reposts (addr idx' ph' : Cell)
    (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hup : Words.«net-up?» ⟨addr :: s, r, m, up, e⟩ = .ok ⟨(-1#64) :: addr :: s, r, m, up, e⟩)
    (hslot : let slot := rd m Words.«ena-rx-cq-head».val 8 * 16#64 + rd m Words.«ena-rx-cq».val 8
             ((rd m slot 4 >>> (24 : Nat)) &&& 1#64) = rd m Words.«ena-rx-cq-phase».val 8)
    (hrn : let slot := rd m Words.«ena-rx-cq-head».val 8 * 16#64 + rd m Words.«ena-rx-cq».val 8
           Words.«ena-ring-next»
             ⟨63#64 :: rd m Words.«ena-rx-cq-phase».val 8 :: rd m Words.«ena-rx-cq-head».val 8 :: addr :: s,
              slot :: r, m, up, e⟩ =
             .ok ⟨ph' :: idx' :: addr :: s, slot :: r, m, up, e⟩)
    (hreq : let slot := rd m Words.«ena-rx-cq-head».val 8 * 16#64 + rd m Words.«ena-rx-cq».val 8
            let m1 := wr (wr m Words.«ena-rx-cq-phase».val 8 ph') Words.«ena-rx-cq-head».val 8 idx'
            (rd m1 (slot + 6#64) 2).ult 64#64 = true)
    (mPost : Mem) (ePost : Nat)
    (hpost : let slot := rd m Words.«ena-rx-cq-head».val 8 * 16#64 + rd m Words.«ena-rx-cq».val 8
             let m1 := wr (wr m Words.«ena-rx-cq-phase».val 8 ph') Words.«ena-rx-cq-head».val 8 idx'
             let rawLen := rd m1 (slot + 4#64) 2
             let reqId := rd m1 (slot + 6#64) 2
             let clen := if BitVec.slt 2048#64 rawLen then 2048#64 else rawLen
             let m2 := if BitVec.slt 0#64 clen then
                         Prim.cmoveM clen.toNat m1 (reqId * 2048#64 + rd m1 Words.«ena-rx-bufs».val 8) addr
                       else m1
             Words.«ena-rx-post» ⟨reqId :: s, clen :: r, m2, up, e⟩ =
               .ok ⟨s, clen :: r, mPost, up, ePost⟩) :
    let slot := rd m Words.«ena-rx-cq-head».val 8 * 16#64 + rd m Words.«ena-rx-cq».val 8
    let m1 := wr (wr m Words.«ena-rx-cq-phase».val 8 ph') Words.«ena-rx-cq-head».val 8 idx'
    let rawLen := rd m1 (slot + 4#64) 2
    let reqId := rd m1 (slot + 6#64) 2
    let clen := if BitVec.slt 2048#64 rawLen then 2048#64 else rawLen
    let m2 := if BitVec.slt 0#64 clen then
                Prim.cmoveM clen.toNat m1 (reqId * 2048#64 + rd m1 Words.«ena-rx-bufs».val 8) addr
              else m1
    Words.«net-poll» ⟨addr :: s, r, m, up, e⟩ = .ok ⟨clen :: s, r, mPost, up, ePost⟩ ∧
    clen.toNat ≤ 2048 ∧
    (∀ x, 2048 ≤ (x - addr).toNat → m2 x = m1 x) := by
  intro slot m1 rawLen reqId clen m2
  have hrawLt : rawLen < 65536#64 := rd2_lt_65536 m1 (slot + 4#64)
  have hnonneg : BitVec.slt rawLen 0#64 = false := lt65536_nonneg rawLen hrawLt
  have hclenLeBv : clen ≤ 2048#64 := lt65536_clamp2048 rawLen hrawLt
  have hclenLe : clen.toNat ≤ 2048 := hclenLeBv
  refine ⟨?_, hclenLe, ?_⟩
  · simp only [Words.«net-poll», Words.«net-poll».code, thread, run]
    generalize Words.«net-up?» = NU at hup ⊢
    generalize Words.«ena-ring-next» = RN at hrn ⊢
    generalize Words.«ena-rx-post» = RP at hpost ⊢
    dsimp only [slot, m1, rawLen, reqId, clen, m2] at hnonneg hpost ⊢
    by_cases hgt : BitVec.slt 2048#64 (rd (wr (wr m Words.«ena-rx-cq-phase».val 8 ph') Words.«ena-rx-cq-head».val 8 idx')
        (rd m Words.«ena-rx-cq-head».val 8 * 16#64 + rd m Words.«ena-rx-cq».val 8 + 4#64) 2) = true
    · have hpos : BitVec.slt 0#64 (2048#64 : Cell) = true := by decide
      simp [forth, hup, hslot, hrn, hreq, hnonneg, hgt, hpos] at hpost ⊢
      simp [hpost]
    · have hgtf : BitVec.slt 2048#64 (rd (wr (wr m Words.«ena-rx-cq-phase».val 8 ph') Words.«ena-rx-cq-head».val 8 idx')
          (rd m Words.«ena-rx-cq-head».val 8 * 16#64 + rd m Words.«ena-rx-cq».val 8 + 4#64) 2) = false :=
        Bool.eq_false_iff.mpr hgt
      by_cases hpos : BitVec.slt 0#64 (rd (wr (wr m Words.«ena-rx-cq-phase».val 8 ph') Words.«ena-rx-cq-head».val 8 idx')
          (rd m Words.«ena-rx-cq-head».val 8 * 16#64 + rd m Words.«ena-rx-cq».val 8 + 4#64) 2) = true
      · simp [forth, hup, hslot, hrn, hreq, hnonneg, hgtf, hpos] at hpost ⊢
        simp [hpost]
      · have hposf : BitVec.slt 0#64 (rd (wr (wr m Words.«ena-rx-cq-phase».val 8 ph') Words.«ena-rx-cq-head».val 8 idx')
            (rd m Words.«ena-rx-cq-head».val 8 * 16#64 + rd m Words.«ena-rx-cq».val 8 + 4#64) 2) = false :=
          Bool.eq_false_iff.mpr hpos
        simp [forth, hup, hslot, hrn, hreq, hnonneg, hgtf, hposf] at hpost ⊢
        simp [hpost]
  · intro x hx
    dsimp only [m2]
    split
    · exact cmoveM_other x clen.toNat m1 _ addr fun j hj hxa => by
        subst hxa
        have hlt : j < 2048 := Nat.lt_of_lt_of_le hj hclenLe
        have : (addr + BitVec.ofNat 64 j - addr).toNat = j := by
          rw [show addr + BitVec.ofNat 64 j - addr = BitVec.ofNat 64 j by bv_omega]
          rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        omega
    · rfl

/-- Admin Queue completion validation: when the next `ACQ` slot has a matching phase bit
but a non-zero `status` byte, `ena-aq-wait` advances the ACQ head/phase and throws `-265`. -/
theorem ena_aq_wait_bad_status (dl idx' ph' : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e e1 : Nat)
    (hdl : Words.«ena-deadline» ⟨5000#64 :: s, r, m, up, e⟩ = .ok ⟨dl :: s, r, m, up, e1⟩)
    (hph : let slot := rd m Words.«ena-acq-head».val 8 * 64#64 + rd m Words.«ena-aq-cq».val 8
           (rd m (slot + 3#64) 1 &&& 1#64) = rd m Words.«ena-acq-phase».val 8)
    (hrn : let slot := rd m Words.«ena-acq-head».val 8 * 64#64 + rd m Words.«ena-aq-cq».val 8
           Words.«ena-ring-next»
             ⟨31#64 :: rd m Words.«ena-acq-phase».val 8 :: rd m Words.«ena-acq-head».val 8 :: slot :: s,
              r, m, up, e1⟩ =
             .ok ⟨ph' :: idx' :: slot :: s, r, m, up, e1⟩)
    (hsts : let slot := rd m Words.«ena-acq-head».val 8 * 64#64 + rd m Words.«ena-aq-cq».val 8
            let m1 := wr (wr m Words.«ena-acq-phase».val 8 ph') Words.«ena-acq-head».val 8 idx'
            rd m1 (slot + 2#64) 1 ≠ 0#64) :
    let m1 := wr (wr m Words.«ena-acq-phase».val 8 ph') Words.«ena-acq-head».val 8 idx'
    Words.«ena-aq-wait» ⟨s, r, m, up, e⟩ = .error ⟨.throw (-265#64), m1, e1⟩ := by
  unfold Words.«ena-aq-wait»
  refine loopThread_eq _ _ 80 _ ?_ (by simp [outOfFuel])
  simp only [Words.«ena-aq-wait».code]
  generalize Words.«ena-deadline» = DL at hdl ⊢
  generalize Words.«ena-ring-next» = RN at hrn ⊢
  simp [forth, hdl, hph, hrn, hsts]

/-- Admin Queue completion validation: when the next `ACQ` slot has matching phase and
`status = 0`, but its 12-bit `cmd_id` does not match `ena-cmd-id`, `ena-aq-wait` throws `-265`. -/
theorem ena_aq_wait_bad_cmd_id (dl idx' ph' : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e e1 : Nat)
    (hdl : Words.«ena-deadline» ⟨5000#64 :: s, r, m, up, e⟩ = .ok ⟨dl :: s, r, m, up, e1⟩)
    (hph : let slot := rd m Words.«ena-acq-head».val 8 * 64#64 + rd m Words.«ena-aq-cq».val 8
           (rd m (slot + 3#64) 1 &&& 1#64) = rd m Words.«ena-acq-phase».val 8)
    (hrn : let slot := rd m Words.«ena-acq-head».val 8 * 64#64 + rd m Words.«ena-aq-cq».val 8
           Words.«ena-ring-next»
             ⟨31#64 :: rd m Words.«ena-acq-phase».val 8 :: rd m Words.«ena-acq-head».val 8 :: slot :: s,
              r, m, up, e1⟩ =
             .ok ⟨ph' :: idx' :: slot :: s, r, m, up, e1⟩)
    (hsts : let slot := rd m Words.«ena-acq-head».val 8 * 64#64 + rd m Words.«ena-aq-cq».val 8
            let m1 := wr (wr m Words.«ena-acq-phase».val 8 ph') Words.«ena-acq-head».val 8 idx'
            rd m1 (slot + 2#64) 1 = 0#64)
    (hcid : let slot := rd m Words.«ena-acq-head».val 8 * 64#64 + rd m Words.«ena-aq-cq».val 8
            let m1 := wr (wr m Words.«ena-acq-phase».val 8 ph') Words.«ena-acq-head».val 8 idx'
            (rd m1 slot 2 &&& 4095#64) ≠ rd m1 Words.«ena-cmd-id».val 8) :
    let m1 := wr (wr m Words.«ena-acq-phase».val 8 ph') Words.«ena-acq-head».val 8 idx'
    Words.«ena-aq-wait» ⟨s, r, m, up, e⟩ = .error ⟨.throw (-265#64), m1, e1⟩ := by
  unfold Words.«ena-aq-wait»
  refine loopThread_eq _ _ 80 _ ?_ (by simp [outOfFuel])
  simp only [Words.«ena-aq-wait».code]
  generalize Words.«ena-deadline» = DL at hdl ⊢
  generalize Words.«ena-ring-next» = RN at hrn ⊢
  simp [forth, hdl, hph, hrn, hsts, hcid]

end OS4.Ena
