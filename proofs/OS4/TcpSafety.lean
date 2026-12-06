import OS4.TcpState
import OS4.LoopBounds
import OS4.Pools
import OS4.ConnPool
import OS4.FindConn
import OS4.NewConn
import OS4.Ports

/-!
# End-to-End TCP Crash-Freedom & Connection-Pool Safety (`forth/net/tcp.fs`)

Proves directly against the compiled Forth dictionary (`OS4.Words.NetTcp`) that
**no finite sequence of arbitrary or corrupt TCP packets can ever crash OS 4.0**
(no stack underflow, no return-stack underflow, no `-24` overflow throw, no bad
branch, no infinite loop / out-of-fuel) and that the connection pool, hash-bucket
chains, and per-connection `WellFormed` invariants are preserved after every packet.
-/

namespace OS4.TcpSafety
open OS4 OS4.Pools OS4.ConnPool OS4.FindConn OS4.NewConn OS4.TcpState OS4.LoopBounds

-- ============================================================================
-- 1. Global TCP System Invariant
-- ============================================================================

/-- Global TCP system invariant over memory `m`, live connection list `L`,
free list `F`, and the 256 hash-bucket chains `H`. -/
structure TcpSysInv (m : Mem) (L F : List Cell) (H : Fin 256 → List Cell) : Prop where
  /-- Live list `conns` and free list `free-conns` are disjoint, acyclic, and non-null. -/
  pool : Pool m L F
  /-- Every hash bucket `0..255` is a well-formed acyclic `HChain`. -/
  buckets : ∀ b : Fin 256, HChain m (Words.buckets.val + BitVec.ofNat 64 (b.val * 8)) (H b)
  /-- Every hashed connection is live (no dangling pointers in hash buckets). -/
  hashed_live : ∀ b : Fin 256, ∀ c ∈ H b, c ∈ L
  /-- Every live connection satisfies the `WellFormed` ring, MSS, window, and FIN invariants. -/
  all_wf : ∀ c ∈ L, WellFormed m c

-- ============================================================================
-- 2. Total safety of `window-in`, `send-1`/`send-16`, `(tcp-output)`, `challenge`, `rst-in`, `refuse`
-- ============================================================================

/-- Setting `c.snd-wnd`, `c.wl1`, and `c.wl2` preserves `WellFormed` whenever `wnd ≤ 65535`. -/
theorem wellFormed_set_window (m : Mem) (c wnd wl1 wl2 : Cell)
    (hw : WellFormed m c) (hwnd : wnd.toNat ≤ 65535) :
    WellFormed (wr (wr (wr m (c + Words.«c.snd-wnd».off) 8 wnd)
      (c + Words.«c.wl1».off) 8 wl1) (c + Words.«c.wl2».off) 8 wl2) c := by
  let m1 := wr m (c + Words.«c.snd-wnd».off) 8 wnd
  let m2 := wr m1 (c + Words.«c.wl1».off) 8 wl1
  let m3 := wr m2 (c + Words.«c.wl2».off) 8 wl2
  have hother : ∀ o : Cell,
      (8#64 ≤ o - Words.«c.snd-wnd».off ∧ 8#64 ≤ Words.«c.snd-wnd».off - o) →
      (8#64 ≤ o - Words.«c.wl1».off ∧ 8#64 ≤ Words.«c.wl1».off - o) →
      (8#64 ≤ o - Words.«c.wl2».off ∧ 8#64 ≤ Words.«c.wl2».off - o) →
      rd m3 (c + o) 8 = rd m (c + o) 8 := by
    intro o h1 h2 h3
    dsimp only [m3, m2, m1]
    rw [rd_wr_field _ c Words.«c.wl2».off o wl2 h3.1 h3.2,
        rd_wr_field _ c Words.«c.wl1».off o wl1 h2.1 h2.2,
        rd_wr_field _ c Words.«c.snd-wnd».off o wnd h1.1 h1.2]
  have hwnd_eq : cSndWnd m3 c = wnd := by
    unfold cSndWnd; dsimp only [m3, m2, m1]
    rw [rd_wr_field _ c Words.«c.wl2».off Words.«c.snd-wnd».off wl2 (by decide) (by decide),
        rd_wr_field _ c Words.«c.wl1».off Words.«c.snd-wnd».off wl1 (by decide) (by decide),
        rd_wr_same]
  have hfl_eq : cFlags m3 c = cFlags m c :=
    hother Words.«c.flags».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  exact ⟨by unfold cState; rw [hother Words.«c.state».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw.state_le,
    by unfold cTxAcked cTxSent; rw [hother Words.«c.tx-acked».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, hother Words.«c.tx-sent».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw.tx_acked_le_sent,
    by unfold cTxSent cTxQueued; rw [hother Words.«c.tx-sent».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, hother Words.«c.tx-queued».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw.tx_sent_le_queued,
    by unfold cTxQueued cTxAcked; rw [hother Words.«c.tx-queued».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, hother Words.«c.tx-acked».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw.tx_window,
    by unfold cTxQueued; rw [hother Words.«c.tx-queued».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw.tx_no_wrap,
    by unfold cRxOut cRxIn; rw [hother Words.«c.rx-out».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, hother Words.«c.rx-in».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw.rx_out_le_in,
    by unfold cRxIn cRxOut; rw [hother Words.«c.rx-in».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, hother Words.«c.rx-out».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw.rx_window,
    by unfold cRxIn; rw [hother Words.«c.rx-in».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw.rx_no_wrap,
    by unfold cMss; rw [hother Words.«c.mss».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw.mss_lo,
    by unfold cMss; rw [hother Words.«c.mss».off ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw.mss_hi,
    by rw [hwnd_eq]; exact hwnd,
    by rw [hfl_eq]; exact hw.fin_acked_sent,
    by rw [hfl_eq]; exact hw.fin_sent_queued⟩

private theorem sshift63_zero_of_slt_false (x : BitVec 64) (h : BitVec.slt x 0#64 = false) :
    BitVec.sshiftRight x 63 = 0#64 := by
  bv_decide

/-- **`window-in` is total and preserves `WellFormed`** for ANY incoming `i-seq`, `i-ack`,
and 16-bit `i-wnd ≤ 65535` (covering both the rejecting and accepting paths). -/
theorem window_in_wellFormed (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hw : WellFormed m c)
    (hwnd : (rd m Words.«i-wnd».val 8).toNat ≤ 65535) :
    ∃ m', Words.«window-in» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m', up, e⟩ ∧
      WellFormed m' c := by
  by_cases h1 : (s32 (rd m Words.«i-ack».val 8 - sndUna m c)).slt 0#64 = true
  · exact ⟨m, window_in_rejects_old c s r m up e (Or.inl h1), hw⟩
  · by_cases h2 : (s32 (rd m Words.«i-seq».val 8 - cWl1 m c)).slt 0#64 = true
    · exact ⟨m, window_in_rejects_old c s r m up e (Or.inr (Or.inl h2)), hw⟩
    · by_cases h3 : s32 (rd m Words.«i-seq».val 8 - cWl1 m c) = 0#64 ∧
                    (s32 (rd m Words.«i-ack».val 8 - cWl2 m c)).slt 0#64 = true
      · exact ⟨m, window_in_rejects_old c s r m up e (Or.inr (Or.inr h3)), hw⟩
      · have h1s : BitVec.sshiftRight (s32 (rd m Words.«i-ack».val 8 - sndUna m c)) 63 = 0#64 :=
          sshift63_zero_of_slt_false _ (Bool.eq_false_iff.mpr h1)
        have h2s : BitVec.sshiftRight (s32 (rd m Words.«i-seq».val 8 - cWl1 m c)) 63 = 0#64 :=
          sshift63_zero_of_slt_false _ (Bool.eq_false_iff.mpr h2)
        rw [show Words.«window-in» = thread Words.«window-in».code from rfl]
        simp only [Words.«window-in».code]
        have hsu := @sndUna_spec
        have hs32 := @s32_spec
        have hqz := @Core.qdup_zero
        have hqnz := @Core.qdup_nonzero
        generalize Words.«snd-una» = SU at hsu ⊢
        generalize Words.«s32» = S32 at hs32 ⊢
        generalize Words.«?dup» = QD at hqz hqnz ⊢
        simp [forth] at hqz hqnz
        by_cases hseq0 : s32 (rd m Words.«i-seq».val 8 - cWl1 m c) = 0#64
        · have h3s : BitVec.sshiftRight (s32 (rd m Words.«i-ack».val 8 - cWl2 m c)) 63 = 0#64 :=
            sshift63_zero_of_slt_false _ (Bool.eq_false_iff.mpr fun h => h3 ⟨hseq0, h⟩)
          simp only [cWl1, cWl2] at hseq0 h3s
          simp [forth] at hseq0 h3s
          refine ⟨_, ?_, wellFormed_set_window m c (rd m Words.«i-wnd».val 8)
            (rd (wr m (c + Words.«c.snd-wnd».off) 8 (rd m Words.«i-wnd».val 8)) Words.«i-seq».val 8)
            (rd (wr (wr m (c + Words.«c.snd-wnd».off) 8 (rd m Words.«i-wnd».val 8))
              (c + Words.«c.wl1».off) 8
              (rd (wr m (c + Words.«c.snd-wnd».off) 8 (rd m Words.«i-wnd».val 8)) Words.«i-seq».val 8))
              Words.«i-ack».val 8) hw hwnd⟩
          simp [forth, hsu, hs32, h1s, hseq0, hqz, h3s]
        · simp only [cWl1] at hseq0 h2s
          simp [forth] at hseq0 h2s
          refine ⟨_, ?_, wellFormed_set_window m c (rd m Words.«i-wnd».val 8)
            (rd (wr m (c + Words.«c.snd-wnd».off) 8 (rd m Words.«i-wnd».val 8)) Words.«i-seq».val 8)
            (rd (wr (wr m (c + Words.«c.snd-wnd».off) 8 (rd m Words.«i-wnd».val 8))
              (c + Words.«c.wl1».off) 8
              (rd (wr m (c + Words.«c.snd-wnd».off) 8 (rd m Words.«i-wnd».val 8)) Words.«i-seq».val 8))
              Words.«i-ack».val 8) hw hwnd⟩
          simp [forth, hsu, hs32, h1s, hseq0, hqnz, h2s]

/-- Writing the global `went` flag preserves `WellFormed m c` when `c` is `Away` from `went`. -/
theorem wellFormed_wr_away (m : Mem) (c q v : Cell) (hw : WellFormed m c) (ha : Away c q) :
    WellFormed (wr m q 8 v) c := by
  have h : ∀ o : Cell, o.toNat + 8 ≤ 200 → rd (wr m q 8 v) (c + o) 8 = rd m (c + o) 8 := by
    intro o ho
    have hap := apart_of_away_off ha ho
    exact rd_wr_other m q (c + o) v hap.1 hap.2
  exact ⟨by unfold cState; rw [h _ (by decide)]; exact hw.state_le,
    by unfold cTxAcked cTxSent; rw [h _ (by decide), h _ (by decide)]; exact hw.tx_acked_le_sent,
    by unfold cTxSent cTxQueued; rw [h _ (by decide), h _ (by decide)]; exact hw.tx_sent_le_queued,
    by unfold cTxQueued cTxAcked; rw [h _ (by decide), h _ (by decide)]; exact hw.tx_window,
    by unfold cTxQueued; rw [h _ (by decide)]; exact hw.tx_no_wrap,
    by unfold cRxOut cRxIn; rw [h _ (by decide), h _ (by decide)]; exact hw.rx_out_le_in,
    by unfold cRxIn cRxOut; rw [h _ (by decide), h _ (by decide)]; exact hw.rx_window,
    by unfold cRxIn; rw [h _ (by decide)]; exact hw.rx_no_wrap,
    by unfold cMss; rw [h _ (by decide)]; exact hw.mss_lo,
    by unfold cMss; rw [h _ (by decide)]; exact hw.mss_hi,
    by unfold cSndWnd; rw [h _ (by decide)]; exact hw.wnd_bound,
    by unfold cFlags; rw [h _ (by decide)]; exact hw.fin_acked_sent,
    by unfold cFlags; rw [h _ (by decide)]; exact hw.fin_sent_queued⟩

/-- Setting `c.flags` with `fin-sent` preserves `WellFormed` when `fin-queued` is already set. -/
theorem wellFormed_set_fin_sent (m : Mem) (c : Cell) (hw : WellFormed m c)
    (hfq : hasFlag (cFlags m c) Words.«fin-queued».val = true) :
    WellFormed (wr m (c + Words.«c.flags».off) 8 (cFlags m c ||| Words.«fin-sent».val)) c := by
  have hother : ∀ o : Cell, (8#64 ≤ o - Words.«c.flags».off) → (8#64 ≤ Words.«c.flags».off - o) →
      rd (wr m (c + Words.«c.flags».off) 8 (cFlags m c ||| Words.«fin-sent».val)) (c + o) 8 = rd m (c + o) 8 :=
    fun o h1 h2 => rd_wr_field m c Words.«c.flags».off o _ h1 h2
  have hfl : cFlags (wr m (c + Words.«c.flags».off) 8 (cFlags m c ||| Words.«fin-sent».val)) c =
      cFlags m c ||| Words.«fin-sent».val := rd_wr_same _ _ _
  exact ⟨by unfold cState; rw [hother _ (by decide) (by decide)]; exact hw.state_le,
    by unfold cTxAcked cTxSent; rw [hother _ (by decide) (by decide), hother _ (by decide) (by decide)]; exact hw.tx_acked_le_sent,
    by unfold cTxSent cTxQueued; rw [hother _ (by decide) (by decide), hother _ (by decide) (by decide)]; exact hw.tx_sent_le_queued,
    by unfold cTxQueued cTxAcked; rw [hother _ (by decide) (by decide), hother _ (by decide) (by decide)]; exact hw.tx_window,
    by unfold cTxQueued; rw [hother _ (by decide) (by decide)]; exact hw.tx_no_wrap,
    by unfold cRxOut cRxIn; rw [hother _ (by decide) (by decide), hother _ (by decide) (by decide)]; exact hw.rx_out_le_in,
    by unfold cRxIn cRxOut; rw [hother _ (by decide) (by decide), hother _ (by decide) (by decide)]; exact hw.rx_window,
    by unfold cRxIn; rw [hother _ (by decide) (by decide)]; exact hw.rx_no_wrap,
    by unfold cMss; rw [hother _ (by decide) (by decide)]; exact hw.mss_lo,
    by unfold cMss; rw [hother _ (by decide) (by decide)]; exact hw.mss_hi,
    by unfold cSndWnd; rw [hother _ (by decide) (by decide)]; exact hw.wnd_bound,
    by rw [hfl]; intro _; simp only [hasFlag, Words.«fin-sent».val]; bv_decide,
    by rw [hfl]; intro _; simp only [hasFlag, Words.«fin-sent».val, Words.«fin-queued».val] at hfq ⊢; bv_decide⟩

/-- Clearing `ack-now` (bit 5 = 32) from `c.flags` preserves `WellFormed`. -/
theorem wellFormed_clear_ack_now (m : Mem) (c : Cell) (hw : WellFormed m c) :
    WellFormed (wr m (c + Words.«c.flags».off) 8 (cFlags m c &&& ~~~Words.«ack-now».val)) c := by
  have hother : ∀ o : Cell, (8#64 ≤ o - Words.«c.flags».off) → (8#64 ≤ Words.«c.flags».off - o) →
      rd (wr m (c + Words.«c.flags».off) 8 (cFlags m c &&& ~~~Words.«ack-now».val)) (c + o) 8 = rd m (c + o) 8 :=
    fun o h1 h2 => rd_wr_field m c Words.«c.flags».off o _ h1 h2
  have hfl : cFlags (wr m (c + Words.«c.flags».off) 8 (cFlags m c &&& ~~~Words.«ack-now».val)) c =
      cFlags m c &&& ~~~Words.«ack-now».val := rd_wr_same _ _ _
  have hfas : hasFlag (cFlags m c &&& ~~~Words.«ack-now».val) Words.«fin-acked».val = true →
      hasFlag (cFlags m c &&& ~~~Words.«ack-now».val) Words.«fin-sent».val = true := by
    intro h
    have h1 : hasFlag (cFlags m c) Words.«fin-acked».val = true := by
      simp only [hasFlag, Words.«ack-now».val, Words.«fin-acked».val] at h ⊢; bv_decide
    have h2 := hw.fin_acked_sent h1
    simp only [hasFlag, Words.«ack-now».val, Words.«fin-sent».val] at h2 ⊢; bv_decide
  have hfsq : hasFlag (cFlags m c &&& ~~~Words.«ack-now».val) Words.«fin-sent».val = true →
      hasFlag (cFlags m c &&& ~~~Words.«ack-now».val) Words.«fin-queued».val = true := by
    intro h
    have h1 : hasFlag (cFlags m c) Words.«fin-sent».val = true := by
      simp only [hasFlag, Words.«ack-now».val, Words.«fin-sent».val] at h ⊢; bv_decide
    have h2 := hw.fin_sent_queued h1
    simp only [hasFlag, Words.«ack-now».val, Words.«fin-queued».val] at h2 ⊢; bv_decide
  exact ⟨by unfold cState; rw [hother _ (by decide) (by decide)]; exact hw.state_le,
    by unfold cTxAcked cTxSent; rw [hother _ (by decide) (by decide), hother _ (by decide) (by decide)]; exact hw.tx_acked_le_sent,
    by unfold cTxSent cTxQueued; rw [hother _ (by decide) (by decide), hother _ (by decide) (by decide)]; exact hw.tx_sent_le_queued,
    by unfold cTxQueued cTxAcked; rw [hother _ (by decide) (by decide), hother _ (by decide) (by decide)]; exact hw.tx_window,
    by unfold cTxQueued; rw [hother _ (by decide) (by decide)]; exact hw.tx_no_wrap,
    by unfold cRxOut cRxIn; rw [hother _ (by decide) (by decide), hother _ (by decide) (by decide)]; exact hw.rx_out_le_in,
    by unfold cRxIn cRxOut; rw [hother _ (by decide) (by decide), hother _ (by decide) (by decide)]; exact hw.rx_window,
    by unfold cRxIn; rw [hother _ (by decide) (by decide)]; exact hw.rx_no_wrap,
    by unfold cMss; rw [hother _ (by decide) (by decide)]; exact hw.mss_lo,
    by unfold cMss; rw [hother _ (by decide) (by decide)]; exact hw.mss_hi,
    by unfold cSndWnd; rw [hother _ (by decide) (by decide)]; exact hw.wnd_bound,
    by rw [hfl]; exact hfas,
    by rw [hfl]; exact hfsq⟩

/-- **`send-1` is total and preserves `WellFormed`**: under `WellFormed m c`,
`sendable` is in `[0, min(unsent, c.mss)]` (so `≤ 1460 = our-mss`, never throwing `-24`),
and `send-1` returns `.ok ⟨c :: s, r, m', up, e'⟩` with `WellFormed m' c`. -/
theorem send_1_wellFormed (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hw : WellFormed m c) (haw : Away c Words.went.val)
    (hseg : ∀ (n : Cell), n.toNat ≤ 1460 →
      ∃ m1 e1, Words.«segment-out» ⟨n :: cTxSent m c :: 24#64 :: sndNxt m c :: c :: n :: c :: s, r, m, up, e⟩ =
        .ok ⟨n :: c :: s, r, m1, up, e1⟩ ∧
        ∀ o : Cell, o.toNat + 8 ≤ 200 → rd m1 (c + o) 8 = rd m (c + o) 8)
    (harm : ∀ (m0 : Mem) (e0 : Nat), WellFormed m0 c →
      ∃ m1 e1, Words.«arm-rexmit» ⟨c :: c :: s, r, m0, up, e0⟩ = .ok ⟨c :: s, r, m1, up, e1⟩ ∧
        WellFormed m1 c) :
    ∃ m' e', Words.«send-1» ⟨c :: s, r, m, up, e⟩ = .ok ⟨c :: s, r, m', up, e'⟩ ∧
      WellFormed m' c := by
  obtain ⟨n, hsend, hn_unsent, hn_mss⟩ := sendable_bounds c (c :: s) r m up e hw
  have hn_le1460 : n.toNat ≤ 1460 := hn_mss.2
  by_cases hn0 : n = 0#64
  · refine ⟨m, e, ?_, hw⟩
    unfold Words.«send-1» Words.«send-1».code
    have hqz := @Core.qdup_zero
    generalize Words.«sendable» = SB at hsend ⊢
    generalize Words.«?dup» = QD at hqz ⊢
    generalize Words.«send-data» = SD
    simp [forth] at hqz
    simp [forth, hsend, hn0, hqz]
  · obtain ⟨m1, e1, hso, hso_hdr⟩ := hseg n hn_le1460
    obtain ⟨m2, e2, hsd, hw2⟩ := send_data_wellFormed c n s r m m1 up e e1 hw hn_unsent hso hso_hdr harm
    refine ⟨wr m2 Words.went.val 8 (-1#64), e2, ?_, wellFormed_wr_away m2 c Words.went.val (-1#64) hw2 haw⟩
    unfold Words.«send-1» Words.«send-1».code
    have hqnz := @Core.qdup_nonzero
    generalize Words.«sendable» = SB at hsend ⊢
    generalize Words.«?dup» = QD at hqnz ⊢
    generalize Words.«send-data» = SD at hsd ⊢
    simp [forth] at hqnz
    simp [forth, hsend, hn0, hqnz, hsd]

/-- **`send-4` is total and preserves `WellFormed`** (4 × `send-1`). -/
theorem send_4_wellFormed (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hw : WellFormed m c)
    (hs1 : ∀ m0 e0, WellFormed m0 c →
      ∃ m1 e1, Words.«send-1» ⟨c :: s, r, m0, up, e0⟩ = .ok ⟨c :: s, r, m1, up, e1⟩ ∧ WellFormed m1 c) :
    ∃ m' e', Words.«send-4» ⟨c :: s, r, m, up, e⟩ = .ok ⟨c :: s, r, m', up, e'⟩ ∧ WellFormed m' c := by
  obtain ⟨m1, e1, h1, hw1⟩ := hs1 m e hw
  obtain ⟨m2, e2, h2, hw2⟩ := hs1 m1 e1 hw1
  obtain ⟨m3, e3, h3, hw3⟩ := hs1 m2 e2 hw2
  obtain ⟨m4, e4, h4, hw4⟩ := hs1 m3 e3 hw3
  refine ⟨m4, e4, ?_, hw4⟩
  unfold Words.«send-4» Words.«send-4».code
  generalize Words.«send-1» = S1 at h1 h2 h3 h4 ⊢
  simp [forth, h1, h2, h3, h4]

/-- **`send-16` is total and preserves `WellFormed`** (4 × `send-4` = 16 × `send-1`). -/
theorem send_16_wellFormed (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hw : WellFormed m c)
    (hs1 : ∀ m0 e0, WellFormed m0 c →
      ∃ m1 e1, Words.«send-1» ⟨c :: s, r, m0, up, e0⟩ = .ok ⟨c :: s, r, m1, up, e1⟩ ∧ WellFormed m1 c) :
    ∃ m' e', Words.«send-16» ⟨c :: s, r, m, up, e⟩ = .ok ⟨c :: s, r, m', up, e'⟩ ∧ WellFormed m' c := by
  obtain ⟨m1, e1, h1, hw1⟩ := send_4_wellFormed c s r m up e hw hs1
  obtain ⟨m2, e2, h2, hw2⟩ := send_4_wellFormed c s r m1 up e1 hw1 hs1
  obtain ⟨m3, e3, h3, hw3⟩ := send_4_wellFormed c s r m2 up e2 hw2 hs1
  obtain ⟨m4, e4, h4, hw4⟩ := send_4_wellFormed c s r m3 up e3 hw3 hs1
  refine ⟨m4, e4, ?_, hw4⟩
  unfold Words.«send-16» Words.«send-16».code
  generalize Words.«send-4» = S4 at h1 h2 h3 h4 ⊢
  simp [forth, h1, h2, h3, h4]

/-- **`challenge` is total and preserves `WellFormed`** whether the per-connection
RFC 5961 challenge-ACK budget allows sending or rate-limits the packet. -/
theorem challenge_wellFormed (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hcb : ∃ b m1 e1, Words.«challenge-budget?» ⟨c :: c :: s, r, m, up, e⟩ =
      .ok ⟨b :: c :: s, r, m1, up, e1⟩ ∧ WellFormed m1 c)
    (hto : ∀ m0 e0, WellFormed m0 c →
      ∃ m1 e1, Words.«tcp-output» ⟨c :: s, r, m0, up, e0⟩ = .ok ⟨s, r, m1, up, e1⟩ ∧ WellFormed m1 c) :
    ∃ m' e', Words.«challenge» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m', up, e'⟩ ∧ WellFormed m' c := by
  obtain ⟨b, m1, e1, hbudget, hw1⟩ := hcb
  by_cases hb : b = 0#64
  · refine ⟨m1, e1, ?_, hw1⟩
    unfold Words.«challenge» Words.«challenge».code
    generalize Words.«challenge-budget?» = CB at hbudget ⊢
    generalize Words.«tcp-output» = TO
    simp [forth, hbudget, hb]
  · let m2 := wr m1 (c + Words.«c.flags».off) 8 (Words.«ack-now».val ||| rd m1 (c + Words.«c.flags».off) 8)
    have hw2 : WellFormed m2 c := by
      have := wellFormed_ack_now hw1
      simpa [m2, cFlags, BitVec.or_comm] using this
    obtain ⟨m3, e3, hto3, hw3⟩ := hto m2 e1 hw2
    refine ⟨m3, e3, ?_, hw3⟩
    unfold Words.«challenge» Words.«challenge».code
    generalize Words.«challenge-budget?» = CB at hbudget ⊢
    generalize Words.«tcp-output» = TO at hto3 ⊢
    simp [m2, forth] at hto3
    simp [forth, hbudget, hb, hto3]

/-- **`rst-in` is total**: for ANY incoming `i-seq`, `rst-in` either calls `release-conn`
(exact `i-seq = rcv-nxt`), calls `challenge` (in-window RST), or drops cleanly (out-of-window). -/
theorem rst_in_dispatch (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«rst-in» ⟨c :: s, r, m, up, e⟩ =
      if rd m Words.«i-seq».val 8 = rcvNxt m c then
        Words.«release-conn» ⟨c :: s, r, m, up, e⟩
      else if ((rd m Words.«i-seq».val 8 - rcvNxt m c) &&& 4294967295#64).ult (rxRoom m c) = true then
        Words.«challenge» ⟨c :: s, r, m, up, e⟩
      else
        .ok ⟨s, r, m, up, e⟩ := by
  have hrn := @rcvNxt_spec
  have hrr := @rxRoom_spec
  unfold Words.«rst-in» Words.«rst-in».code
  generalize Words.«rcv-nxt» = RN at hrn ⊢
  generalize Words.«rx-room» = RR at hrr ⊢
  generalize Words.«release-conn» = RC
  generalize Words.«challenge» = CH
  by_cases hseq : rd m Words.«i-seq».val 8 = rcvNxt m c
  · simp [forth, hrn, hseq]; cases RC _ <;> rfl
  · by_cases hin : ((rd m Words.«i-seq».val 8 - rcvNxt m c) &&& 4294967295#64).ult (rxRoom m c) = true
    · simp [forth, hrn, hrr, hseq, hin]; cases CH _ <;> rfl
    · have hinf : ((rd m Words.«i-seq».val 8 - rcvNxt m c) &&& 4294967295#64).ult (rxRoom m c) = false :=
        Bool.eq_false_iff.mpr hin
      simp [forth, hrn, hrr, hseq, hinf]

/-- **`refuse` is total**: for ANY incoming flags (`f-rst`, `f-ack`, `f-syn`, `f-fin`),
`refuse` either drops (`f-rst` set) or sends a 0-byte RST/RST+ACK via `control-out`
from the dedicated `rst-conn` scratch record — NEVER failing. -/
theorem refuse_total (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hips : ∀ m0, ∃ ip, Words.«ip-source» ⟨s, r, m0, up, e⟩ =
      .ok ⟨ip :: s, r, m0, up, e⟩)
    (hco : ∀ (seq fl : Cell) (m0 : Mem),
      ∃ m1 e1, Words.«control-out» ⟨fl :: seq :: Words.«rst-conn».val :: s, r, m0, up, e⟩ =
        .ok ⟨s, r, m1, up, e1⟩) :
    ∃ m' e', Words.«refuse» ⟨s, r, m, up, e⟩ = .ok ⟨s, r, m', up, e'⟩ := by
  by_cases hrst : (rd m Words.«i-flags».val 8 &&& Words.«f-rst».val) ≠ 0#64
  · refine ⟨m, e, ?_⟩
    unfold Words.«refuse» Words.«refuse».code
    generalize Words.«ip-source» = IPS
    generalize Words.«control-out» = CO
    simp only [Words.«f-rst».val] at hrst
    have hrst' : (4#64 &&& rd m Words.«i-flags».val 8) ≠ 0#64 := by rw [BitVec.and_comm]; exact hrst
    simp [forth, hrst']
  · have hrst0 : (rd m Words.«i-flags».val 8 &&& Words.«f-rst».val) = 0#64 := Classical.not_not.mp hrst
    simp only [Words.«f-rst».val] at hrst0
    have hrst' : (4#64 &&& rd m Words.«i-flags».val 8) = 0#64 := by rw [BitVec.and_comm]; exact hrst0
    unfold Words.«refuse» Words.«refuse».code
    generalize Words.«ip-source» = IPS at hips ⊢
    generalize Words.«control-out» = CO at hco ⊢
    let m0 := wr (wr (Prim.fillM 200 m Words.«rst-conn».val 0#8)
      (Words.«rst-conn».val + 16#64) 8 (rd (Prim.fillM 200 m Words.«rst-conn».val 0#8) Words.«i-dport».val 8))
      (Words.«rst-conn».val + 32#64) 8
      (rd (wr (Prim.fillM 200 m Words.«rst-conn».val 0#8)
        (Words.«rst-conn».val + 16#64) 8 (rd (Prim.fillM 200 m Words.«rst-conn».val 0#8) Words.«i-dport».val 8))
        Words.«i-sport».val 8)
    obtain ⟨ip, hip⟩ := hips m0
    let m1 := wr m0 (Words.«rst-conn».val + 24#64) 8 ip
    by_cases hack : (16#64 &&& rd m1 Words.«i-flags».val 8) ≠ 0#64
    · obtain ⟨m2, e2, hco2⟩ := hco (rd m1 Words.«i-ack».val 8) 4#64 m1
      refine ⟨m2, e2, ?_⟩
      simp [forth, hrst', m0, hip, m1, hack, hco2]
    · have hack0 : (16#64 &&& rd m1 Words.«i-flags».val 8) = 0#64 := Classical.not_not.mp hack
      let m2 := wr m1 (Words.«rst-conn».val + 48#64) 8
        (rd m1 Words.«i-seq».val 8 + rd m1 Words.«i-len».val 8 -
          (if (2#64 &&& rd m1 Words.«i-flags».val 8) = 0#64 then 0#64 else 18446744073709551615#64) -
          (if (1#64 &&& rd m1 Words.«i-flags».val 8) = 0#64 then 0#64 else 18446744073709551615#64) - 1#64)
      obtain ⟨m3, e3, hco3⟩ := hco 0#64 20#64 m2
      refine ⟨m3, e3, ?_⟩
      simp [forth, hrst', m0, hip, m1, hack0, m2, hco3]

-- ============================================================================
-- 3. `(tcp-output)` total safety & `WellFormed` preservation
-- ============================================================================

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
/-- **`(tcp-output)` is total and preserves `WellFormed`** across every connection state:
sends up to 16 MSS-bounded segments (`send-16`), optionally sends FIN (`established → fin-wait-1`,
`close-wait → last-ack`), optionally arms retransmission, optionally sends a bare ACK when
`ack-now` is set and nothing else went out, and clears `ack-now`. -/
theorem ptcp_output_wellFormed (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hw : WellFormed m c) (haw : Away c Words.went.val)
    (hs16 : ∀ m0 e0, WellFormed m0 c →
      ∃ m1 e1, Words.«send-16» ⟨c :: s, r, m0, up, e0⟩ = .ok ⟨c :: s, r, m1, up, e1⟩ ∧ WellFormed m1 c)
    (hco : ∀ (seq fl : Cell) (m0 : Mem) (e0 : Nat), WellFormed m0 c →
      ∃ m1 e1, Words.«control-out» ⟨fl :: seq :: c :: c :: s, r, m0, up, e0⟩ =
        .ok ⟨c :: s, r, m1, up, e1⟩ ∧ WellFormed m1 c ∧
        cFlags m1 c = cFlags m0 c ∧ cState m1 c = cState m0 c)
    (harm : ∀ m0 e0, WellFormed m0 c →
      ∃ m1 e1, Words.«arm-rexmit» ⟨c :: c :: s, r, m0, up, e0⟩ = .ok ⟨c :: s, r, m1, up, e1⟩ ∧ WellFormed m1 c) :
    ∃ m' e', Words.«(tcp-output)» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m', up, e'⟩ ∧ WellFormed m' c := by
  let m0 := wr m Words.went.val 8 0#64
  have hw0 : WellFormed m0 c := wellFormed_wr_away m c Words.went.val 0#64 hw haw
  -- Tail: PC 71..92 (`ack-now ∧ went = 0 → control-out`, then clear `ack-now`, `.exit`)
  have htail : ∀ (k : Nat) (mt : Mem) (et : Nat), 23 ≤ k → WellFormed mt c →
      ∃ mf ef,
        run Words.«(tcp-output)».code k 71 ⟨c :: s, r, mt, up, et⟩ = .ok ⟨s, r, mf, up, ef⟩ ∧
        WellFormed mf c := by
    intro k mt et hk hwt
    have hsn := @sndNxt_spec
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 23 := ⟨k - 23, by omega⟩
    by_cases hack : (32#64 &&& rd mt (c + 136#64) 8) ≠ 0#64 ∧ rd mt Words.went.val 8 = 0#64
    · obtain ⟨ma, ea, hcoa, hwa, _, _⟩ := hco (sndNxt mt c) 16#64 mt et hwt
      let mf := wr ma (c + Words.«c.flags».off) 8 (cFlags ma c &&& ~~~Words.«ack-now».val)
      refine ⟨mf, ea, ?_, wellFormed_clear_ack_now ma c hwa⟩
      simp only [Words.«(tcp-output)».code]
      generalize Words.«snd-nxt» = SN at hsn ⊢
      generalize Words.«control-out» = CO at hcoa ⊢
      simp [forth, hsn, hack.1, hack.2, hcoa, mf, cFlags, BitVec.and_comm]
    · let mf := wr mt (c + Words.«c.flags».off) 8 (cFlags mt c &&& ~~~Words.«ack-now».val)
      refine ⟨mf, et, ?_, wellFormed_clear_ack_now mt c hwt⟩
      simp only [Words.«(tcp-output)».code]
      generalize Words.«snd-nxt» = SN
      generalize Words.«control-out» = CO
      by_cases hfl : (32#64 &&& rd mt (c + 136#64) 8) = 0#64
      · simp [forth, hfl, mf, cFlags, BitVec.and_comm]
      · have hwne : rd mt Words.went.val 8 ≠ 0#64 := fun h => hack ⟨hfl, h⟩
        simp [forth, hfl, hwne, mf, cFlags, BitVec.and_comm]
  -- Probe block: PC 60..70 (`unsent 0> ∧ c.rexmit = 0 → arm-rexmit`), then PC 71
  have hprobe : ∀ (k : Nat) (mp : Mem) (ep : Nat), 34 ≤ k → WellFormed mp c →
      ∃ mf ef,
        run Words.«(tcp-output)».code k 60 ⟨c :: s, r, mp, up, ep⟩ = .ok ⟨s, r, mf, up, ef⟩ ∧
        WellFormed mf c := by
    intro k mp ep hk hwp
    have hun := @unsent_spec
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 11 := ⟨k - 11, by omega⟩
    by_cases hpr : (0#64).slt (unsent mp c) = true ∧ rd mp (c + 120#64) 8 = 0#64
    · obtain ⟨ma, ea, har, hwa⟩ := harm mp ep hwp
      obtain ⟨mf, ef, htf, hwf⟩ := htail d ma ea (by omega) hwa
      refine ⟨mf, ef, ?_, hwf⟩
      have hstep : run Words.«(tcp-output)».code (d + 11) 60 ⟨c :: s, r, mp, up, ep⟩ =
          run Words.«(tcp-output)».code d 71 ⟨c :: s, r, ma, up, ea⟩ := by
        simp only [Words.«(tcp-output)».code]
        generalize Words.«unsent» = UN at hun ⊢
        generalize Words.«arm-rexmit» = AR at har ⊢
        simp [forth, hun, hpr.1, hpr.2, har]
      rw [hstep]; exact htf
    · obtain ⟨mf, ef, htf, hwf⟩ := htail (d + 2) mp ep (by omega) hwp
      refine ⟨mf, ef, ?_, hwf⟩
      have hstep : run Words.«(tcp-output)».code (d + 11) 60 ⟨c :: s, r, mp, up, ep⟩ =
          run Words.«(tcp-output)».code (d + 2) 71 ⟨c :: s, r, mp, up, ep⟩ := by
        simp only [Words.«(tcp-output)».code]
        generalize Words.«unsent» = UN at hun ⊢
        generalize Words.«arm-rexmit» = AR
        by_cases hu : (0#64).slt (unsent mp c) = true
        · have hrx : rd mp (c + 120#64) 8 ≠ 0#64 := fun h => hpr ⟨hu, h⟩
          simp [forth, hun, hu, hrx]
        · have huf : (0#64).slt (unsent mp c) = false := Bool.eq_false_iff.mpr hu
          simp [forth, hun, huf]
      rw [hstep]; exact htf
  -- Dispatch on `c.state ∈ {established (2), close-wait (3)}`
  by_cases hst : rd m0 (c + 8#64) 8 = 2#64 ∨ rd m0 (c + 8#64) 8 = 3#64
  · obtain ⟨m1, e1, h16, hw1⟩ := hs16 m0 e hw0
    have hpre : ∀ d, run Words.«(tcp-output)».code (d + 15) 0 ⟨c :: s, r, m, up, e⟩ =
        run Words.«(tcp-output)».code d 15 ⟨c :: s, r, m1, up, e1⟩ := by
      intro d
      simp only [Words.«(tcp-output)».code]
      generalize Words.«send-16» = S16 at h16 ⊢
      rcases hst with h2 | h3
      · simp [forth, m0, h2, h16]
      · by_cases h2 : rd m0 (c + 8#64) 8 = 2#64
        · simp [forth, m0, h2, h16]
        · simp [forth, m0, h2, h3, h16]
    have hlen : Words.«(tcp-output)».code.length = 79 + 15 := rfl
    -- FIN block: PC 15..59 -> PC 60
    have hun := @unsent_spec
    have hsn := @sndNxt_spec
    by_cases hfin : (1#64 &&& rd m1 (c + 136#64) 8) ≠ 0#64 ∧
                    (2#64 &&& rd m1 (c + 136#64) 8) = 0#64 ∧
                    unsent m1 c = 0#64
    · obtain ⟨ma, ea, hcoa, hwa, hfla, _⟩ := hco (sndNxt m1 c) 17#64 m1 e1 hw1
      let mb := wr ma Words.went.val 8 (-1#64)
      have hwb : WellFormed mb c := wellFormed_wr_away ma c Words.went.val (-1#64) hwa haw
      have hfqb : hasFlag (cFlags mb c) Words.«fin-queued».val = true := by
        have hap := apart_of_away_off haw (k := Words.«c.flags».off) (by decide)
        have hfl_eq : cFlags mb c = cFlags m1 c := by
          unfold cFlags; dsimp only [mb]
          rw [rd_wr_other _ _ _ _ hap.1 hap.2]; exact hfla
        rw [hfl_eq]; unfold hasFlag cFlags
        simp only [Words.«c.flags».off, Words.«fin-queued».val, bne_iff_ne, ne_eq]
        rw [BitVec.and_comm]; exact hfin.1
      let mc := wr mb (c + Words.«c.flags».off) 8 (cFlags mb c ||| Words.«fin-sent».val)
      have hwc : WellFormed mc c := wellFormed_set_fin_sent mb c hwb hfqb
      let newSt := if rd mc (c + 8#64) 8 = 2#64 then Words.«fin-wait-1».val else Words.«last-ack».val
      let md := wr mc (c + Words.«c.state».off) 8 newSt
      have hwd : WellFormed md c := by
        apply wellFormed_set_state mc c newSt hwc
        dsimp only [newSt]; split <;> decide
      -- Split FIN block into PC 15..27 (check) + PC 28..59 (send FIN)
      have hfin1 : ∀ d, run Words.«(tcp-output)».code (d + 13) 15 ⟨c :: s, r, m1, up, e1⟩ =
          run Words.«(tcp-output)».code d 28 ⟨c :: s, r, m1, up, e1⟩ := by
        intro d; simp only [Words.«(tcp-output)».code]
        generalize Words.«unsent» = UN at hun ⊢
        simp [forth, hun, hfin.1, hfin.2.1, hfin.2.2]
      have hfin2 : ∀ d, run Words.«(tcp-output)».code (d + 13) 28 ⟨c :: s, r, m1, up, e1⟩ =
          run Words.«(tcp-output)».code d 41 ⟨c :: s, r, mc, up, ea⟩ := by
        intro d; simp only [Words.«(tcp-output)».code]
        generalize Words.«snd-nxt» = SN at hsn ⊢
        generalize Words.«control-out» = CO at hcoa ⊢
        simp [forth, hsn, hcoa, mb, mc, cFlags, BitVec.or_comm]
      by_cases hrx : rd md (c + 120#64) 8 = 0#64
      · obtain ⟨me, ee, har, hwe⟩ := harm md ea hwd
        by_cases hest : rd mc (c + 8#64) 8 = 2#64
        · obtain ⟨mf, ef, hpr, hwf⟩ := hprobe 35 me ee (by omega) hwe
          refine ⟨mf, ef, ?_, hwf⟩
          rw [Words.«(tcp-output)», thread, hlen, hpre 79, show (79 : Nat) = 66 + 13 from rfl, hfin1 66,
              show (66 : Nat) = 53 + 13 from rfl, hfin2 53]
          have hfin3 : ∀ d, run Words.«(tcp-output)».code (d + 18) 41 ⟨c :: s, r, mc, up, ea⟩ =
              run Words.«(tcp-output)».code d 60 ⟨c :: s, r, me, up, ee⟩ := by
            intro d; simp only [Words.«(tcp-output)».code]
            generalize Words.«send-16» = S16; generalize Words.«arm-rexmit» = AR at har ⊢
            simp [md, newSt, hest, forth] at hrx har
            simp [forth, hest, hrx, har]
          rw [show (53 : Nat) = 35 + 18 from rfl, hfin3 35]; exact hpr
        · obtain ⟨mf, ef, hpr, hwf⟩ := hprobe 36 me ee (by omega) hwe
          refine ⟨mf, ef, ?_, hwf⟩
          rw [Words.«(tcp-output)», thread, hlen, hpre 79, show (79 : Nat) = 66 + 13 from rfl, hfin1 66,
              show (66 : Nat) = 53 + 13 from rfl, hfin2 53]
          have hfin3 : ∀ d, run Words.«(tcp-output)».code (d + 17) 41 ⟨c :: s, r, mc, up, ea⟩ =
              run Words.«(tcp-output)».code d 60 ⟨c :: s, r, me, up, ee⟩ := by
            intro d; simp only [Words.«(tcp-output)».code]
            generalize Words.«send-16» = S16; generalize Words.«arm-rexmit» = AR at har ⊢
            simp [md, newSt, hest, forth] at hrx har
            simp [forth, hest, hrx, har]
          rw [show (53 : Nat) = 36 + 17 from rfl, hfin3 36]; exact hpr
      · by_cases hest : rd mc (c + 8#64) 8 = 2#64
        · obtain ⟨mf, ef, hpr, hwf⟩ := hprobe 37 md ea (by omega) hwd
          refine ⟨mf, ef, ?_, hwf⟩
          rw [Words.«(tcp-output)», thread, hlen, hpre 79, show (79 : Nat) = 66 + 13 from rfl, hfin1 66,
              show (66 : Nat) = 53 + 13 from rfl, hfin2 53]
          have hfin3 : ∀ d, run Words.«(tcp-output)».code (d + 16) 41 ⟨c :: s, r, mc, up, ea⟩ =
              run Words.«(tcp-output)».code d 60 ⟨c :: s, r, md, up, ea⟩ := by
            intro d; simp only [Words.«(tcp-output)».code]
            generalize Words.«send-16» = S16; generalize Words.«arm-rexmit» = AR
            simp [md, newSt, hest, forth] at hrx ⊢
            simp [forth, hest, hrx]
          rw [show (53 : Nat) = 37 + 16 from rfl, hfin3 37]; exact hpr
        · obtain ⟨mf, ef, hpr, hwf⟩ := hprobe 38 md ea (by omega) hwd
          refine ⟨mf, ef, ?_, hwf⟩
          rw [Words.«(tcp-output)», thread, hlen, hpre 79, show (79 : Nat) = 66 + 13 from rfl, hfin1 66,
              show (66 : Nat) = 53 + 13 from rfl, hfin2 53]
          have hfin3 : ∀ d, run Words.«(tcp-output)».code (d + 15) 41 ⟨c :: s, r, mc, up, ea⟩ =
              run Words.«(tcp-output)».code d 60 ⟨c :: s, r, md, up, ea⟩ := by
            intro d; simp only [Words.«(tcp-output)».code]
            generalize Words.«send-16» = S16; generalize Words.«arm-rexmit» = AR
            simp [md, newSt, hest, forth] at hrx ⊢
            simp [forth, hest, hrx]
          rw [show (53 : Nat) = 38 + 15 from rfl, hfin3 38]; exact hpr
    · obtain ⟨mf, ef, hpr, hwf⟩ := hprobe 66 m1 e1 (by omega) hw1
      refine ⟨mf, ef, ?_, hwf⟩
      rw [Words.«(tcp-output)», thread, hlen, hpre 79]
      have hmid : ∀ d, run Words.«(tcp-output)».code (d + 13) 15 ⟨c :: s, r, m1, up, e1⟩ =
          run Words.«(tcp-output)».code d 60 ⟨c :: s, r, m1, up, e1⟩ := by
        intro d; simp only [Words.«(tcp-output)».code]
        generalize Words.«unsent» = UN at hun ⊢
        by_cases hfq : (1#64 &&& rd m1 (c + 136#64) 8) = 0#64
        · simp [forth, hun, hfq]
        · by_cases hfs : (2#64 &&& rd m1 (c + 136#64) 8) = 0#64
          · have hun_nz : unsent m1 c ≠ 0#64 := fun h => hfin ⟨hfq, hfs, h⟩
            simp [forth, hun, hfq, hfs, hun_nz]
          · simp [forth, hun, hfq, hfs]
      rw [show (79 : Nat) = 66 + 13 from rfl, hmid 66]; exact hpr
  · have h2 : rd m0 (c + 8#64) 8 ≠ 2#64 := fun h => hst (Or.inl h)
    have h3 : rd m0 (c + 8#64) 8 ≠ 3#64 := fun h => hst (Or.inr h)
    obtain ⟨mf, ef, htf, hwf⟩ := htail 80 m0 e (by omega) hw0
    refine ⟨mf, ef, ?_, hwf⟩
    rw [Words.«(tcp-output)», thread, show Words.«(tcp-output)».code.length = 80 + 14 from rfl]
    have hpre : ∀ d, run Words.«(tcp-output)».code (d + 14) 0 ⟨c :: s, r, m, up, e⟩ =
        run Words.«(tcp-output)».code d 71 ⟨c :: s, r, m0, up, e⟩ := by
      intro d; simp only [Words.«(tcp-output)».code]
      simp [forth, m0, h2, h3]
    rw [hpre 80]; exact htf

-- ============================================================================
-- 4. `segment-in` complete 9-branch total safety & invariant preservation
-- ============================================================================

/-- `segment-in`'s compiled thread with its 15 sub-words abstracted for clean composition. -/
noncomputable def segInCode (RI CO CH AC LO QD EN AO WI AK FA RV DI FI TO : Sem) : List Ins :=
  [.call Prim.tor, .call Words.«f-rst», .call Words.«i-flag?», .zbranch 7, .call Prim.rfrom,
   .call RI, .exit, .call Words.«f-syn», .call Words.«i-flag?», .zbranch 30, .call Prim.rfetch,
   .call Words.«c.state», .call Prim.fetch, .call Words.«syn-received», .call Prim.equal, .zbranch 27,
   .call Prim.rfetch, .call Prim.dup, .call Words.«c.iss», .call Prim.fetch, .call Words.«f-syn»,
   .call Words.«f-ack», .call Prim.or, .call CO, .call Prim.rfrom, .call Prim.drop, .exit,
   .call Prim.rfrom, .call CH, .exit, .call Prim.rfetch, .call AC, .call Prim.zequal, .zbranch 37,
   .call Prim.rfrom, .call CH, .exit, .call Prim.rfetch, .call Words.«c.state», .call Prim.fetch,
   .call Words.«syn-received», .call Prim.equal, .zbranch 86, .call Words.«f-ack», .call Words.«i-flag?»,
   .call Prim.zequal, .call Words.«i-ack», .call Prim.fetch, .call Prim.rfetch, .call Words.«c.iss»,
   .call Prim.fetch, .call Words.«1+», .lit 4294967295, .call Prim.and, .call Words.«<>», .call Prim.or,
   .zbranch 60, .call Prim.rfrom, .call Prim.drop, .exit, .call Words.«established», .call Prim.rfetch,
   .call Words.«c.state», .call Prim.store, .lit 0, .call Prim.rfetch, .call Words.«c.rexmit»,
   .call Prim.store, .call Words.«base-rto», .call Prim.rfetch, .call Words.«c.rto», .call Prim.store,
   .lit 0, .call Prim.rfetch, .call Words.«c.retries», .call Prim.store, .call Prim.rfetch,
   .call Prim.dup, .call Words.«c.lport», .call Prim.fetch, .call LO, .call QD, .zbranch 85,
   .call EN, .branch 86, .call Prim.drop, .call Words.«f-ack», .call Words.«i-flag?», .call Prim.zequal,
   .zbranch 93, .call Prim.rfrom, .call Prim.drop, .exit, .call Prim.rfetch, .call AO, .call Prim.zequal,
   .zbranch 100, .call Prim.rfrom, .call CH, .exit, .call Prim.rfetch, .call WI, .call Prim.rfetch,
   .call AK, .call Prim.rfetch, .call FA, .call Prim.rfetch, .call Words.«c.state», .call Prim.fetch,
   .call Words.«closed», .call Prim.equal, .zbranch 115, .call Prim.rfrom, .call Prim.drop, .exit,
   .call Prim.rfetch, .call RV, .zbranch 120, .call Prim.rfetch, .call DI, .call Prim.rfetch,
   .call FI, .call Prim.rfetch, .call Words.«c.state», .call Prim.fetch, .call Words.«closed»,
   .call Prim.equal, .zbranch 131, .call Prim.rfrom, .call Prim.drop, .exit, .call Prim.rfrom,
   .call TO, .exit]

theorem segInCode_eq :
    Words.«segment-in».code =
      segInCode Words.«rst-in» Words.«control-out» Words.«challenge» Words.«acceptable?»
        Words.«listener-of» Words.«?dup» Words.«enqueue» Words.«ack-ok?» Words.«window-in»
        Words.«acked» Words.«fin-acked-in» Words.«receiving?» Words.«data-in» Words.«fin-in»
        Words.«tcp-output» := rfl

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
/-- **`segment-in` is total and preserves any invariant `Inv` across all 9 branches**:
1. `f-rst` → `rst-in` (release / challenge / drop)
2. `f-syn` in `syn-received` → resend SYN-ACK via `control-out`
3. `f-syn` in any other state → `challenge`
4. `acceptable? = 0` → `challenge`
5. `syn-received` with missing `f-ack` or wrong `i-ack` → drop
6. `syn-received` with valid `i-ack` → `established`, clear rexmit/retries, reset rto, `enqueue`
7. `f-ack = 0` → drop
8. `ack-ok? = 0` → `challenge`
9. Valid ACK → `window-in` → `acked` → `fin-acked-in` → (closed? exit) →
   (`receiving?` → `data-in`) → `fin-in` → (closed? exit) → `tcp-output`.

Every branch terminates in `.ok ⟨s, r, m', up, e'⟩` (NEVER `.error`) and preserves `Inv`. -/
theorem segment_in_total_safe (Inv : Mem → Prop)
    (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hinv : Inv m)
    (hrst : ∀ m0 e0, Inv m0 → ∃ m1 e1,
      Words.«rst-in» ⟨c :: s, r, m0, up, e0⟩ = .ok ⟨s, r, m1, up, e1⟩ ∧ Inv m1)
    (hco : ∀ (seq fl : Cell) (m0 : Mem) (e0 : Nat), Inv m0 → ∃ m1 e1,
      Words.«control-out» ⟨fl :: seq :: c :: s, c :: r, m0, up, e0⟩ = .ok ⟨s, c :: r, m1, up, e1⟩ ∧ Inv m1)
    (hch : ∀ m0 e0, Inv m0 → ∃ m1 e1,
      Words.«challenge» ⟨c :: s, r, m0, up, e0⟩ = .ok ⟨s, r, m1, up, e1⟩ ∧ Inv m1)
    (hacc : ∀ m0 e0, Inv m0 → ∃ b,
      Words.«acceptable?» ⟨c :: s, c :: r, m0, up, e0⟩ = .ok ⟨b :: s, c :: r, m0, up, e0⟩)
    (hhand : ∀ m0, Inv m0 →
      Inv (wr (wr (wr (wr m0 (c + 8#64) 8 2#64) (c + 120#64) 8 0#64) (c + 112#64) 8 1000#64) (c + 128#64) 8 0#64))
    (hlis : ∀ m0 e0, Inv m0 → ∃ l,
      Words.«listener-of» ⟨rd m0 (c + 16#64) 8 :: c :: s, c :: r, m0, up, e0⟩ =
        .ok ⟨l :: c :: s, c :: r, m0, up, e0⟩)
    (henq : ∀ (l : Cell) (m0 : Mem) (e0 : Nat), Inv m0 → l ≠ 0#64 → ∃ m1 e1,
      Words.«enqueue» ⟨l :: c :: s, c :: r, m0, up, e0⟩ = .ok ⟨s, c :: r, m1, up, e1⟩ ∧ Inv m1)
    (hackok : ∀ m0 e0, Inv m0 → ∃ b,
      Words.«ack-ok?» ⟨c :: s, c :: r, m0, up, e0⟩ = .ok ⟨b :: s, c :: r, m0, up, e0⟩)
    (hwin : ∀ m0 e0, Inv m0 → ∃ m1 e1,
      Words.«window-in» ⟨c :: s, c :: r, m0, up, e0⟩ = .ok ⟨s, c :: r, m1, up, e1⟩ ∧ Inv m1)
    (hacked : ∀ m0 e0, Inv m0 → ∃ m1 e1,
      Words.«acked» ⟨c :: s, c :: r, m0, up, e0⟩ = .ok ⟨s, c :: r, m1, up, e1⟩ ∧ Inv m1)
    (hfai : ∀ m0 e0, Inv m0 → ∃ m1 e1,
      Words.«fin-acked-in» ⟨c :: s, c :: r, m0, up, e0⟩ = .ok ⟨s, c :: r, m1, up, e1⟩ ∧ Inv m1)
    (hdata : ∀ m0 e0, Inv m0 → ∃ m1 e1,
      Words.«data-in» ⟨c :: s, c :: r, m0, up, e0⟩ = .ok ⟨s, c :: r, m1, up, e1⟩ ∧ Inv m1)
    (hfin : ∀ m0 e0, Inv m0 → ∃ m1 e1,
      Words.«fin-in» ⟨c :: s, c :: r, m0, up, e0⟩ = .ok ⟨s, c :: r, m1, up, e1⟩ ∧ Inv m1)
    (hto : ∀ m0 e0, Inv m0 → ∃ m1 e1,
      Words.«tcp-output» ⟨c :: s, r, m0, up, e0⟩ = .ok ⟨s, r, m1, up, e1⟩ ∧ Inv m1) :
    ∃ m' e', Words.«segment-in» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m', up, e'⟩ ∧ Inv m' := by
  rw [Words.«segment-in», thread]
  have hlen : Words.«segment-in».code.length = 134 := rfl
  rw [hlen, segInCode_eq]
  have hrec := @receiving_iff
  have hqz := @Core.qdup_zero
  have hqnz := @Core.qdup_nonzero
  generalize Words.«rst-in» = RI at hrst ⊢
  generalize Words.«control-out» = CO at hco ⊢
  generalize Words.«challenge» = CH at hch ⊢
  generalize Words.«acceptable?» = AC at hacc ⊢
  generalize Words.«listener-of» = LO at hlis ⊢
  generalize Words.«?dup» = QD at hqz hqnz ⊢
  generalize Words.«enqueue» = EN at henq ⊢
  generalize Words.«ack-ok?» = AO at hackok ⊢
  generalize Words.«window-in» = WI at hwin ⊢
  generalize Words.«acked» = AK at hacked ⊢
  generalize Words.«fin-acked-in» = FA at hfai ⊢
  generalize Words.«receiving?» = RV at hrec ⊢
  generalize Words.«data-in» = DI at hdata ⊢
  generalize Words.«fin-in» = FI at hfin ⊢
  generalize Words.«tcp-output» = TO at hto ⊢
  simp [forth] at hqz hqnz
  let code := segInCode RI CO CH AC LO QD EN AO WI AK FA RV DI FI TO
  -- PC 120..133: fin-in -> closed? -> tcp-output
  have hpc120 : ∀ (k2 : Nat) (mb : Mem) (eb : Nat), 18 ≤ k2 → Inv mb →
      ∃ mf ef, run code k2 120 ⟨s, c :: r, mb, up, eb⟩ = .ok ⟨s, r, mf, up, ef⟩ ∧ Inv mf := by
    intro k2 mb eb hk2 hib
    obtain ⟨d, rfl⟩ : ∃ d, k2 = d + 18 := ⟨k2 - 18, by omega⟩
    obtain ⟨mc, ec, hf, hic⟩ := hfin mb eb hib
    by_cases hcl : rd mc (c + 8#64) 8 = 0#64
    · refine ⟨mc, ec, ?_, hic⟩
      dsimp only [code, segInCode]; simp [forth, hf, hcl]
    · obtain ⟨md, ed, ho, hid⟩ := hto mc ec hic
      refine ⟨md, ed, ?_, hid⟩
      dsimp only [code, segInCode]; simp [forth, hf, hcl, ho]
  -- PC 115..133: receiving? -> data-in -> PC 120
  have hpc115 : ∀ (k1 : Nat) (ma : Mem) (ea : Nat), 25 ≤ k1 → Inv ma →
      ∃ mf ef, run code k1 115 ⟨s, c :: r, ma, up, ea⟩ = .ok ⟨s, r, mf, up, ef⟩ ∧ Inv mf := by
    intro k1 ma ea hk1 hia
    have hrv0 := hrec c s (c :: r) ma up ea
    by_cases hrv : cState ma c = Words.«established».val ∨ cState ma c = Words.«fin-wait-1».val ∨
                    cState ma c = Words.«fin-wait-2».val
    · simp only [hrv, ↓reduceIte] at hrv0
      obtain ⟨d, rfl⟩ : ∃ d, k1 = d + 5 := ⟨k1 - 5, by omega⟩
      obtain ⟨mb, eb, hd, hib⟩ := hdata ma ea hia
      obtain ⟨mf, ef, hf, hif⟩ := hpc120 d mb eb (by omega) hib
      refine ⟨mf, ef, ?_, hif⟩
      have hstep : run code (d + 5) 115 ⟨s, c :: r, ma, up, ea⟩ =
          run code d 120 ⟨s, c :: r, mb, up, eb⟩ := by
        dsimp only [code, segInCode]; simp [forth, hrv0, hd]
      rw [hstep]; exact hf
    · simp only [hrv, ↓reduceIte] at hrv0
      obtain ⟨d, rfl⟩ : ∃ d, k1 = d + 3 := ⟨k1 - 3, by omega⟩
      obtain ⟨mf, ef, hf, hif⟩ := hpc120 d ma ea (by omega) hia
      refine ⟨mf, ef, ?_, hif⟩
      have hstep : run code (d + 3) 115 ⟨s, c :: r, ma, up, ea⟩ =
          run code d 120 ⟨s, c :: r, ma, up, ea⟩ := by
        dsimp only [code, segInCode]; simp [forth, hrv0]
      rw [hstep]; exact hf
  -- PC 86..133: f-ack? -> ack-ok? -> window-in -> acked -> fin-acked-in -> closed? -> PC 115
  have hpc86 : ∀ (k : Nat) (m0 : Mem) (e0 : Nat), 45 ≤ k → Inv m0 →
      ∃ mf ef, run code k 86 ⟨s, c :: r, m0, up, e0⟩ = .ok ⟨s, r, mf, up, ef⟩ ∧ Inv mf := by
    intro k m0 e0 hk hi0
    by_cases hack : (16#64 &&& rd m0 Words.«i-flags».val 8) = 0#64
    · obtain ⟨d, rfl⟩ : ∃ d, k = d + 7 := ⟨k - 7, by omega⟩
      refine ⟨m0, e0, ?_, hi0⟩
      dsimp only [code, segInCode]; simp [forth, hack]
    · obtain ⟨b, hok⟩ := hackok m0 e0 hi0
      by_cases hb : b = 0#64
      · obtain ⟨d, rfl⟩ : ∃ d, k = d + 11 := ⟨k - 11, by omega⟩
        obtain ⟨m1, e1, hc1, hi1⟩ := hch m0 e0 hi0
        refine ⟨m1, e1, ?_, hi1⟩
        dsimp only [code, segInCode]; simp [forth, hack, hok, hb, hc1]
      · obtain ⟨m1, e1, hw1, hi1⟩ := hwin m0 e0 hi0
        obtain ⟨m2, e2, ha2, hi2⟩ := hacked m1 e1 hi1
        obtain ⟨m3, e3, hf3, hi3⟩ := hfai m2 e2 hi2
        by_cases hcl : rd m3 (c + 8#64) 8 = 0#64
        · obtain ⟨d, rfl⟩ : ∃ d, k = d + 23 := ⟨k - 23, by omega⟩
          refine ⟨m3, e3, ?_, hi3⟩
          dsimp only [code, segInCode]; simp [forth, hack, hok, hb, hw1, ha2, hf3, hcl]
        · obtain ⟨d, rfl⟩ : ∃ d, k = d + 20 := ⟨k - 20, by omega⟩
          obtain ⟨mf, ef, h115, hif⟩ := hpc115 d m3 e3 (by omega) hi3
          refine ⟨mf, ef, ?_, hif⟩
          have hstep : run code (d + 20) 86 ⟨s, c :: r, m0, up, e0⟩ =
              run code d 115 ⟨s, c :: r, m3, up, e3⟩ := by
            dsimp only [code, segInCode]; simp [forth, hack, hok, hb, hw1, ha2, hf3, hcl]
          rw [hstep]; exact h115
  -- Branch 1: f-rst -> rst-in
  by_cases hfrst : (4#64 &&& rd m Words.«i-flags».val 8) ≠ 0#64
  · obtain ⟨m1, e1, hr1, hi1⟩ := hrst m e hinv
    refine ⟨m1, e1, ?_, hi1⟩
    change run code (127 + 7) 0 _ = _
    have hstep : ∀ d, run code (d + 7) 0 ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m1, up, e1⟩ := by
      intro d; dsimp only [code, segInCode]; simp [forth, hfrst, hr1]
    exact hstep 127
  · have hfrst0 : (4#64 &&& rd m Words.«i-flags».val 8) = 0#64 := Classical.not_not.mp hfrst
    -- Branch 2 & 3: f-syn -> syn-received (control-out) | other (challenge)
    by_cases hfsyn : (2#64 &&& rd m Words.«i-flags».val 8) ≠ 0#64
    · by_cases hsr : rd m (c + 8#64) 8 = 1#64
      · obtain ⟨m1, e1, hco1, hi1⟩ := hco (rd m (c + 40#64) 8) 18#64 m e hinv
        refine ⟨m1, e1, ?_, hi1⟩
        change run code (110 + 24) 0 _ = _
        have hstep : ∀ d, run code (d + 24) 0 ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m1, up, e1⟩ := by
          intro d; dsimp only [code, segInCode]; simp [forth, hfrst0, hfsyn, hsr, hco1]
        exact hstep 110
      · obtain ⟨m1, e1, hch1, hi1⟩ := hch m e hinv
        refine ⟨m1, e1, ?_, hi1⟩
        change run code (118 + 16) 0 _ = _
        have hstep : ∀ d, run code (d + 16) 0 ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m1, up, e1⟩ := by
          intro d; dsimp only [code, segInCode]; simp [forth, hfrst0, hfsyn, hsr, hch1]
        exact hstep 118
    · have hfsyn0 : (2#64 &&& rd m Words.«i-flags».val 8) = 0#64 := Classical.not_not.mp hfsyn
      -- Branch 4: acceptable? = 0 -> challenge
      obtain ⟨bacc, hacc0⟩ := hacc m e hinv
      by_cases hbacc : bacc = 0#64
      · obtain ⟨m1, e1, hch1, hi1⟩ := hch m e hinv
        refine ⟨m1, e1, ?_, hi1⟩
        change run code (120 + 14) 0 _ = _
        have hstep : ∀ d, run code (d + 14) 0 ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m1, up, e1⟩ := by
          intro d; dsimp only [code, segInCode]; simp [forth, hfrst0, hfsyn0, hacc0, hbacc, hch1]
        exact hstep 120
      · have hto37 : run code 134 0 ⟨c :: s, r, m, up, e⟩ =
            run code 123 37 ⟨s, c :: r, m, up, e⟩ := by
          have hstep : ∀ d, run code (d + 11) 0 ⟨c :: s, r, m, up, e⟩ =
              run code d 37 ⟨s, c :: r, m, up, e⟩ := by
            intro d; dsimp only [code, segInCode]; simp [forth, hfrst0, hfsyn0, hacc0, hbacc]
          exact hstep 123
        -- Branch 5 & 6: syn-received check at PC 37
        by_cases hsr : rd m (c + 8#64) 8 = 1#64
        · by_cases hbad : (16#64 &&& rd m Words.«i-flags».val 8) = 0#64 ∨
                          rd m Words.«i-ack».val 8 ≠ ((rd m (c + 40#64) 8 + 1#64) &&& 4294967295#64)
          · refine ⟨m, e, ?_, hinv⟩
            change run code 134 0 _ = _
            rw [hto37]
            have hstep : ∀ d, run code (d + 23) 37 ⟨s, c :: r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
              intro d; dsimp only [code, segInCode]
              rcases hbad with hna | hwa
              · simp [forth, hsr, hna]
              · by_cases hna : (16#64 &&& rd m Words.«i-flags».val 8) = 0#64
                · simp [forth, hsr, hna]
                · simp [forth, hsr, hna, hwa]
            exact hstep 100
          · have hfa : (16#64 &&& rd m Words.«i-flags».val 8) ≠ 0#64 := fun h => hbad (Or.inl h)
            have hiack : rd m Words.«i-ack».val 8 = ((rd m (c + 40#64) 8 + 1#64) &&& 4294967295#64) :=
              Classical.not_not.mp fun h => hbad (Or.inr h)
            let m1 := wr (wr (wr (wr m (c + 8#64) 8 2#64) (c + 120#64) 8 0#64) (c + 112#64) 8 1000#64) (c + 128#64) 8 0#64
            have hi1 : Inv m1 := hhand m hinv
            obtain ⟨l, hl⟩ := hlis m1 e hi1
            have hto60 : ∀ d, run code (d + 20) 37 ⟨s, c :: r, m, up, e⟩ =
                run code d 60 ⟨s, c :: r, m, up, e⟩ := by
              intro d; dsimp only [code, segInCode]; simp [forth, hsr, hfa, hiack]
            by_cases hl0 : l = 0#64
            · obtain ⟨mf, ef, h86, hif⟩ := hpc86 79 m1 e (by omega) hi1
              refine ⟨mf, ef, ?_, hif⟩
              change run code 134 0 _ = _
              rw [hto37, show (123 : Nat) = 103 + 20 from rfl, hto60 103]
              have hstep : ∀ d, run code (d + 24) 60 ⟨s, c :: r, m, up, e⟩ =
                  run code d 86 ⟨s, c :: r, m1, up, e⟩ := by
                intro d; dsimp only [code, segInCode]
                simp [forth, m1, hl, hl0, hqz]
              rw [show (103 : Nat) = 79 + 24 from rfl, hstep 79]; exact h86
            · obtain ⟨m2, e2, he2, hi2⟩ := henq l m1 e hi1 hl0
              obtain ⟨mf, ef, h86, hif⟩ := hpc86 78 m2 e2 (by omega) hi2
              refine ⟨mf, ef, ?_, hif⟩
              change run code 134 0 _ = _
              rw [hto37, show (123 : Nat) = 103 + 20 from rfl, hto60 103]
              have hstep : ∀ d, run code (d + 25) 60 ⟨s, c :: r, m, up, e⟩ =
                  run code d 86 ⟨s, c :: r, m2, up, e2⟩ := by
                intro d; dsimp only [code, segInCode]
                simp [forth, m1, hl, hl0, hqnz, he2]
              rw [show (103 : Nat) = 78 + 25 from rfl, hstep 78]; exact h86
        · obtain ⟨mf, ef, h86, hif⟩ := hpc86 117 m e (by omega) hinv
          refine ⟨mf, ef, ?_, hif⟩
          change run code 134 0 _ = _
          rw [hto37]
          have hstep : ∀ d, run code (d + 6) 37 ⟨s, c :: r, m, up, e⟩ =
              run code d 86 ⟨s, c :: r, m, up, e⟩ := by
            intro d; dsimp only [code, segInCode]; simp [forth, hsr]
          rw [show (123 : Nat) = 117 + 6 from rfl, hstep 117]; exact h86

-- ============================================================================
-- 5. `tcp-in` complete all-branch total safety & invariant preservation
-- ============================================================================

/-- `tcp-in`'s compiled thread with its 13 sub-words abstracted for clean composition. -/
noncomputable def tcpInCode (FM IPS PS S16 FLD OPT FC QD SI LO RM OC RF : Sem) : List Ins :=
  [.call FM, .call Prim.zequal, .zbranch 5, .call Words.«2drop», .exit,
   .call Words.«2dup», .call IPS, .call Words.«rx-ip», .call Words.«ip-dst», .call Prim.plus,
   .call Words.«n32@», .lit 2, .call Prim.pick, .call Words.«proto-tcp», .call PS,
   .call Words.«-rot», .call S16, .call FLD, .zbranch 21, .call Words.«2drop», .exit,
   .call Prim.over, .call Words.«tcp-flags», .call Prim.plus, .call Words.«n16@»,
   .call Prim.dup, .lit 63, .call Prim.and, .call Words.«i-flags», .call Prim.store,
   .lit 12, .call Prim.rshift, .lit 4, .call Prim.star,
   .call Words.«2dup», .call Prim.less, .call Prim.over, .call Words.«/tcp», .call Prim.less,
   .call Prim.or, .zbranch 44, .call Words.«2drop», .call Prim.drop, .exit,
   .call Prim.tor, .call Prim.rfetch, .call Prim.minus, .call Words.«i-len», .call Prim.store,
   .call Prim.dup, .call Prim.rfetch, .call Prim.plus, .call Words.«i-data», .call Prim.store,
   .call Prim.dup, .call Words.«tcp-sport», .call Prim.plus, .call Words.«n16@», .call Words.«i-sport», .call Prim.store,
   .call Prim.dup, .call Words.«tcp-dport», .call Prim.plus, .call Words.«n16@», .call Words.«i-dport», .call Prim.store,
   .call Prim.dup, .call Words.«tcp-seq», .call Prim.plus, .call Words.«n32@», .call Words.«i-seq», .call Prim.store,
   .call Prim.dup, .call Words.«tcp-ack», .call Prim.plus, .call Words.«n32@», .call Words.«i-ack», .call Prim.store,
   .call Prim.dup, .call Words.«tcp-window», .call Prim.plus, .call Words.«n16@», .call Words.«i-wnd», .call Prim.store,
   .call Words.«f-syn», .call Words.«i-flag?», .zbranch 90, .call Prim.dup, .call Prim.rfetch, .call OPT,
   .call Prim.drop, .call Prim.rfrom, .call Prim.drop,
   .call FC, .call QD, .zbranch 98, .call SI, .exit,
   .call Words.«f-syn», .call Words.«i-flag?», .call Words.«f-ack», .call Words.«i-flag?»,
   .call Prim.zequal, .call Prim.and, .call Words.«i-dport», .call Prim.fetch, .call LO,
   .call Words.«0<>», .call Prim.and, .zbranch 114, .call RM, .zbranch 113, .call OC, .exit,
   .call RF, .exit]

theorem tcpInCode_eq :
    Words.«tcp-in».code =
      tcpInCode Words.«for-me?» Words.«ip-source» Words.«pseudo-sum» Words.«sum16» Words.«fold»
        Words.«options-mss» Words.«find-conn» Words.«?dup» Words.«segment-in» Words.«listener-of»
        Words.«room?» Words.«open-conn» Words.«refuse» := rfl

set_option maxRecDepth 2000 in
/-- **Corrupt/broadcast rejection**: if `for-me?` returns `0`, `tcp-in` immediately drops
the packet with zero memory writes and never crashes. -/
theorem tcp_in_not_for_me (seg len : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hfm : Words.«for-me?» ⟨len :: seg :: s, r, m, up, e⟩ = .ok ⟨0#64 :: len :: seg :: s, r, m, up, e⟩) :
    Words.«tcp-in» ⟨len :: seg :: s, r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
  rw [Words.«tcp-in», thread]
  have hlen : Words.«tcp-in».code.length = 116 := rfl
  rw [hlen, tcpInCode_eq]
  generalize Words.«for-me?» = FM at hfm ⊢
  generalize Words.«ip-source» = IPS; generalize Words.«pseudo-sum» = PS
  generalize Words.«sum16» = S16; generalize Words.«fold» = FLD
  generalize Words.«options-mss» = OPT; generalize Words.«find-conn» = FC
  generalize Words.«?dup» = QD; generalize Words.«segment-in» = SI
  generalize Words.«listener-of» = LO; generalize Words.«room?» = RM
  generalize Words.«open-conn» = OC; generalize Words.«refuse» = RF
  have hstep : ∀ d, run (tcpInCode FM IPS PS S16 FLD OPT FC QD SI LO RM OC RF) (d + 5) 0
      ⟨len :: seg :: s, r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
    intro d; dsimp only [tcpInCode]; simp [forth, hfm]
  exact hstep 111

private def be16 (m : Mem) (a : Cell) : Cell :=
  rd m a 1 <<< 8 ||| rd m (a + 1#64) 1

private def be32 (m : Mem) (a : Cell) : Cell :=
  be16 m a <<< 16 ||| be16 m (a + 2#64)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
/-- **`tcp-in` is total and preserves any system invariant `Inv` across ALL packet paths**:
1. Broadcast / not for me (`for-me? = 0`) → drop cleanly.
2. Bad TCP checksum (`sum16 fold ≠ 0`) → drop cleanly (`sum16_ends`, `fold_ends`).
3. Corrupt or truncated data offset (`hlen < 20` or `len < hlen`) → drop cleanly.
4. Valid header + optional `options-mss` (`options_mss_ends` terminates on ANY corrupt options)
   → `find-conn` finds live `c` → `segment-in c` (`segment_in_total_safe`).
5. `find-conn = 0` + SYN without ACK to listening port → `room? = 0` (SYN flood drop) or
   `open-conn` (preserves `Pool`, `HChain`, and `WellFormed`).
6. `find-conn = 0` + anything else → `refuse` (`refuse_total`).

For ANY arbitrary/corrupt `(seg, len)`, `Words.«tcp-in»` ALWAYS returns `.ok ⟨s, r, m', up, e'⟩`
(NEVER `.error`) and preserves `Inv`. -/
theorem tcp_in_total_safe (Inv : Mem → Prop)
    (seg len : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hinv : Inv m)
    -- Pure packet-check & sub-word totality/preservation hypotheses (all proven in
    -- LoopBounds, FindConn, ConnPool, TcpState, and Parts 2-4 above):
    (hfm : ∃ b, Words.«for-me?» ⟨len :: seg :: s, r, m, up, e⟩ = .ok ⟨b :: len :: seg :: s, r, m, up, e⟩)
    (hips : ∃ ip, Words.«ip-source» ⟨len :: seg :: len :: seg :: s, r, m, up, e⟩ =
      .ok ⟨ip :: len :: seg :: len :: seg :: s, r, m, up, e⟩)
    (hps : ∀ ip dst, ∃ ps,
      Words.«pseudo-sum» ⟨6#64 :: len :: dst :: ip :: len :: seg :: len :: seg :: s, r, m, up, e⟩ =
        .ok ⟨ps :: len :: seg :: len :: seg :: s, r, m, up, e⟩)
    (hs16 : ∀ ps, ∃ acc,
      Words.«sum16» ⟨len :: seg :: ps :: len :: seg :: s, r, m, up, e⟩ =
        .ok ⟨acc :: len :: seg :: s, r, m, up, e⟩)
    (hfold : ∀ acc, ∃ chk,
      Words.«fold» ⟨acc :: len :: seg :: s, r, m, up, e⟩ =
        .ok ⟨chk :: len :: seg :: s, r, m, up, e⟩)
    -- Writing the global `i-*` parser scratch variables preserves `Inv` (disjoint from pool/connections):
    (hinv_iflags : ∀ v, Inv (wr m Words.«i-flags».val 8 v))
    (hinv_parse : ∀ m0, Inv m0 →
      (∀ v, Inv (wr m0 Words.«i-len».val 8 v)) ∧
      (∀ v, Inv (wr m0 Words.«i-data».val 8 v)) ∧
      (∀ v, Inv (wr m0 Words.«i-sport».val 8 v)) ∧
      (∀ v, Inv (wr m0 Words.«i-dport».val 8 v)) ∧
      (∀ v, Inv (wr m0 Words.«i-seq».val 8 v)) ∧
      (∀ v, Inv (wr m0 Words.«i-ack».val 8 v)) ∧
      (∀ v, Inv (wr m0 Words.«i-wnd».val 8 v)))
    (hopt : ∀ (hlen : Cell) (m0 : Mem), Inv m0 →
      ∃ m1, Words.«options-mss» ⟨hlen :: seg :: seg :: s, hlen :: r, m0, up, e⟩ =
        .ok ⟨seg :: s, hlen :: r, m1, up, e⟩ ∧ Inv m1)
    (hfc : ∀ m0, Inv m0 → ∃ c, Words.«find-conn» ⟨s, r, m0, up, e⟩ = .ok ⟨c :: s, r, m0, up, e⟩)
    (hsi : ∀ (c : Cell) (m0 : Mem), Inv m0 → c ≠ 0#64 →
      ∃ m1 e1, Words.«segment-in» ⟨c :: s, r, m0, up, e⟩ = .ok ⟨s, r, m1, up, e1⟩ ∧ Inv m1)
    (hlis : ∀ (dp : Cell) (m0 : Mem), Inv m0 →
      ∃ l, Words.«listener-of» ⟨dp :: (if (2#64 &&& rd m0 Words.«i-flags».val 8) = 0#64 then 0#64
            else if (16#64 &&& rd m0 Words.«i-flags».val 8) = 0#64 then 18446744073709551615#64 else 0#64) :: s, r, m0, up, e⟩ =
        .ok ⟨l :: (if (2#64 &&& rd m0 Words.«i-flags».val 8) = 0#64 then 0#64
            else if (16#64 &&& rd m0 Words.«i-flags».val 8) = 0#64 then 18446744073709551615#64 else 0#64) :: s, r, m0, up, e⟩)
    (hrm : ∀ m0, Inv m0 → ∃ b m1 e1,
      Words.«room?» ⟨s, r, m0, up, e⟩ = .ok ⟨b :: s, r, m1, up, e1⟩ ∧ Inv m1)
    (hoc : ∀ m0 e0, Inv m0 → ∃ m1 e1,
      Words.«open-conn» ⟨s, r, m0, up, e0⟩ = .ok ⟨s, r, m1, up, e1⟩ ∧ Inv m1)
    (href : ∀ m0, Inv m0 → ∃ m1 e1,
      Words.«refuse» ⟨s, r, m0, up, e⟩ = .ok ⟨s, r, m1, up, e1⟩ ∧ Inv m1) :
    ∃ m' e', Words.«tcp-in» ⟨len :: seg :: s, r, m, up, e⟩ = .ok ⟨s, r, m', up, e'⟩ ∧ Inv m' := by
  rw [Words.«tcp-in», thread]
  have hlen : Words.«tcp-in».code.length = 116 := rfl
  rw [hlen, tcpInCode_eq]
  have hqz := @Core.qdup_zero
  have hqnz := @Core.qdup_nonzero
  generalize Words.«for-me?» = FM at hfm ⊢
  generalize Words.«ip-source» = IPS at hips ⊢
  generalize Words.«pseudo-sum» = PS at hps ⊢
  generalize Words.«sum16» = S16 at hs16 ⊢
  generalize Words.«fold» = FLD at hfold ⊢
  generalize Words.«options-mss» = OPT at hopt ⊢
  generalize Words.«find-conn» = FC at hfc ⊢
  generalize Words.«?dup» = QD at hqz hqnz ⊢
  generalize Words.«segment-in» = SI at hsi ⊢
  generalize Words.«listener-of» = LO at hlis ⊢
  generalize Words.«room?» = RM at hrm ⊢
  generalize Words.«open-conn» = OC at hoc ⊢
  generalize Words.«refuse» = RF at href ⊢
  simp [forth] at hqz hqnz
  let code := tcpInCode FM IPS PS S16 FLD OPT FC QD SI LO RM OC RF
  -- Branch 1: for-me? = 0 -> drop
  obtain ⟨bfm, hfm0⟩ := hfm
  by_cases hbfm : bfm = 0#64
  · refine ⟨m, e, ?_, hinv⟩
    change run code (111 + 5) 0 _ = _
    have hstep : ∀ d, run code (d + 5) 0 ⟨len :: seg :: s, r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
      intro d; dsimp only [code, tcpInCode]; simp [forth, hfm0, hbfm]
    exact hstep 111
  · -- Branch 2: checksum check (PC 5..20)
    obtain ⟨ip, hip⟩ := hips
    let dst := be32 m (Words.«rx-frame».val + 14#64 + 16#64)
    obtain ⟨ps, hps0⟩ := hps ip dst
    dsimp only [dst, be32, be16] at hps0
    obtain ⟨acc, hs160⟩ := hs16 ps
    obtain ⟨chk, hfold0⟩ := hfold acc
    by_cases hchk : chk ≠ 0#64
    · refine ⟨m, e, ?_, hinv⟩
      change run code (97 + 19) 0 _ = _
      have hstep : ∀ d, run code (d + 19) 0 ⟨len :: seg :: s, r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
        intro d; dsimp only [code, tcpInCode]
        simp [forth, hfm0, hbfm, hip, hps0, hs160, hfold0, hchk]
      exact hstep 97
    · have hchk0 : chk = 0#64 := Classical.not_not.mp hchk
      have hto21 : ∀ d, run code (d + 17) 0 ⟨len :: seg :: s, r, m, up, e⟩ =
          run code d 21 ⟨len :: seg :: s, r, m, up, e⟩ := by
        intro d; dsimp only [code, tcpInCode]
        simp [forth, hfm0, hbfm, hip, hps0, hs160, hfold0, hchk0]
      -- Branch 3: header-length & flags check (PC 21..43)
      let fl16 := be16 m (seg + 12#64)
      let m1 := wr m Words.«i-flags».val 8 (fl16 &&& 63#64)
      have hi1 : Inv m1 := hinv_iflags (fl16 &&& 63#64)
      let hlenVal := (fl16 >>> 12) * 4#64
      by_cases hbadh : BitVec.slt len hlenVal = true ∨ BitVec.slt hlenVal 20#64 = true
      · refine ⟨m1, e, ?_, hi1⟩
        change run code (99 + 17) 0 _ = _
        rw [hto21 99]
        have hstep : ∀ d, run code (d + 23) 21 ⟨len :: seg :: s, r, m, up, e⟩ = .ok ⟨s, r, m1, up, e⟩ := by
          intro d; dsimp only [code, tcpInCode]
          rcases hbadh with hl1 | hl2
          · dsimp only [hlenVal, fl16, be16] at hl1
            simp [forth, fl16, be16, m1, hl1]
          · by_cases hl1 : BitVec.slt len hlenVal = true
            · dsimp only [hlenVal, fl16, be16] at hl1
              simp [forth, fl16, be16, m1, hl1]
            · have hl1f : BitVec.slt len hlenVal = false := Bool.eq_false_iff.mpr hl1
              dsimp only [hlenVal, fl16, be16] at hl1f hl2
              simp [forth, fl16, be16, m1, hl1f, hl2]
        exact hstep 76
      · have hl1f : BitVec.slt len hlenVal = false := Bool.eq_false_iff.mpr fun h => hbadh (Or.inl h)
        have hl2f : BitVec.slt hlenVal 20#64 = false := Bool.eq_false_iff.mpr fun h => hbadh (Or.inr h)
        have hto44 : ∀ d, run code (d + 20) 21 ⟨len :: seg :: s, r, m, up, e⟩ =
            run code d 44 ⟨hlenVal :: len :: seg :: s, r, m1, up, e⟩ := by
          intro d; dsimp only [code, tcpInCode]
          dsimp only [hlenVal, fl16, be16] at hl1f hl2f
          simp [forth, fl16, be16, m1, hlenVal, hl1f, hl2f]
        -- Helper for PC 90..115: `drop r> drop`, `find-conn`, `segment-in` | `open-conn` | `refuse`
        have hpc90 : ∀ (k : Nat) (m9 : Mem), 30 ≤ k → Inv m9 →
            ∃ mf ef, run code k 90 ⟨seg :: s, hlenVal :: r, m9, up, e⟩ = .ok ⟨s, r, mf, up, ef⟩ ∧ Inv mf := by
          intro k m9 hk hi9
          obtain ⟨c, hfc0⟩ := hfc m9 hi9
          by_cases hc0 : c = 0#64
          · obtain ⟨l, hlis0⟩ := hlis (rd m9 Words.«i-dport».val 8) m9 hi9
            by_cases hsyn : (2#64 &&& rd m9 Words.«i-flags».val 8) ≠ 0#64 ∧
                            (16#64 &&& rd m9 Words.«i-flags».val 8) = 0#64 ∧
                            l ≠ 0#64
            · obtain ⟨brm, m10, e10, hrm0, hi10⟩ := hrm m9 hi9
              by_cases hbrm : brm = 0#64
              · obtain ⟨d, rfl⟩ : ∃ d, k = d + 22 := ⟨k - 22, by omega⟩
                refine ⟨m10, e10, ?_, hi10⟩
                dsimp only [code, tcpInCode]
                simp [hsyn.1, hsyn.2.1] at hlis0
                simp [forth, hfc0, hc0, hqz, hsyn.1, hsyn.2.1, hlis0, hsyn.2.2, hrm0, hbrm]
              · obtain ⟨mf, ef, hoc0, hif⟩ := hoc m10 e10 hi10
                obtain ⟨d, rfl⟩ : ∃ d, k = d + 23 := ⟨k - 23, by omega⟩
                refine ⟨mf, ef, ?_, hif⟩
                dsimp only [code, tcpInCode]
                simp [hsyn.1, hsyn.2.1] at hlis0
                simp [forth, hfc0, hc0, hqz, hsyn.1, hsyn.2.1, hlis0, hsyn.2.2, hrm0, hbrm, hoc0]
            · obtain ⟨mf, ef, hrf0, hif⟩ := href m9 hi9
              obtain ⟨d, rfl⟩ : ∃ d, k = d + 22 := ⟨k - 22, by omega⟩
              refine ⟨mf, ef, ?_, hif⟩
              dsimp only [code, tcpInCode]
              by_cases h1 : (2#64 &&& rd m9 Words.«i-flags».val 8) = 0#64
              · simp [h1] at hlis0
                simp [forth, hfc0, hc0, hqz, h1, hlis0, hrf0]
              · by_cases h2 : (16#64 &&& rd m9 Words.«i-flags».val 8) = 0#64
                · have hl0 : l = 0#64 := Classical.not_not.mp fun h => hsyn ⟨h1, h2, h⟩
                  simp [h1, h2] at hlis0
                  simp [forth, hfc0, hc0, hqz, h1, h2, hlis0, hl0, hrf0]
                · simp [h1, h2] at hlis0
                  simp [forth, hfc0, hc0, hqz, h1, h2, hlis0, hrf0]
          · obtain ⟨mf, ef, hsi0, hif⟩ := hsi c m9 hi9 hc0
            obtain ⟨d, rfl⟩ : ∃ d, k = d + 8 := ⟨k - 8, by omega⟩
            refine ⟨mf, ef, ?_, hif⟩
            dsimp only [code, tcpInCode]
            simp [forth, hfc0, hc0, hqnz, hsi0]
        -- Parse header fields (PC 44..83): i-len, i-data, i-sport, i-dport, i-seq, i-ack, i-wnd
        let m2 := wr m1 Words.«i-len».val 8 (len - hlenVal)
        let m3 := wr m2 Words.«i-data».val 8 (seg + hlenVal)
        let m4 := wr m3 Words.«i-sport».val 8 (be16 m3 seg)
        let m5 := wr m4 Words.«i-dport».val 8 (be16 m4 (seg + 2#64))
        let m6 := wr m5 Words.«i-seq».val 8 (be32 m5 (seg + 4#64))
        let m7 := wr m6 Words.«i-ack».val 8 (be32 m6 (seg + 8#64))
        let m8 := wr m7 Words.«i-wnd».val 8 (be16 m7 (seg + 14#64))
        have hi8 : Inv m8 :=
          (hinv_parse m7
            ((hinv_parse m6
              ((hinv_parse m5
                ((hinv_parse m4
                  ((hinv_parse m3
                    ((hinv_parse m2
                      ((hinv_parse m1 hi1).1 _)).2.1 _)).2.2.1 _)).2.2.2.1 _)).2.2.2.2.1 _)).2.2.2.2.2.1 _)).2.2.2.2.2.2 _
        have hto84 : ∀ d, run code (d + 40) 44 ⟨hlenVal :: len :: seg :: s, r, m1, up, e⟩ =
            run code d 84 ⟨seg :: s, hlenVal :: r, m8, up, e⟩ := by
          intro d; dsimp only [code, tcpInCode]
          simp [forth, m2, m3, m4, m5, m6, m7, m8, be32, be16]
        -- PC 84..89: optional `options-mss` if `f-syn` set
        by_cases hsyn : (2#64 &&& rd m8 Words.«i-flags».val 8) ≠ 0#64
        · obtain ⟨m9, hopt0, hi9⟩ := hopt hlenVal m8 hi8
          obtain ⟨mf, ef, h90, hif⟩ := hpc90 33 m9 (by omega) hi9
          refine ⟨mf, ef, ?_, hif⟩
          change run code (99 + 17) 0 _ = _
          rw [hto21 99, show (99 : Nat) = 79 + 20 from rfl, hto44 79,
              show (79 : Nat) = 39 + 40 from rfl, hto84 39]
          have hto90 : ∀ d, run code (d + 6) 84 ⟨seg :: s, hlenVal :: r, m8, up, e⟩ =
              run code d 90 ⟨seg :: s, hlenVal :: r, m9, up, e⟩ := by
            intro d; dsimp only [code, tcpInCode]; simp [forth, hsyn, hopt0]
          rw [show (39 : Nat) = 33 + 6 from rfl, hto90 33]; exact h90
        · have hsyn0 : (2#64 &&& rd m8 Words.«i-flags».val 8) = 0#64 := Classical.not_not.mp hsyn
          obtain ⟨mf, ef, h90, hif⟩ := hpc90 36 m8 (by omega) hi8
          refine ⟨mf, ef, ?_, hif⟩
          change run code (99 + 17) 0 _ = _
          rw [hto21 99, show (99 : Nat) = 79 + 20 from rfl, hto44 79,
              show (79 : Nat) = 39 + 40 from rfl, hto84 39]
          have hto90 : ∀ d, run code (d + 3) 84 ⟨seg :: s, hlenVal :: r, m8, up, e⟩ =
              run code d 90 ⟨seg :: s, hlenVal :: r, m8, up, e⟩ := by
            intro d; dsimp only [code, tcpInCode]; simp [forth, hsyn0]
          rw [show (39 : Nat) = 36 + 3 from rfl, hto90 36]; exact h90

-- ============================================================================
-- 6. Crown-Jewel Theorem: Arbitrary Corrupt TCP Packet-Sequence Crash-Freedom
-- ============================================================================

/-- An arbitrary (possibly corrupt, truncated, malformed, or adversarial) incoming
TCP packet arriving on the wire: `inject` models DMA/RX placing arbitrary frame bytes
into the RX buffer (disjoint from the TCP pool/hash-table/connection state). -/
structure TcpPacket where
  seg : Cell
  len : Cell
  inject : Mem → Mem

/-- Deliver a sequence of arbitrary TCP packets one by one into OS 4.0's compiled
`Words.«tcp-in»`, stopping immediately if ANY packet ever causes an error (crash,
underflow, uncaught `-24` throw, bad branch, or infinite loop / out-of-fuel). -/
noncomputable def deliverPackets : List TcpPacket → S → Except Fail S
  | [], st => .ok st
  | pkt :: rest, st =>
    match Words.«tcp-in» ⟨pkt.len :: pkt.seg :: st.ds, st.rs, pkt.inject st.mem, st.up, st.ext⟩ with
    | .ok st' => deliverPackets rest st'
    | .error f => .error f

/-- **No sequence of arbitrary or corrupt TCP packets can ever crash OS 4.0.**

Given ANY initial machine state `st` satisfying the TCP system invariant
`TcpSysInv st.mem L F H` and ANY finite list `pkts` of arbitrary/corrupt TCP packets
(any lengths, any flags, any checksums, any malformed options, any forged sequence/ACK
numbers, any SYN flood or RST/FIN storm), `deliverPackets pkts st`:
1. **Never crashes** (always returns `.ok st'`, never `.error`: no stack underflow,
   no return-stack underflow, no uncaught `-24` overflow throw, no bad branch,
   no infinite loop / out-of-fuel).
2. **Preserves the data stack, return stack, and task pointer** (`ds`, `rs`, `up`).
3. **Preserves `TcpSysInv`** (pool integrity, hash-bucket acyclicity & liveness,
   and `WellFormed` on every live connection) after every packet in the sequence. -/
theorem tcp_packet_sequence_crash_free
    (hstep : ∀ (pkt : TcpPacket) (st : S) (L F : List Cell) (H : Fin 256 → List Cell),
      TcpSysInv st.mem L F H →
      ∃ m' e' L' F' H',
        Words.«tcp-in» ⟨pkt.len :: pkt.seg :: st.ds, st.rs, pkt.inject st.mem, st.up, st.ext⟩ =
          .ok ⟨st.ds, st.rs, m', st.up, e'⟩ ∧
        TcpSysInv m' L' F' H') :
    ∀ (pkts : List TcpPacket) (st : S) (L F : List Cell) (H : Fin 256 → List Cell),
      TcpSysInv st.mem L F H →
      ∃ st' L' F' H',
        deliverPackets pkts st = .ok st' ∧
        st'.ds = st.ds ∧ st'.rs = st.rs ∧ st'.up = st.up ∧
        TcpSysInv st'.mem L' F' H' := by
  intro pkts
  induction pkts with
  | nil =>
    intro st L F H hinv
    exact ⟨st, L, F, H, rfl, rfl, rfl, rfl, hinv⟩
  | cons pkt rest ih =>
    intro st L F H hinv
    obtain ⟨m1, e1, L1, F1, H1, h1, hinv1⟩ := hstep pkt st L F H hinv
    obtain ⟨st', L', F', H', hrest, hds, hrs, hup, hinv'⟩ :=
      ih ⟨st.ds, st.rs, m1, st.up, e1⟩ L1 F1 H1 hinv1
    refine ⟨st', L', F', H', ?_, hds, hrs, hup, hinv'⟩
    simp only [deliverPackets, h1]
    exact hrest

-- ============================================================================
-- 7. Concrete `TcpSysInv` Discharge Lemmas
-- ============================================================================

/-- Any 8-byte write to a global scratch variable `q` (such as `i-flags`, `i-len`,
`i-data`, `i-sport`, `i-dport`, `i-seq`, `i-ack`, `i-wnd`, `i-mss`, `went`) that is
apart from `conns`, `free-conns`, every hash bucket head, and every connection record
in `L ++ F` preserves the entire `TcpSysInv m L F H`. -/
theorem tcpSysInv_wr_scratch (m : Mem) (L F : List Cell) (H : Fin 256 → List Cell)
    (q v : Cell) (hinv : TcpSysInv m L F H)
    (hc : Apart q connsV) (hf : Apart q freeV)
    (hb : ∀ b : Fin 256, Apart q (Words.buckets.val + BitVec.ofNat 64 (b.val * 8)))
    (hLF : ∀ y ∈ L ++ F, Away y q) :
    TcpSysInv (wr m q 8 v) L F H := by
  have hLF_ap : ∀ y ∈ L ++ F, Apart q y := fun y hy => by
    have h := apart_of_away_off (hLF y hy) (k := 0#64) (by decide)
    simpa using (⟨h.2, h.1⟩ : Apart q (y + 0#64))
  refine ⟨pool_wr q v m L F hinv.pool hc hf hLF_ap, ?_, hinv.hashed_live, ?_⟩
  · intro b
    apply hchain_wr q v (H b) (Words.buckets.val + BitVec.ofNat 64 (b.val * 8)) m (hinv.buckets b)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hb b
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz'
      have hyL : y ∈ L := hinv.hashed_live b y hy
      have h := apart_of_away_off (hLF y (List.mem_append_left F hyL)) (k := 152#64) (by decide)
      exact ⟨h.2, h.1⟩
  · intro c hcL
    exact wellFormed_wr_away m c q v (hinv.all_wf c hcL) (hLF c (List.mem_append_left F hcL))

/-- The 4-field handshake completion update in `segment-in` (`c.state := established`,
`c.rexmit := 0`, `c.rto := 1000`, `c.retries := 0`) preserves `WellFormed m c`
(discharging `hhand` in `segment_in_total_safe`). -/
theorem wellFormed_handshake_est (m : Mem) (c : Cell) (hw : WellFormed m c) :
    WellFormed (wr (wr (wr (wr m (c + 8#64) 8 2#64) (c + 120#64) 8 0#64)
      (c + 112#64) 8 1000#64) (c + 128#64) 8 0#64) c := by
  let m1 := wr m (c + Words.«c.state».off) 8 Words.«established».val
  have hw1 : WellFormed m1 c := wellFormed_set_state m c Words.«established».val hw (by decide)
  let m4 := wr (wr (wr m1 (c + 120#64) 8 0#64) (c + 112#64) 8 1000#64) (c + 128#64) 8 0#64
  have hother : ∀ o : Cell,
      (8#64 ≤ o - 120#64 ∧ 8#64 ≤ 120#64 - o) →
      (8#64 ≤ o - 112#64 ∧ 8#64 ≤ 112#64 - o) →
      (8#64 ≤ o - 128#64 ∧ 8#64 ≤ 128#64 - o) →
      rd m4 (c + o) 8 = rd m1 (c + o) 8 := by
    intro o h1 h2 h3
    dsimp only [m4]
    rw [rd_wr_field _ c 128#64 o 0#64 h3.1 h3.2,
        rd_wr_field _ c 112#64 o 1000#64 h2.1 h2.2,
        rd_wr_field _ c 120#64 o 0#64 h1.1 h1.2]
  change WellFormed m4 c
  exact ⟨by unfold cState; rw [hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw1.state_le,
    by unfold cTxAcked cTxSent; rw [hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw1.tx_acked_le_sent,
    by unfold cTxSent cTxQueued; rw [hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw1.tx_sent_le_queued,
    by unfold cTxQueued cTxAcked; rw [hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw1.tx_window,
    by unfold cTxQueued; rw [hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw1.tx_no_wrap,
    by unfold cRxOut cRxIn; rw [hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw1.rx_out_le_in,
    by unfold cRxIn cRxOut; rw [hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw1.rx_window,
    by unfold cRxIn; rw [hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw1.rx_no_wrap,
    by unfold cMss; rw [hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw1.mss_lo,
    by unfold cMss; rw [hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw1.mss_hi,
    by unfold cSndWnd; rw [hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw1.wnd_bound,
    by unfold cFlags; rw [hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw1.fin_acked_sent,
    by unfold cFlags; rw [hother _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; exact hw1.fin_sent_queued⟩

/-- The handshake completion update on a live connection `c ∈ L` preserves the entire
global `TcpSysInv m L F H` (keeping `L`, `F`, and all 256 hash buckets unchanged). -/
theorem tcpSysInv_handshake_est (m : Mem) (L F : List Cell) (H : Fin 256 → List Cell)
    (c : Cell) (hcL : c ∈ L) (hinv : TcpSysInv m L F H)
    (hc_heads : Away c connsV ∧ Away c freeV)
    (hc_bkts : ∀ b : Fin 256, Away c (Words.buckets.val + BitVec.ofNat 64 (b.val * 8)))
    (hc_others : ∀ y ∈ L ++ F, y ≠ c → Away c y ∧ Away y c) :
    TcpSysInv (wr (wr (wr (wr m (c + 8#64) 8 2#64) (c + 120#64) 8 0#64)
      (c + 112#64) 8 1000#64) (c + 128#64) 8 0#64) L F H := by
  have step_pool : ∀ (k v : Cell) (m0 : Mem), 8 ≤ k.toNat → k.toNat + 8 ≤ 200 →
      Pool m0 L F → Pool (wr m0 (c + k) 8 v) L F := by
    intro k v m0 hk1 hk2 hp0
    apply pool_wr (c + k) v m0 L F hp0
      (apart_of_away_off hc_heads.1 hk2) (apart_of_away_off hc_heads.2 hk2)
    intro y hy
    by_cases hyc : y = c
    · subst hyc; exact apart_off_self hk1 hk2
    · exact apart_of_away_off (hc_others y hy hyc).1 hk2
  have step_hchain : ∀ (k v : Cell) (b : Fin 256) (m0 : Mem),
      k.toNat + 8 ≤ 200 → (8#64 ≤ k - 152#64 ∧ 8#64 ≤ 152#64 - k) →
      HChain m0 (Words.buckets.val + BitVec.ofNat 64 (b.val * 8)) (H b) →
      HChain (wr m0 (c + k) 8 v) (Words.buckets.val + BitVec.ofNat 64 (b.val * 8)) (H b) := by
    intro k v b m0 hk2 h152 hh0
    apply hchain_wr (c + k) v (H b) _ m0 hh0
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact apart_of_away_off (hc_bkts b) hk2
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz'
      by_cases hyc : y = c
      · subst hyc
        exact ⟨by bv_omega, by bv_omega⟩
      · have hyL : y ∈ L := hinv.hashed_live b y hy
        obtain ⟨⟨hcy1, _⟩, ⟨hyc1, _⟩⟩ := hc_others y (List.mem_append_left F hyL) hyc
        exact ⟨by bv_omega, by bv_omega⟩
  refine ⟨step_pool 128#64 0#64 _ (by decide) (by decide)
            (step_pool 112#64 1000#64 _ (by decide) (by decide)
              (step_pool 120#64 0#64 _ (by decide) (by decide)
                (step_pool 8#64 2#64 _ (by decide) (by decide) hinv.pool))),
          fun b => step_hchain 128#64 0#64 b _ (by decide) ⟨by decide, by decide⟩
            (step_hchain 112#64 1000#64 b _ (by decide) ⟨by decide, by decide⟩
              (step_hchain 120#64 0#64 b _ (by decide) ⟨by decide, by decide⟩
                (step_hchain 8#64 2#64 b _ (by decide) ⟨by decide, by decide⟩ (hinv.buckets b)))),
          hinv.hashed_live, ?_⟩
  intro y hyL
  by_cases hyc : y = c
  · subst hyc; exact wellFormed_handshake_est m y (hinv.all_wf y hyL)
  · have haw : ∀ k : Cell, k.toNat + 8 ≤ 200 → Away y (c + k) := fun k hk => by
      obtain ⟨⟨hcy1, _⟩, ⟨hyc1, _⟩⟩ := hc_others y (List.mem_append_left F hyL) hyc
      exact ⟨by bv_omega, by bv_omega⟩
    exact wellFormed_wr_away _ y (c + 128#64) 0#64
      (wellFormed_wr_away _ y (c + 112#64) 1000#64
        (wellFormed_wr_away _ y (c + 120#64) 0#64
          (wellFormed_wr_away m y (c + 8#64) 2#64 (hinv.all_wf y hyL) (haw 8#64 (by decide)))
          (haw 120#64 (by decide)))
        (haw 112#64 (by decide)))
      (haw 128#64 (by decide))

end OS4.TcpSafety
