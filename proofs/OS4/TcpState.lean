import OS4.ConnPool
import OS4.Core

/-!
# TCP state machine invariants and RFC 5961 off-path resistance (V7)

Proves connection-level invariants and off-path attack resistance directly on
the compiled Forth words of `forth/net/tcp.fs`:

## 1. 32-bit sequence arithmetic (`s32`, `snd-una`, `snd-nxt`, `rcv-nxt`)
- `s32_spec`, `s32_of_small`, `s32_add_small`: exact semantics of `s32` and
  wrap-around subtraction.
- `snd_nxt_sub_una_s32`: under `WellFormed`, `s32 (snd-nxt - snd-una)` equals
  `in-flight + (fin-sent && !fin-acked ? 1 : 0)`, even across a 32-bit wrap.

## 2. `WellFormed` connection invariants
- Transmit ring ordering: `tx-acked ≤ tx-sent ≤ tx-queued ≤ tx-acked + /tx` (8192).
- Receive ring ordering: `rx-out ≤ rx-in ≤ rx-out + /rx` (4096).
- MSS bounds: `64 ≤ c.mss ≤ 1460` (`our-mss`), window bound `c.snd-wnd ≤ 65535`.
- State and FIN-flag consistency: `c.state ≤ 8`, `fin-acked → fin-sent → fin-queued`.
- Preserved by:
  - `openHeaderM_wellFormed`: `open-conn`'s header setup establishes `WellFormed`.
  - `sendable_bounds`: `0 ≤ sendable ≤ min unsent c.mss ≤ 1460`, so `(segment-out)`
    never triggers `-24` and `send-data` keeps `tx-sent ≤ tx-queued`.
  - `send_data_wellFormed`: `send-data` (for `0 ≤ n ≤ unsent`) preserves `WellFormed`.
  - `acked_wellFormed`: `acked` preserves `WellFormed` for any `i-ack` (including
    wrapping 32-bit sequence numbers and out-of-range ACKs).
  - `unsend_fin_wellFormed`: `unsend-fin` keeps `WellFormed`.
  - `wellFormed_after_rx_ring_writes` & `wellFormed_rx_in_add`: `data-in` preserves
    `WellFormed` (reusing `ConnPool.data_in_loop_writes` for the receive ring copy).
  - `wellFormed_retransmit_reset`: `retransmit`'s go-back-N reset and zero-window
    probe preserve `WellFormed`.

## 3. RFC 5961 / RFC 793 off-path non-interference on `Words.«segment-in»`
- `segment_in_forged_rst_drop`: a RST with `i-seq ≠ rcv-nxt` outside `rx-room`
  is an exact no-op (zero memory writes, never calls `release-conn`).
- `segment_in_forged_rst_challenge`: a RST with `i-seq ≠ rcv-nxt` inside
  `rx-room` reduces to `challenge` (never calls `release-conn`).
- `segment_in_forged_syn_challenge`: a non-RST SYN in any state other than
  `syn-received` reduces to `challenge` (never resets or alters state).
- `segment_in_out_of_window`: any non-RST, non-SYN segment failing `acceptable?`
  reduces to `challenge` before inspecting `i-ack` or altering connection state.
- `segment_in_syn_received_bad_ack`: in `syn-received`, an acceptable segment
  with `f-ack = 0` or `i-ack ≠ (c.iss + 1) mod 2^32` is an exact no-op.
- `segment_in_no_ack`: an acceptable segment with `f-ack = 0` (outside
  `syn-received`) is an exact no-op.
- `segment_in_bad_ack`: an acceptable ACK segment failing `ack-ok?` reduces to
  `challenge` without touching `c.snd-wnd`, `c.tx-acked`, `c.rx-in`, or `c.state`.
- `window_in_rejects_old`: `window-in` is an exact no-op when `i-ack < snd-una`
  (32-bit signed) or `(i-seq, i-ack)` is older than `(c.wl1, c.wl2)` (defect 32).
-/

namespace OS4.TcpState
open OS4 OS4.Pools OS4.ConnPool

/-! ## 1. Field accessors and memory-separation helpers -/

theorem rd_wr_field (m : Mem) (c o1 o2 v : Cell)
    (h1 : 8#64 ≤ o2 - o1) (h2 : 8#64 ≤ o1 - o2) :
    rd (wr m (c + o1) 8 v) (c + o2) 8 = rd m (c + o2) 8 :=
  rd_wr_other m (c + o1) (c + o2) v (by bv_omega) (by bv_omega)

def cState (m : Mem) (c : Cell) : Cell := rd m (c + Words.«c.state».off) 8
def cIss (m : Mem) (c : Cell) : Cell := rd m (c + Words.«c.iss».off) 8
def cIrs (m : Mem) (c : Cell) : Cell := rd m (c + Words.«c.irs».off) 8
def cTxAcked (m : Mem) (c : Cell) : Cell := rd m (c + Words.«c.tx-acked».off) 8
def cTxSent (m : Mem) (c : Cell) : Cell := rd m (c + Words.«c.tx-sent».off) 8
def cTxQueued (m : Mem) (c : Cell) : Cell := rd m (c + Words.«c.tx-queued».off) 8
def cRxIn (m : Mem) (c : Cell) : Cell := rd m (c + Words.«c.rx-in».off) 8
def cRxOut (m : Mem) (c : Cell) : Cell := rd m (c + Words.«c.rx-out».off) 8
def cSndWnd (m : Mem) (c : Cell) : Cell := rd m (c + Words.«c.snd-wnd».off) 8
def cMss (m : Mem) (c : Cell) : Cell := rd m (c + Words.«c.mss».off) 8
def cFlags (m : Mem) (c : Cell) : Cell := rd m (c + Words.«c.flags».off) 8
def cWl1 (m : Mem) (c : Cell) : Cell := rd m (c + Words.«c.wl1».off) 8
def cWl2 (m : Mem) (c : Cell) : Cell := rd m (c + Words.«c.wl2».off) 8

def hasFlag (fl bit : Cell) : Bool := (fl &&& bit) != 0#64

def sndUna (m : Mem) (c : Cell) : Cell :=
  let base := cIss m c + 1#64 + cTxAcked m c
  (if hasFlag (cFlags m c) Words.«fin-acked».val then base + 1#64 else base) &&& 4294967295#64

def sndNxt (m : Mem) (c : Cell) : Cell :=
  let base := cIss m c + 1#64 + cTxSent m c
  (if hasFlag (cFlags m c) Words.«fin-sent».val then base + 1#64 else base) &&& 4294967295#64

def rcvNxt (m : Mem) (c : Cell) : Cell :=
  let base := cIrs m c + 1#64 + cRxIn m c
  (if hasFlag (cFlags m c) Words.«fin-received».val then base + 1#64 else base) &&& 4294967295#64

def inFlight (m : Mem) (c : Cell) : Cell := cTxSent m c - cTxAcked m c
def unsent (m : Mem) (c : Cell) : Cell := cTxQueued m c - cTxSent m c
def rxUnread (m : Mem) (c : Cell) : Cell := cRxIn m c - cRxOut m c
def rxRoom (m : Mem) (c : Cell) : Cell := 4096#64 - rxUnread m c
def txRoom (m : Mem) (c : Cell) : Cell := 8192#64 - (cTxQueued m c - cTxAcked m c)

/-! ## 2. 32-bit signed wrap-around (`s32`) and pure helper specs -/

def s32 (u : Cell) : Cell :=
  let lo := u &&& 4294967295#64
  if (lo &&& 2147483648#64) != 0#64 then lo - 4294967296#64 else lo

theorem s32_spec (u : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«s32» ⟨u :: s, r, m, up, e⟩ = .ok ⟨s32 u :: s, r, m, up, e⟩ := by
  unfold s32
  forth_auto

theorem s32_zero : s32 0#64 = 0#64 := by decide

theorem s32_of_small {d : Cell} (hd : d.toNat < 2147483648) : s32 d = d := by
  have hd' : d < 2147483648#64 := by bv_omega
  unfold s32
  bv_decide

theorem s32_add_small (x d : Cell) (hd : d.toNat < 2147483648) :
    s32 (((x + d) &&& 4294967295#64) - (x &&& 4294967295#64)) = d := by
  have hd' : d < 2147483648#64 := by bv_omega
  unfold s32
  bv_decide

theorem flagQ_spec (c bit : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«flag?» ⟨bit :: c :: s, r, m, up, e⟩ =
      .ok ⟨flag (hasFlag (cFlags m c) bit) :: s, r, m, up, e⟩ := by
  unfold hasFlag cFlags
  forth_run
  congr 2; bv_decide

theorem iFlagQ_spec (bit : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«i-flag?» ⟨bit :: s, r, m, up, e⟩ =
      .ok ⟨flag (hasFlag (rd m Words.«i-flags».val 8) bit) :: s, r, m, up, e⟩ := by
  unfold hasFlag
  forth_run
  congr 2; bv_decide

theorem sndUna_spec (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«snd-una» ⟨c :: s, r, m, up, e⟩ = .ok ⟨sndUna m c :: s, r, m, up, e⟩ := by
  unfold sndUna hasFlag cIss cTxAcked cFlags
  forth_auto

theorem sndNxt_spec (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«snd-nxt» ⟨c :: s, r, m, up, e⟩ = .ok ⟨sndNxt m c :: s, r, m, up, e⟩ := by
  unfold sndNxt hasFlag cIss cTxSent cFlags
  forth_auto

theorem rcvNxt_spec (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«rcv-nxt» ⟨c :: s, r, m, up, e⟩ = .ok ⟨rcvNxt m c :: s, r, m, up, e⟩ := by
  unfold rcvNxt hasFlag cIrs cRxIn cFlags
  forth_auto

theorem inFlight_spec (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«in-flight» ⟨c :: s, r, m, up, e⟩ = .ok ⟨inFlight m c :: s, r, m, up, e⟩ := by
  unfold inFlight cTxSent cTxAcked
  forth_run

theorem unsent_spec (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«unsent» ⟨c :: s, r, m, up, e⟩ = .ok ⟨unsent m c :: s, r, m, up, e⟩ := by
  unfold unsent cTxQueued cTxSent
  forth_run

theorem rxUnread_spec (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«rx-unread» ⟨c :: s, r, m, up, e⟩ = .ok ⟨rxUnread m c :: s, r, m, up, e⟩ := by
  unfold rxUnread cRxIn cRxOut
  forth_run

theorem rxRoom_spec (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«rx-room» ⟨c :: s, r, m, up, e⟩ = .ok ⟨rxRoom m c :: s, r, m, up, e⟩ := by
  unfold rxRoom rxUnread cRxIn cRxOut
  forth_run

theorem txRoom_spec (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«tx-room» ⟨c :: s, r, m, up, e⟩ = .ok ⟨txRoom m c :: s, r, m, up, e⟩ := by
  unfold txRoom cTxQueued cTxAcked
  forth_run

/-! ## 3. `WellFormed` connection invariant -/

/-- Well-formedness of a TCP connection record `c` in memory `m`:
transmit and receive ring counters ordered and bounded by `/tx` (8192) and `/rx` (4096),
no 64-bit counter wrap, MSS in `[64, 1460]`, 16-bit window, valid state `0..8`,
and consistent FIN flags (`fin-acked → fin-sent → fin-queued`). -/
structure WellFormed (m : Mem) (c : Cell) : Prop where
  state_le : (cState m c).toNat ≤ 8
  tx_acked_le_sent : (cTxAcked m c).toNat ≤ (cTxSent m c).toNat
  tx_sent_le_queued : (cTxSent m c).toNat ≤ (cTxQueued m c).toNat
  tx_window : (cTxQueued m c).toNat ≤ (cTxAcked m c).toNat + 8192
  tx_no_wrap : (cTxQueued m c).toNat + 8192 < 2^63
  rx_out_le_in : (cRxOut m c).toNat ≤ (cRxIn m c).toNat
  rx_window : (cRxIn m c).toNat ≤ (cRxOut m c).toNat + 4096
  rx_no_wrap : (cRxIn m c).toNat + 4096 < 2^63
  mss_lo : 64 ≤ (cMss m c).toNat
  mss_hi : (cMss m c).toNat ≤ 1460
  wnd_bound : (cSndWnd m c).toNat ≤ 65535
  fin_acked_sent : hasFlag (cFlags m c) Words.«fin-acked».val = true →
    hasFlag (cFlags m c) Words.«fin-sent».val = true
  fin_sent_queued : hasFlag (cFlags m c) Words.«fin-sent».val = true →
    hasFlag (cFlags m c) Words.«fin-queued».val = true

/-- Under `WellFormed`, `inFlight ≤ 8192`, `unsent ≤ 8192`, `rxUnread ≤ 4096`, `rxRoom ≤ 4096`. -/
theorem wf_inFlight_le {m : Mem} {c : Cell} (hw : WellFormed m c) :
    (inFlight m c).toNat ≤ 8192 := by
  have := hw.tx_acked_le_sent; have := hw.tx_sent_le_queued; have := hw.tx_window
  unfold inFlight; bv_omega

theorem wf_unsent_le {m : Mem} {c : Cell} (hw : WellFormed m c) :
    (unsent m c).toNat ≤ 8192 := by
  have := hw.tx_acked_le_sent; have := hw.tx_sent_le_queued; have := hw.tx_window
  unfold unsent; bv_omega

theorem wf_rxRoom_le {m : Mem} {c : Cell} (hw : WellFormed m c) :
    (rxRoom m c).toNat ≤ 4096 := by
  have := hw.rx_out_le_in; have := hw.rx_window
  unfold rxRoom rxUnread; bv_omega

/-- **32-bit wrap-around theorem:** under `WellFormed`, `s32 (snd-nxt - snd-una)` is
always exactly `in-flight + (if fin-sent ∧ ¬fin-acked then 1 else 0)`, never wrapping
to a negative number even when `c.iss + 1 + c.tx-acked` crosses `2^32`. -/
theorem snd_nxt_sub_una_s32 {m : Mem} {c : Cell} (hw : WellFormed m c) :
    s32 (sndNxt m c - sndUna m c) =
      inFlight m c + (if hasFlag (cFlags m c) Words.«fin-sent».val && !hasFlag (cFlags m c) Words.«fin-acked».val
                      then 1#64 else 0#64) := by
  unfold sndNxt sndUna inFlight
  have hif : (cTxSent m c - cTxAcked m c).toNat ≤ 8192 := wf_inFlight_le hw
  have hfa := hw.fin_acked_sent
  cases hfs : hasFlag (cFlags m c) Words.«fin-sent».val <;>
    cases hfak : hasFlag (cFlags m c) Words.«fin-acked».val
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, BitVec.add_zero]
    have hEq : cIss m c + 1#64 + cTxSent m c =
        (cIss m c + 1#64 + cTxAcked m c) + (cTxSent m c - cTxAcked m c) := by bv_omega
    rw [hEq]
    exact s32_add_small (cIss m c + 1#64 + cTxAcked m c) (cTxSent m c - cTxAcked m c) (by omega)
  · exact absurd (hfa hfak) (by rw [hfs]; decide)
  · simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.and_self]
    have hEq : cIss m c + 1#64 + cTxSent m c + 1#64 =
        (cIss m c + 1#64 + cTxAcked m c) + ((cTxSent m c - cTxAcked m c) + 1#64) := by bv_omega
    rw [hEq]
    exact s32_add_small (cIss m c + 1#64 + cTxAcked m c) ((cTxSent m c - cTxAcked m c) + 1#64) (by bv_omega)
  · simp only [↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true, BitVec.add_zero]
    have hEq : cIss m c + 1#64 + cTxSent m c + 1#64 =
        (cIss m c + 1#64 + cTxAcked m c + 1#64) + (cTxSent m c - cTxAcked m c) := by bv_omega
    rw [hEq]
    exact s32_add_small (cIss m c + 1#64 + cTxAcked m c + 1#64) (cTxSent m c - cTxAcked m c) (by omega)

/-- Any write to a byte outside the connection's 200-byte header preserves `WellFormed`. -/
theorem wellFormed_of_header_eq {m m' : Mem} {c : Cell} (hw : WellFormed m c)
    (heq : ∀ o : Cell, o.toNat + 8 ≤ 200 → rd m' (c + o) 8 = rd m (c + o) 8) :
    WellFormed m' c := by
  have h1 := heq Words.«c.state».off (by decide)
  have h2 := heq Words.«c.tx-acked».off (by decide)
  have h3 := heq Words.«c.tx-sent».off (by decide)
  have h4 := heq Words.«c.tx-queued».off (by decide)
  have h5 := heq Words.«c.rx-in».off (by decide)
  have h6 := heq Words.«c.rx-out».off (by decide)
  have h7 := heq Words.«c.snd-wnd».off (by decide)
  have h8 := heq Words.«c.mss».off (by decide)
  have h9 := heq Words.«c.flags».off (by decide)
  exact ⟨by unfold cState; rw [h1]; exact hw.state_le,
    by unfold cTxAcked cTxSent; rw [h2, h3]; exact hw.tx_acked_le_sent,
    by unfold cTxSent cTxQueued; rw [h3, h4]; exact hw.tx_sent_le_queued,
    by unfold cTxQueued cTxAcked; rw [h4, h2]; exact hw.tx_window,
    by unfold cTxQueued; rw [h4]; exact hw.tx_no_wrap,
    by unfold cRxOut cRxIn; rw [h6, h5]; exact hw.rx_out_le_in,
    by unfold cRxIn cRxOut; rw [h5, h6]; exact hw.rx_window,
    by unfold cRxIn; rw [h5]; exact hw.rx_no_wrap,
    by unfold cMss; rw [h8]; exact hw.mss_lo,
    by unfold cMss; rw [h8]; exact hw.mss_hi,
    by unfold cSndWnd; rw [h7]; exact hw.wnd_bound,
    by unfold cFlags; rw [h9]; exact hw.fin_acked_sent,
    by unfold cFlags; rw [h9]; exact hw.fin_sent_queued⟩

/-! ## 4. Invariant establishment and preservation -/

/-- `open-conn`'s header setup (`openHeaderM` on a zeroed header) establishes `WellFormed`,
given `wnd ≤ 65535` (from `n16@`) and `64 ≤ mss ≤ 1460` (from `our-mss min 64 max`). -/
theorem openHeaderM_wellFormed (m : Mem) (c dport sport rip seq iss wnd mss : Cell)
    (hzero : ∀ o : Cell, o.toNat + 8 ≤ 200 → rd m (c + o) 8 = 0#64)
    (hwnd : wnd.toNat ≤ 65535) (hmss1 : 64 ≤ mss.toNat) (hmss2 : mss.toNat ≤ 1460) :
    WellFormed (openHeaderM m c dport sport rip seq iss wnd mss) c := by
  have hr : ∀ o : Cell, o.toNat + 8 ≤ 200 →
      (∀ k : Cell, (k = 8#64 ∨ k = 16#64 ∨ k = 24#64 ∨ k = 32#64 ∨ k = 40#64 ∨
        k = 48#64 ∨ k = 96#64 ∨ k = 104#64 ∨ k = 176#64) → 8#64 ≤ o - k ∧ 8#64 ≤ k - o) →
      rd (openHeaderM m c dport sport rip seq iss wnd mss) (c + o) 8 = 0#64 := by
    intro o ho hap
    unfold openHeaderM
    have ha1 := hap 104#64 (by simp)
    have ha2 := hap 96#64 (by simp)
    have ha3 := hap 40#64 (by simp)
    have ha4 := hap 176#64 (by simp)
    have ha5 := hap 48#64 (by simp)
    have ha6 := hap 32#64 (by simp)
    have ha7 := hap 24#64 (by simp)
    have ha8 := hap 16#64 (by simp)
    have ha9 := hap 8#64 (by simp)
    rw [rd_wr_field _ c 104#64 o _ ha1.1 ha1.2,
      rd_wr_field _ c 96#64 o _ ha2.1 ha2.2,
      rd_wr_field _ c 40#64 o _ ha3.1 ha3.2,
      rd_wr_field _ c 176#64 o _ ha4.1 ha4.2,
      rd_wr_field _ c 48#64 o _ ha5.1 ha5.2,
      rd_wr_field _ c 32#64 o _ ha6.1 ha6.2,
      rd_wr_field _ c 24#64 o _ ha7.1 ha7.2,
      rd_wr_field _ c 16#64 o _ ha8.1 ha8.2,
      rd_wr_field _ c 8#64 o _ ha9.1 ha9.2]
    exact hzero o ho
  have hst : cState (openHeaderM m c dport sport rip seq iss wnd mss) c = 1#64 := by
    change rd (openHeaderM m c dport sport rip seq iss wnd mss) (c + 8#64) 8 = 1#64
    unfold openHeaderM
    rw [rd_wr_field _ c 104#64 8#64 _ (by decide) (by decide),
      rd_wr_field _ c 96#64 8#64 _ (by decide) (by decide),
      rd_wr_field _ c 40#64 8#64 _ (by decide) (by decide),
      rd_wr_field _ c 176#64 8#64 _ (by decide) (by decide),
      rd_wr_field _ c 48#64 8#64 _ (by decide) (by decide),
      rd_wr_field _ c 32#64 8#64 _ (by decide) (by decide),
      rd_wr_field _ c 24#64 8#64 _ (by decide) (by decide),
      rd_wr_field _ c 16#64 8#64 _ (by decide) (by decide),
      rd_wr_same]
  have hwnd' : cSndWnd (openHeaderM m c dport sport rip seq iss wnd mss) c = wnd := by
    change rd (openHeaderM m c dport sport rip seq iss wnd mss) (c + 96#64) 8 = wnd
    unfold openHeaderM
    rw [rd_wr_field _ c 104#64 96#64 _ (by decide) (by decide), rd_wr_same]
  have hmss' : cMss (openHeaderM m c dport sport rip seq iss wnd mss) c = mss := by
    change rd (openHeaderM m c dport sport rip seq iss wnd mss) (c + 104#64) 8 = mss
    unfold openHeaderM
    exact rd_wr_same _ _ _
  have h56 : cTxAcked (openHeaderM m c dport sport rip seq iss wnd mss) c = 0#64 :=
    hr 56#64 (by decide) (by intro k hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have h64 : cTxSent (openHeaderM m c dport sport rip seq iss wnd mss) c = 0#64 :=
    hr 64#64 (by decide) (by intro k hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have h72 : cTxQueued (openHeaderM m c dport sport rip seq iss wnd mss) c = 0#64 :=
    hr 72#64 (by decide) (by intro k hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have h80 : cRxIn (openHeaderM m c dport sport rip seq iss wnd mss) c = 0#64 :=
    hr 80#64 (by decide) (by intro k hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have h88 : cRxOut (openHeaderM m c dport sport rip seq iss wnd mss) c = 0#64 :=
    hr 88#64 (by decide) (by intro k hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have h136 : cFlags (openHeaderM m c dport sport rip seq iss wnd mss) c = 0#64 :=
    hr 136#64 (by decide) (by intro k hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨by rw [hst]; decide,
    by rw [h56, h64]; decide, by rw [h64, h72]; decide, by rw [h72, h56]; decide,
    by rw [h72]; decide, by rw [h88, h80]; decide, by rw [h80, h88]; decide,
    by rw [h80]; decide, by rw [hmss']; exact hmss1, by rw [hmss']; exact hmss2,
    by rw [hwnd']; exact hwnd,
    by rw [h136]; unfold hasFlag; decide,
    by rw [h136]; unfold hasFlag; decide⟩

private theorem sendable_math (un ifl wnd mss : Cell)
    (hun : un ≤ 8192#64) (hif : ifl ≤ 8192#64) (hwnd : wnd ≤ 65535#64)
    (hmss1 : 64#64 ≤ mss) (hmss2 : mss ≤ 1460#64) :
    let w := wnd - ifl
    let w0 := if w.slt 0#64 then 0#64 else w
    let m1 := if un.slt w0 then un else w0
    let res := if m1.slt mss then m1 else mss
    res ≤ un ∧ res ≤ mss ∧ res ≤ 1460#64 := by
  bv_decide

/-- `sendable` returns a value `n` with `0 ≤ n ≤ unsent` and `n ≤ c.mss ≤ 1460`
(`our-mss`), so `(segment-out)`'s `our-mss u>` check never throws `-24` and
`send-data` keeps `c.tx-sent ≤ c.tx-queued`. -/
theorem sendable_bounds (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hw : WellFormed m c) :
    ∃ n : Cell,
      Words.«sendable» ⟨c :: s, r, m, up, e⟩ = .ok ⟨n :: s, r, m, up, e⟩ ∧
      n.toNat ≤ (unsent m c).toNat ∧
      n.toNat ≤ (cMss m c).toNat ∧
      n.toNat ≤ 1460 := by
  have hun : (unsent m c).toNat ≤ 8192 := wf_unsent_le hw
  have hif : (inFlight m c).toNat ≤ 8192 := wf_inFlight_le hw
  have hwnd : (cSndWnd m c).toNat ≤ 65535 := hw.wnd_bound
  have hmss1 : 64 ≤ (cMss m c).toNat := hw.mss_lo
  have hmss2 : (cMss m c).toNat ≤ 1460 := hw.mss_hi
  let w := cSndWnd m c - inFlight m c
  let w0 := if w.slt 0#64 then 0#64 else w
  let m1 := if (unsent m c).slt w0 then unsent m c else w0
  let res := if m1.slt (cMss m c) then m1 else cMss m c
  have ⟨hm1, hm2, hm3⟩ := sendable_math (unsent m c) (inFlight m c) (cSndWnd m c) (cMss m c)
    (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
  refine ⟨res, ?_, BitVec.le_def.mp hm1, BitVec.le_def.mp hm2, BitVec.le_def.mp hm3⟩
  have hu := unsent_spec c (c :: s) r m up e
  have hi : Words.«in-flight» ⟨c :: rd m (c + 96#64) 8 :: unsent m c :: c :: s, r, m, up, e⟩ =
      .ok ⟨inFlight m c :: rd m (c + 96#64) 8 :: unsent m c :: c :: s, r, m, up, e⟩ :=
    inFlight_spec c (rd m (c + 96#64) 8 :: unsent m c :: c :: s) r m up e
  have hmx : Words.«max» ⟨0#64 :: (rd m (c + 96#64) 8 - inFlight m c) :: unsent m c :: c :: s, r, m, up, e⟩ =
      .ok ⟨w0 :: unsent m c :: c :: s, r, m, up, e⟩ :=
    Core.max (unsent m c :: c :: s) r m up e w 0#64
  have hmn1 : Words.«min» ⟨w0 :: unsent m c :: c :: s, r, m, up, e⟩ =
      .ok ⟨m1 :: c :: s, r, m, up, e⟩ :=
    Core.min (c :: s) r m up e (unsent m c) w0
  have hmn2 : Words.«min» ⟨rd m (c + 104#64) 8 :: m1 :: s, r, m, up, e⟩ =
      .ok ⟨res :: s, r, m, up, e⟩ :=
    Core.min s r m up e m1 (cMss m c)
  rw [show Words.«sendable» = thread Words.«sendable».code from rfl]
  simp only [Words.«sendable».code]
  generalize Words.«unsent» = U at hu ⊢
  generalize Words.«in-flight» = IF at hi ⊢
  generalize Words.«max» = MX at hmx ⊢
  generalize Words.«min» = MN at hmn1 hmn2 ⊢
  simp [thread, forth, hu, hi, hmx, hmn1, hmn2]

/-- Abstracted `send-data` thread (abstracting `segment-out` and `arm-rexmit`). -/
noncomputable def sendDataCode (SO AR : Sem) : List Ins :=
  [.call Prim.over, .call Prim.dup, .call Words.«snd-nxt», .call Words.«f-ack»,
   .call Words.«f-psh», .call Prim.or, .lit 2, .call Prim.pick, .call Words.«c.tx-sent»,
   .call Prim.fetch, .lit 4, .call Prim.pick, .call SO, .call Prim.over, .call Words.«c.tx-sent»,
   .call Words.«+!», .call Prim.dup, .call Words.«c.rexmit», .call Prim.fetch, .call Prim.zequal,
   .zbranch 23, .call Prim.dup, .call AR, .exit]

theorem sendDataCode_eq :
    Words.«send-data».code = sendDataCode Words.«segment-out» Words.«arm-rexmit» := rfl

set_option maxHeartbeats 4000000 in
/-- `send-data` preserves `WellFormed` for any `n ≤ unsent`, given that
`segment-out` and `arm-rexmit` do not disturb the connection's WellFormed fields. -/
theorem send_data_wellFormed (c n : Cell) (s r : List Cell) (m m1 : Mem) (up : Cell) (e e1 : Nat)
    (hw : WellFormed m c) (hn : n.toNat ≤ (unsent m c).toNat)
    (hso : Words.«segment-out» ⟨n :: cTxSent m c :: 24#64 :: sndNxt m c :: c :: n :: c :: s, r, m, up, e⟩ =
      .ok ⟨n :: c :: s, r, m1, up, e1⟩)
    (hso_hdr : ∀ o : Cell, o.toNat + 8 ≤ 200 → rd m1 (c + o) 8 = rd m (c + o) 8)
    (har : ∀ (m' : Mem) (e' : Nat), WellFormed m' c →
      ∃ m'' e'', Words.«arm-rexmit» ⟨c :: c :: s, r, m', up, e'⟩ = .ok ⟨c :: s, r, m'', up, e''⟩ ∧
        WellFormed m'' c) :
    ∃ m' e', Words.«send-data» ⟨n :: c :: s, r, m, up, e⟩ = .ok ⟨c :: s, r, m', up, e'⟩ ∧
      WellFormed m' c := by
  have hw1 : WellFormed m1 c := wellFormed_of_header_eq hw hso_hdr
  have hun1 : unsent m1 c = unsent m c := by
    unfold unsent cTxQueued cTxSent
    rw [hso_hdr Words.«c.tx-queued».off (by decide), hso_hdr Words.«c.tx-sent».off (by decide)]
  have hn1 : n.toNat ≤ (unsent m1 c).toNat := by rw [hun1]; exact hn
  let m2 := wr m1 (c + Words.«c.tx-sent».off) 8 (cTxSent m1 c + n)
  have hw2 : WellFormed m2 c := by
    have hts : cTxSent m2 c = cTxSent m1 c + n := rd_wr_same _ _ _
    have hother : ∀ o : Cell, 8#64 ≤ o - Words.«c.tx-sent».off → 8#64 ≤ Words.«c.tx-sent».off - o →
        rd m2 (c + o) 8 = rd m1 (c + o) 8 :=
      fun o h1 h2 => rd_wr_field m1 c Words.«c.tx-sent».off o _ h1 h2
    have hst : cState m2 c = cState m1 c := hother 8#64 (by decide) (by decide)
    have hta : cTxAcked m2 c = cTxAcked m1 c := hother 56#64 (by decide) (by decide)
    have htq : cTxQueued m2 c = cTxQueued m1 c := hother 72#64 (by decide) (by decide)
    have hri : cRxIn m2 c = cRxIn m1 c := hother 80#64 (by decide) (by decide)
    have hro : cRxOut m2 c = cRxOut m1 c := hother 88#64 (by decide) (by decide)
    have hwnd : cSndWnd m2 c = cSndWnd m1 c := hother 96#64 (by decide) (by decide)
    have hmss : cMss m2 c = cMss m1 c := hother 104#64 (by decide) (by decide)
    have hfl : cFlags m2 c = cFlags m1 c := hother 136#64 (by decide) (by decide)
    have := hw1.tx_acked_le_sent; have := hw1.tx_sent_le_queued
    have := hw1.tx_window; have := hw1.tx_no_wrap
    unfold unsent at hn1
    exact ⟨by rw [hst]; exact hw1.state_le,
      by rw [hta, hts]; bv_omega,
      by rw [hts, htq]; bv_omega,
      by rw [htq, hta]; exact hw1.tx_window,
      by rw [htq]; exact hw1.tx_no_wrap,
      by rw [hro, hri]; exact hw1.rx_out_le_in,
      by rw [hri, hro]; exact hw1.rx_window,
      by rw [hri]; exact hw1.rx_no_wrap,
      by rw [hmss]; exact hw1.mss_lo,
      by rw [hmss]; exact hw1.mss_hi,
      by rw [hwnd]; exact hw1.wnd_bound,
      by rw [hfl]; exact hw1.fin_acked_sent,
      by rw [hfl]; exact hw1.fin_sent_queued⟩
  rw [show Words.«send-data» = thread (sendDataCode Words.«segment-out» Words.«arm-rexmit») from rfl]
  have hsn := sndNxt_spec c (c :: n :: c :: s) r m up e
  by_cases hrex : rd m2 (c + Words.«c.rexmit».off) 8 = 0#64
  · obtain ⟨m3, e3, har3, hw3⟩ := har m2 e1 hw2
    refine ⟨m3, e3, ?_, hw3⟩
    simp only [sendDataCode]
    have hso' : Words.«segment-out» ⟨n :: rd m (c + 64#64) 8 :: 24#64 :: sndNxt m c :: c :: n :: c :: s, r, m, up, e⟩ =
        .ok ⟨n :: c :: s, r, m1, up, e1⟩ := hso
    have hrex' : rd (wr m1 (c + 64#64) 8 (rd m1 (c + 64#64) 8 + n)) (c + 120#64) 8 = 0#64 := hrex
    have har3' : Words.«arm-rexmit» ⟨c :: c :: s, r, wr m1 (c + 64#64) 8 (rd m1 (c + 64#64) 8 + n), up, e1⟩ =
        .ok ⟨c :: s, r, m3, up, e3⟩ := har3
    generalize Words.«snd-nxt» = SN at hsn ⊢
    generalize Words.«segment-out» = SO at hso' ⊢
    generalize Words.«arm-rexmit» = AR at har3' ⊢
    simp [thread, forth, hsn, hso', hrex', har3']
  · refine ⟨m2, e1, ?_, hw2⟩
    simp only [sendDataCode]
    have hso' : Words.«segment-out» ⟨n :: rd m (c + 64#64) 8 :: 24#64 :: sndNxt m c :: c :: n :: c :: s, r, m, up, e⟩ =
        .ok ⟨n :: c :: s, r, m1, up, e1⟩ := hso
    have hrex' : rd (wr m1 (c + 64#64) 8 (rd m1 (c + 64#64) 8 + n)) (c + 120#64) 8 ≠ 0#64 := hrex
    generalize Words.«snd-nxt» = SN at hsn ⊢
    generalize Words.«segment-out» = SO at hso' ⊢
    generalize Words.«arm-rexmit» = AR
    simp [thread, forth, hsn, hso', hrex', m2, cTxSent]

/-- Abstracted `acked` thread (abstracting `arm-rexmit` and `wake-owner`). -/
noncomputable def ackedCode (AR WO : Sem) : List Ins :=
  [.call Words.«i-ack», .call Prim.fetch, .call Prim.over, .call Words.«snd-una», .call Prim.minus,
   .call Words.«s32», .call Prim.dup, .call Words.«0>», .call Prim.zequal, .zbranch 12,
   .call Words.«2drop», .exit, .call Prim.over, .call Words.«snd-nxt», .lit 2, .call Prim.pick,
   .call Words.«snd-una», .call Prim.minus, .call Words.«s32», .call Prim.over, .call Prim.less,
   .zbranch 24, .call Words.«2drop», .exit, .call Prim.over, .call Words.«in-flight»,
   .call Words.«min», .call Prim.over, .call Words.«c.tx-acked», .call Words.«+!»,
   .call Prim.dup, .call Words.«fin-sent», .call Words.«flag?», .call Words.«i-ack»,
   .call Prim.fetch, .lit 2, .call Prim.pick, .call Words.«snd-nxt», .call Prim.equal,
   .call Prim.and, .zbranch 44, .call Prim.dup, .call Words.«fin-acked», .call Words.«flag+»,
   .call Words.«base-rto», .call Prim.over, .call Words.«c.rto», .call Prim.store,
   .lit 0, .call Prim.over, .call Words.«c.retries», .call Prim.store,
   .call Prim.dup, .call Words.«snd-una», .call Prim.over, .call Words.«snd-nxt», .call Prim.equal,
   .zbranch 63, .lit 0, .call Prim.over, .call Words.«c.rexmit», .call Prim.store,
   .branch 65, .call Prim.dup, .call AR, .call WO, .exit]

private theorem acked_d_le (n ifl : Cell) (hpos : (0#64).slt n = true) (hif : ifl ≤ 8192#64) :
    (if n.slt ifl then n else ifl) ≤ ifl := by bv_decide

theorem ackedCode_eq :
    Words.«acked».code = ackedCode Words.«arm-rexmit» Words.«wake-owner» := rfl

theorem ackedCode_len (AR WO : Sem) : (ackedCode AR WO).length = 67 := rfl

private theorem acked_prefix (AR WO : Sem) (k : Nat) (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hpos : (0#64).slt (s32 (rd m Words.«i-ack».val 8 - sndUna m c)) = true)
    (hlt : (s32 (sndNxt m c - sndUna m c)).slt (s32 (rd m Words.«i-ack».val 8 - sndUna m c)) = false) :
    let n := s32 (rd m Words.«i-ack».val 8 - sndUna m c)
    let d := if n.slt (inFlight m c) then n else inFlight m c
    run (ackedCode AR WO) (k + 26) 0 ⟨c :: s, r, m, up, e⟩ =
      run (ackedCode AR WO) k 30 ⟨c :: s, r, wr m (c + Words.«c.tx-acked».off) 8 (cTxAcked m c + d), up, e⟩ := by
  intro n d
  simp only [ackedCode]
  have hsu := @sndUna_spec
  have hsn := @sndNxt_spec
  have hs32 := @s32_spec
  have hif := @inFlight_spec
  have hmn := @Core.min
  generalize Words.«snd-una» = SU at hsu ⊢
  generalize Words.«snd-nxt» = SN at hsn ⊢
  generalize Words.«s32» = S32 at hs32 ⊢
  generalize Words.«in-flight» = IF at hif ⊢
  generalize Words.«min» = MN at hmn ⊢
  rw [show k + 26 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp [forth, hsu, hsn, hs32, hif, hmn, hpos, hlt, n, d, cTxAcked]

private theorem acked_mid (AR WO : Sem) (k : Nat) (c : Cell) (s r : List Cell) (m1 : Mem) (up : Cell) (e : Nat) :
    let setFA := hasFlag (cFlags m1 c) Words.«fin-sent».val && (rd m1 Words.«i-ack».val 8 == sndNxt m1 c)
    let m2 := if setFA then wr m1 (c + Words.«c.flags».off) 8 (cFlags m1 c ||| Words.«fin-acked».val) else m1
    run (ackedCode AR WO) (k + 14) 30 ⟨c :: s, r, m1, up, e⟩ =
      run (ackedCode AR WO) (if setFA then k else k + 3) 44 ⟨c :: s, r, m2, up, e⟩ := by
  intro setFA m2
  simp only [ackedCode]
  have hsn := @sndNxt_spec
  have hfq := @flagQ_spec
  generalize Words.«snd-nxt» = SN at hsn ⊢
  generalize Words.«flag?» = FQ at hfq ⊢
  cases h1 : hasFlag (cFlags m1 c) Words.«fin-sent».val <;>
    cases h2 : (rd m1 Words.«i-ack».val 8 == sndNxt m1 c)
  · have h1' : hasFlag (cFlags m1 c) 2#64 = false := h1
    have h2' : rd m1 Words.«i-ack».val 8 ≠ sndNxt m1 c := by
      intro h; exact Bool.false_ne_true (h2.symm.trans (beq_iff_eq.mpr h))
    rw [show k + 14 = (k + 3) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [forth, hsn, hfq, h1', h2', setFA, m2, h1, h2, flag]
  · have h1' : hasFlag (cFlags m1 c) 2#64 = false := h1
    have h2' : rd m1 Words.«i-ack».val 8 = sndNxt m1 c := beq_iff_eq.mp h2
    rw [show k + 14 = (k + 3) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [forth, hsn, hfq, h1', h2', setFA, m2, h1, h2, flag]
  · have h1' : hasFlag (cFlags m1 c) 2#64 = true := h1
    have h2' : rd m1 Words.«i-ack».val 8 ≠ sndNxt m1 c := by
      intro h; exact Bool.false_ne_true (h2.symm.trans (beq_iff_eq.mpr h))
    rw [show k + 14 = (k + 3) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [forth, hsn, hfq, h1', h2', setFA, m2, h1, h2, flag]
  · have h1' : hasFlag (rd m1 (c + 136#64) 8) 2#64 = true := h1
    have h2' : rd m1 Words.«i-ack».val 8 = sndNxt m1 c := beq_iff_eq.mp h2
    rw [show k + 14 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [forth, hsn, hfq, h1', h2', setFA, m2, h1, h2, cFlags, flag, BitVec.or_comm]

private theorem acked_suffix_eq (AR WO : Sem) (k : Nat) (c : Cell) (s r : List Cell) (m2 : Mem)
    (up : Cell) (e : Nat)
    (heq : sndUna (wr (wr m2 (c + Words.«c.rto».off) 8 Words.«base-rto».val) (c + Words.«c.retries».off) 8 0#64) c =
           sndNxt (wr (wr m2 (c + Words.«c.rto».off) 8 Words.«base-rto».val) (c + Words.«c.retries».off) 8 0#64) c) :
    let m3 := wr (wr m2 (c + Words.«c.rto».off) 8 Words.«base-rto».val) (c + Words.«c.retries».off) 8 0#64
    let m4 := wr m3 (c + Words.«c.rexmit».off) 8 0#64
    run (ackedCode AR WO) (k + 21) 44 ⟨c :: s, r, m2, up, e⟩ = WO ⟨c :: s, r, m4, up, e⟩ := by
  intro m3 m4
  simp only [ackedCode]
  have hsu := @sndUna_spec
  have hsn := @sndNxt_spec
  generalize Words.«snd-una» = SU at hsu ⊢
  generalize Words.«snd-nxt» = SN at hsn ⊢
  have heq' : sndUna (wr (wr m2 (c + 112#64) 8 1000#64) (c + 128#64) 8 0#64) c =
      sndNxt (wr (wr m2 (c + 112#64) 8 1000#64) (c + 128#64) 8 0#64) c := heq
  rw [show k + 21 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp [run, forth, hsu, hsn, heq', m4, m3]
  cases WO _ <;> rfl

private theorem acked_suffix_ne (AR WO : Sem) (k : Nat) (c : Cell) (s r : List Cell) (m2 m4 : Mem)
    (up : Cell) (e e4 : Nat)
    (hne : sndUna (wr (wr m2 (c + Words.«c.rto».off) 8 Words.«base-rto».val) (c + Words.«c.retries».off) 8 0#64) c ≠
           sndNxt (wr (wr m2 (c + Words.«c.rto».off) 8 Words.«base-rto».val) (c + Words.«c.retries».off) 8 0#64) c)
    (har : AR ⟨c :: c :: s, r, wr (wr m2 (c + Words.«c.rto».off) 8 Words.«base-rto».val) (c + Words.«c.retries».off) 8 0#64, up, e⟩ =
      .ok ⟨c :: s, r, m4, up, e4⟩) :
    run (ackedCode AR WO) (k + 18) 44 ⟨c :: s, r, m2, up, e⟩ = WO ⟨c :: s, r, m4, up, e4⟩ := by
  simp only [ackedCode]
  have hsu := @sndUna_spec
  have hsn := @sndNxt_spec
  generalize Words.«snd-una» = SU at hsu ⊢
  generalize Words.«snd-nxt» = SN at hsn ⊢
  have hne' : sndUna (wr (wr m2 (c + 112#64) 8 1000#64) (c + 128#64) 8 0#64) c ≠
      sndNxt (wr (wr m2 (c + 112#64) 8 1000#64) (c + 128#64) 8 0#64) c := hne
  have har' : AR ⟨c :: c :: s, r, wr (wr m2 (c + 112#64) 8 1000#64) (c + 128#64) 8 0#64, up, e⟩ =
      .ok ⟨c :: s, r, m4, up, e4⟩ := har
  rw [show k + 18 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp [run, forth, hsu, hsn, hne', har']
  cases WO _ <;> rfl

/-- **`acked` preserves `WellFormed`** for any `i-ack` (including 32-bit wrap-around and
out-of-range ACKs), given `arm-rexmit` and `wake-owner` preserve `WellFormed`. -/
theorem acked_wellFormed (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hw : WellFormed m c)
    (har : ∀ (m' : Mem) (e' : Nat), WellFormed m' c →
      ∃ m'' e'', Words.«arm-rexmit» ⟨c :: c :: s, r, m', up, e'⟩ = .ok ⟨c :: s, r, m'', up, e''⟩ ∧
        WellFormed m'' c)
    (hwo : ∀ (m' : Mem) (e' : Nat), WellFormed m' c →
      ∃ m'' e'', Words.«wake-owner» ⟨c :: s, r, m', up, e'⟩ = .ok ⟨s, r, m'', up, e''⟩ ∧
        WellFormed m'' c) :
    ∃ m' e', Words.«acked» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m', up, e'⟩ ∧ WellFormed m' c := by
  rw [show Words.«acked» = thread (ackedCode Words.«arm-rexmit» Words.«wake-owner») from rfl]
  let n := s32 (rd m Words.«i-ack».val 8 - sndUna m c)
  by_cases hpos : (0#64).slt n = false
  · refine ⟨m, e, ?_, hw⟩
    simp only [thread, ackedCode_len, ackedCode]
    have hsu := @sndUna_spec
    have hs32 := @s32_spec
    generalize Words.«snd-una» = SU at hsu ⊢
    generalize Words.«s32» = S32 at hs32 ⊢
    generalize Words.«arm-rexmit» = AR; generalize Words.«wake-owner» = WO
    simp [forth, hsu, hs32, n, hpos]
  · simp only [Bool.not_eq_false] at hpos
    let sentS := s32 (sndNxt m c - sndUna m c)
    by_cases hlt : sentS.slt n = true
    · refine ⟨m, e, ?_, hw⟩
      simp only [thread, ackedCode_len, ackedCode]
      have hsu := @sndUna_spec
      have hsn := @sndNxt_spec
      have hs32 := @s32_spec
      generalize Words.«snd-una» = SU at hsu ⊢
      generalize Words.«snd-nxt» = SN at hsn ⊢
      generalize Words.«s32» = S32 at hs32 ⊢
      generalize Words.«arm-rexmit» = AR; generalize Words.«wake-owner» = WO
      simp [forth, hsu, hsn, hs32, n, sentS, hpos, hlt]
    · simp only [Bool.not_eq_true] at hlt
      let d := if n.slt (inFlight m c) then n else inFlight m c
      let m1 := wr m (c + Words.«c.tx-acked».off) 8 (cTxAcked m c + d)
      have hd_le : d.toNat ≤ (inFlight m c).toNat := by
        have hif : (inFlight m c).toNat ≤ 8192 := wf_inFlight_le hw
        have h1 : d ≤ inFlight m c := acked_d_le n (inFlight m c) hpos (by bv_omega)
        bv_omega
      have hw1 : WellFormed m1 c := by
        have hta : cTxAcked m1 c = cTxAcked m c + d := rd_wr_same _ _ _
        have hother : ∀ o : Cell, 8#64 ≤ o - Words.«c.tx-acked».off → 8#64 ≤ Words.«c.tx-acked».off - o →
            rd m1 (c + o) 8 = rd m (c + o) 8 :=
          fun o h1 h2 => rd_wr_field m c Words.«c.tx-acked».off o _ h1 h2
        have hst : cState m1 c = cState m c := hother 8#64 (by decide) (by decide)
        have hts : cTxSent m1 c = cTxSent m c := hother 64#64 (by decide) (by decide)
        have htq : cTxQueued m1 c = cTxQueued m c := hother 72#64 (by decide) (by decide)
        have hri : cRxIn m1 c = cRxIn m c := hother 80#64 (by decide) (by decide)
        have hro : cRxOut m1 c = cRxOut m c := hother 88#64 (by decide) (by decide)
        have hwnd : cSndWnd m1 c = cSndWnd m c := hother 96#64 (by decide) (by decide)
        have hmss : cMss m1 c = cMss m c := hother 104#64 (by decide) (by decide)
        have hfl : cFlags m1 c = cFlags m c := hother 136#64 (by decide) (by decide)
        have := hw.tx_acked_le_sent; have := hw.tx_sent_le_queued
        have := hw.tx_window; have := hw.tx_no_wrap
        unfold inFlight at hd_le
        exact ⟨by rw [hst]; exact hw.state_le,
          by rw [hta, hts]; bv_omega,
          by rw [hts, htq]; exact hw.tx_sent_le_queued,
          by rw [htq, hta]; bv_omega,
          by rw [htq]; exact hw.tx_no_wrap,
          by rw [hro, hri]; exact hw.rx_out_le_in,
          by rw [hri, hro]; exact hw.rx_window,
          by rw [hri]; exact hw.rx_no_wrap,
          by rw [hmss]; exact hw.mss_lo,
          by rw [hmss]; exact hw.mss_hi,
          by rw [hwnd]; exact hw.wnd_bound,
          by rw [hfl]; exact hw.fin_acked_sent,
          by rw [hfl]; exact hw.fin_sent_queued⟩
      let setFA := hasFlag (cFlags m1 c) Words.«fin-sent».val && (rd m1 Words.«i-ack».val 8 == sndNxt m1 c)
      let m2 := if setFA then wr m1 (c + Words.«c.flags».off) 8 (cFlags m1 c ||| Words.«fin-acked».val) else m1
      have hw2 : WellFormed m2 c := by
        unfold m2
        split
        · rename_i hfa
          have hfs : hasFlag (cFlags m1 c) Words.«fin-sent».val = true := (Bool.and_eq_true _ _ |>.mp hfa).1
          let m2a := wr m1 (c + Words.«c.flags».off) 8 (cFlags m1 c ||| Words.«fin-acked».val)
          change WellFormed m2a c
          have hfl : cFlags m2a c = cFlags m1 c ||| Words.«fin-acked».val := rd_wr_same _ _ _
          have hother : ∀ o : Cell, 8#64 ≤ o - Words.«c.flags».off → 8#64 ≤ Words.«c.flags».off - o →
              rd m2a (c + o) 8 = rd m1 (c + o) 8 :=
            fun o h1 h2 => rd_wr_field m1 c Words.«c.flags».off o _ h1 h2
          exact ⟨by unfold cState; rw [hother Words.«c.state».off (by decide) (by decide)]; exact hw1.state_le,
            by unfold cTxAcked cTxSent; rw [hother Words.«c.tx-acked».off (by decide) (by decide), hother Words.«c.tx-sent».off (by decide) (by decide)]; exact hw1.tx_acked_le_sent,
            by unfold cTxSent cTxQueued; rw [hother Words.«c.tx-sent».off (by decide) (by decide), hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw1.tx_sent_le_queued,
            by unfold cTxQueued cTxAcked; rw [hother Words.«c.tx-queued».off (by decide) (by decide), hother Words.«c.tx-acked».off (by decide) (by decide)]; exact hw1.tx_window,
            by unfold cTxQueued; rw [hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw1.tx_no_wrap,
            by unfold cRxOut cRxIn; rw [hother Words.«c.rx-out».off (by decide) (by decide), hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw1.rx_out_le_in,
            by unfold cRxIn cRxOut; rw [hother Words.«c.rx-in».off (by decide) (by decide), hother Words.«c.rx-out».off (by decide) (by decide)]; exact hw1.rx_window,
            by unfold cRxIn; rw [hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw1.rx_no_wrap,
            by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw1.mss_lo,
            by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw1.mss_hi,
            by unfold cSndWnd; rw [hother Words.«c.snd-wnd».off (by decide) (by decide)]; exact hw1.wnd_bound,
            by intro _; rw [hfl]; unfold hasFlag at hfs ⊢; bv_decide,
            by intro hfs'; rw [hfl] at hfs'; unfold hasFlag at hfs' ⊢
               have hfq := hw1.fin_sent_queued hfs
               unfold hasFlag at hfq; bv_decide⟩
        · exact hw1
      let m3 := wr (wr m2 (c + Words.«c.rto».off) 8 Words.«base-rto».val) (c + Words.«c.retries».off) 8 0#64
      have hw3 : WellFormed m3 c := by
        have hother : ∀ o : Cell, 8#64 ≤ o - Words.«c.rto».off → 8#64 ≤ Words.«c.rto».off - o →
            8#64 ≤ o - Words.«c.retries».off → 8#64 ≤ Words.«c.retries».off - o →
            rd m3 (c + o) 8 = rd m2 (c + o) 8 := by
          intro o h1 h2 h3 h4
          unfold m3
          rw [rd_wr_field _ c Words.«c.retries».off o _ h3 h4, rd_wr_field _ c Words.«c.rto».off o _ h1 h2]
        exact ⟨by unfold cState; rw [hother Words.«c.state».off (by decide) (by decide) (by decide) (by decide)]; exact hw2.state_le,
          by unfold cTxAcked cTxSent; rw [hother Words.«c.tx-acked».off (by decide) (by decide) (by decide) (by decide), hother Words.«c.tx-sent».off (by decide) (by decide) (by decide) (by decide)]; exact hw2.tx_acked_le_sent,
          by unfold cTxSent cTxQueued; rw [hother Words.«c.tx-sent».off (by decide) (by decide) (by decide) (by decide), hother Words.«c.tx-queued».off (by decide) (by decide) (by decide) (by decide)]; exact hw2.tx_sent_le_queued,
          by unfold cTxQueued cTxAcked; rw [hother Words.«c.tx-queued».off (by decide) (by decide) (by decide) (by decide), hother Words.«c.tx-acked».off (by decide) (by decide) (by decide) (by decide)]; exact hw2.tx_window,
          by unfold cTxQueued; rw [hother Words.«c.tx-queued».off (by decide) (by decide) (by decide) (by decide)]; exact hw2.tx_no_wrap,
          by unfold cRxOut cRxIn; rw [hother Words.«c.rx-out».off (by decide) (by decide) (by decide) (by decide), hother Words.«c.rx-in».off (by decide) (by decide) (by decide) (by decide)]; exact hw2.rx_out_le_in,
          by unfold cRxIn cRxOut; rw [hother Words.«c.rx-in».off (by decide) (by decide) (by decide) (by decide), hother Words.«c.rx-out».off (by decide) (by decide) (by decide) (by decide)]; exact hw2.rx_window,
          by unfold cRxIn; rw [hother Words.«c.rx-in».off (by decide) (by decide) (by decide) (by decide)]; exact hw2.rx_no_wrap,
          by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide) (by decide) (by decide)]; exact hw2.mss_lo,
          by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide) (by decide) (by decide)]; exact hw2.mss_hi,
          by unfold cSndWnd; rw [hother Words.«c.snd-wnd».off (by decide) (by decide) (by decide) (by decide)]; exact hw2.wnd_bound,
          by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide) (by decide) (by decide)]; exact hw2.fin_acked_sent,
          by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide) (by decide) (by decide)]; exact hw2.fin_sent_queued⟩
      by_cases heq : sndUna m3 c = sndNxt m3 c
      · let m4 := wr m3 (c + Words.«c.rexmit».off) 8 0#64
        have hw4 : WellFormed m4 c := by
          have hother : ∀ o : Cell, 8#64 ≤ o - Words.«c.rexmit».off → 8#64 ≤ Words.«c.rexmit».off - o →
              rd m4 (c + o) 8 = rd m3 (c + o) 8 :=
            fun o h1 h2 => rd_wr_field m3 c Words.«c.rexmit».off o _ h1 h2
          exact ⟨by unfold cState; rw [hother Words.«c.state».off (by decide) (by decide)]; exact hw3.state_le,
            by unfold cTxAcked cTxSent; rw [hother Words.«c.tx-acked».off (by decide) (by decide), hother Words.«c.tx-sent».off (by decide) (by decide)]; exact hw3.tx_acked_le_sent,
            by unfold cTxSent cTxQueued; rw [hother Words.«c.tx-sent».off (by decide) (by decide), hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw3.tx_sent_le_queued,
            by unfold cTxQueued cTxAcked; rw [hother Words.«c.tx-queued».off (by decide) (by decide), hother Words.«c.tx-acked».off (by decide) (by decide)]; exact hw3.tx_window,
            by unfold cTxQueued; rw [hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw3.tx_no_wrap,
            by unfold cRxOut cRxIn; rw [hother Words.«c.rx-out».off (by decide) (by decide), hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw3.rx_out_le_in,
            by unfold cRxIn cRxOut; rw [hother Words.«c.rx-in».off (by decide) (by decide), hother Words.«c.rx-out».off (by decide) (by decide)]; exact hw3.rx_window,
            by unfold cRxIn; rw [hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw3.rx_no_wrap,
            by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw3.mss_lo,
            by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw3.mss_hi,
            by unfold cSndWnd; rw [hother Words.«c.snd-wnd».off (by decide) (by decide)]; exact hw3.wnd_bound,
            by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide)]; exact hw3.fin_acked_sent,
            by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide)]; exact hw3.fin_sent_queued⟩
        obtain ⟨m5, e5, hwo5, hw5⟩ := hwo m4 e hw4
        refine ⟨m5, e5, ?_, hw5⟩
        rw [thread, ackedCode_len,
          acked_prefix Words.«arm-rexmit» Words.«wake-owner» 41 c s r m up e hpos hlt,
          acked_mid Words.«arm-rexmit» Words.«wake-owner» 27 c s r m1 up e]
        have hfuel : (if setFA then 27 else 27 + 3) = (if setFA then 6 else 9) + 21 := by
          cases setFA <;> rfl
        rw [hfuel, acked_suffix_eq Words.«arm-rexmit» Words.«wake-owner» (if setFA then 6 else 9) c s r m2 up e heq]
        exact hwo5
      · obtain ⟨m4, e4, har4, hw4⟩ := har m3 e hw3
        obtain ⟨m5, e5, hwo5, hw5⟩ := hwo m4 e4 hw4
        refine ⟨m5, e5, ?_, hw5⟩
        rw [thread, ackedCode_len,
          acked_prefix Words.«arm-rexmit» Words.«wake-owner» 41 c s r m up e hpos hlt,
          acked_mid Words.«arm-rexmit» Words.«wake-owner» 27 c s r m1 up e]
        have hfuel : (if setFA then 27 else 27 + 3) = (if setFA then 9 else 12) + 18 := by
          cases setFA <;> rfl
        rw [hfuel, acked_suffix_ne Words.«arm-rexmit» Words.«wake-owner» (if setFA then 9 else 12) c s r m2 m4 up e e4 heq har4]
        exact hwo5

/-- **`unsend-fin` preserves `WellFormed`** when `fin-acked` is clear (as guaranteed by
`retransmit`'s `fin-sent flag? over fin-acked flag? 0= and` guard). -/
theorem unsend_fin_wellFormed (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hw : WellFormed m c) (hno_fa : hasFlag (cFlags m c) Words.«fin-acked».val = false) :
    ∃ m', Words.«unsend-fin» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m', up, e⟩ ∧ WellFormed m' c := by
  let m1 := wr m (c + Words.«c.flags».off) 8 (cFlags m c &&& ~~~Words.«fin-sent».val)
  let st' : Cell := if cState m1 c = Words.«fin-wait-1».val then Words.«established».val else Words.«close-wait».val
  let m2 := wr m1 (c + Words.«c.state».off) 8 st'
  refine ⟨m2, ?_, ?_⟩
  · unfold m2 st' m1 cState cFlags
    forth_auto
  · have hst : cState m2 c = st' := rd_wr_same _ _ _
    have hfl : cFlags m2 c = cFlags m c &&& ~~~Words.«fin-sent».val := by
      unfold cFlags m2
      rw [rd_wr_field m1 c Words.«c.state».off Words.«c.flags».off _ (by decide) (by decide)]
      exact rd_wr_same _ _ _
    have hother : ∀ o : Cell, 8#64 ≤ o - Words.«c.state».off → 8#64 ≤ Words.«c.state».off - o →
        8#64 ≤ o - Words.«c.flags».off → 8#64 ≤ Words.«c.flags».off - o →
        rd m2 (c + o) 8 = rd m (c + o) 8 := by
      intro o h1 h2 h3 h4
      unfold m2 m1
      rw [rd_wr_field _ c Words.«c.state».off o _ h1 h2, rd_wr_field _ c Words.«c.flags».off o _ h3 h4]
    exact ⟨by rw [hst]; unfold st'; split <;> decide,
      by unfold cTxAcked cTxSent; rw [hother Words.«c.tx-acked».off (by decide) (by decide) (by decide) (by decide), hother Words.«c.tx-sent».off (by decide) (by decide) (by decide) (by decide)]; exact hw.tx_acked_le_sent,
      by unfold cTxSent cTxQueued; rw [hother Words.«c.tx-sent».off (by decide) (by decide) (by decide) (by decide), hother Words.«c.tx-queued».off (by decide) (by decide) (by decide) (by decide)]; exact hw.tx_sent_le_queued,
      by unfold cTxQueued cTxAcked; rw [hother Words.«c.tx-queued».off (by decide) (by decide) (by decide) (by decide), hother Words.«c.tx-acked».off (by decide) (by decide) (by decide) (by decide)]; exact hw.tx_window,
      by unfold cTxQueued; rw [hother Words.«c.tx-queued».off (by decide) (by decide) (by decide) (by decide)]; exact hw.tx_no_wrap,
      by unfold cRxOut cRxIn; rw [hother Words.«c.rx-out».off (by decide) (by decide) (by decide) (by decide), hother Words.«c.rx-in».off (by decide) (by decide) (by decide) (by decide)]; exact hw.rx_out_le_in,
      by unfold cRxIn cRxOut; rw [hother Words.«c.rx-in».off (by decide) (by decide) (by decide) (by decide), hother Words.«c.rx-out».off (by decide) (by decide) (by decide) (by decide)]; exact hw.rx_window,
      by unfold cRxIn; rw [hother Words.«c.rx-in».off (by decide) (by decide) (by decide) (by decide)]; exact hw.rx_no_wrap,
      by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide) (by decide) (by decide)]; exact hw.mss_lo,
      by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide) (by decide) (by decide)]; exact hw.mss_hi,
      by unfold cSndWnd; rw [hother Words.«c.snd-wnd».off (by decide) (by decide) (by decide) (by decide)]; exact hw.wnd_bound,
      by intro hfa; rw [hfl] at hfa; unfold hasFlag at hfa hno_fa; bv_decide,
      by intro hfs; rw [hfl] at hfs; unfold hasFlag at hfs; bv_decide⟩

/-- Setting `ack-now` (bit 32) on `c.flags` preserves `WellFormed`. -/
theorem wellFormed_ack_now {m : Mem} {c : Cell} (hw : WellFormed m c) :
    WellFormed (wr m (c + Words.«c.flags».off) 8 (cFlags m c ||| Words.«ack-now».val)) c := by
  have hfl : cFlags (wr m (c + Words.«c.flags».off) 8 (cFlags m c ||| Words.«ack-now».val)) c =
      cFlags m c ||| Words.«ack-now».val := rd_wr_same _ _ _
  have hother : ∀ o : Cell, 8#64 ≤ o - Words.«c.flags».off → 8#64 ≤ Words.«c.flags».off - o →
      rd (wr m (c + Words.«c.flags».off) 8 (cFlags m c ||| Words.«ack-now».val)) (c + o) 8 = rd m (c + o) 8 :=
    fun o h1 h2 => rd_wr_field m c Words.«c.flags».off o _ h1 h2
  exact ⟨by unfold cState; rw [hother Words.«c.state».off (by decide) (by decide)]; exact hw.state_le,
    by unfold cTxAcked cTxSent; rw [hother Words.«c.tx-acked».off (by decide) (by decide), hother Words.«c.tx-sent».off (by decide) (by decide)]; exact hw.tx_acked_le_sent,
    by unfold cTxSent cTxQueued; rw [hother Words.«c.tx-sent».off (by decide) (by decide), hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw.tx_sent_le_queued,
    by unfold cTxQueued cTxAcked; rw [hother Words.«c.tx-queued».off (by decide) (by decide), hother Words.«c.tx-acked».off (by decide) (by decide)]; exact hw.tx_window,
    by unfold cTxQueued; rw [hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw.tx_no_wrap,
    by unfold cRxOut cRxIn; rw [hother Words.«c.rx-out».off (by decide) (by decide), hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw.rx_out_le_in,
    by unfold cRxIn cRxOut; rw [hother Words.«c.rx-in».off (by decide) (by decide), hother Words.«c.rx-out».off (by decide) (by decide)]; exact hw.rx_window,
    by unfold cRxIn; rw [hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw.rx_no_wrap,
    by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw.mss_lo,
    by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw.mss_hi,
    by unfold cSndWnd; rw [hother Words.«c.snd-wnd».off (by decide) (by decide)]; exact hw.wnd_bound,
    by intro hfa; rw [hfl] at hfa
       have hfa0 : hasFlag (cFlags m c) Words.«fin-acked».val = true := by unfold hasFlag at hfa ⊢; bv_decide
       have hfs0 := hw.fin_acked_sent hfa0
       rw [hfl]; unfold hasFlag at hfs0 ⊢; bv_decide,
    by intro hfs; rw [hfl] at hfs
       have hfs0 : hasFlag (cFlags m c) Words.«fin-sent».val = true := by unfold hasFlag at hfs ⊢; bv_decide
       have hfq0 := hw.fin_sent_queued hfs0
       rw [hfl]; unfold hasFlag at hfq0 ⊢; bv_decide⟩

/-- No byte in a connection's 200-byte header lies inside `InRxRing c` (`[c + 200, c + 4296)`). -/
theorem header_not_inRxRing (c o : Cell) (i : Nat) (ho : o.toNat + 8 ≤ 200) (hi : i < 8) :
    ¬ InRxRing c (c + o + BitVec.ofNat 64 i) := by
  unfold InRxRing
  have hi' : (BitVec.ofNat 64 i).toNat = i := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  bv_omega

/-- Therefore `data-in`'s receive-ring copy loop (`ConnPool.data_in_loop_writes`)
preserves every header cell and `WellFormed`. -/
theorem wellFormed_after_rx_ring_writes {m m' : Mem} {c : Cell} (hw : WellFormed m c)
    (hkeep : ∀ x, ¬ InRxRing c x → m' x = m x) :
    WellFormed m' c := by
  apply wellFormed_of_header_eq hw
  intro o ho
  exact rd_congr m' m 8 (c + o) fun i hi => hkeep _ (header_not_inRxRing c o i ho hi)

/-- Advancing `c.rx-in` by `n ≤ rxRoom m c` (as `data-in` does after its copy loop)
preserves `WellFormed`, provided the 64-bit byte counter does not reach `2^63`. -/
theorem wellFormed_rx_in_add {m : Mem} {c n : Cell} (hw : WellFormed m c)
    (hn : n.toNat ≤ (rxRoom m c).toNat)
    (hwrap : (cRxIn m c).toNat + n.toNat + 4096 < 2^63) :
    WellFormed (wr m (c + Words.«c.rx-in».off) 8 (cRxIn m c + n)) c := by
  have hri : cRxIn (wr m (c + Words.«c.rx-in».off) 8 (cRxIn m c + n)) c = cRxIn m c + n := rd_wr_same _ _ _
  have hother : ∀ o : Cell, 8#64 ≤ o - Words.«c.rx-in».off → 8#64 ≤ Words.«c.rx-in».off - o →
      rd (wr m (c + Words.«c.rx-in».off) 8 (cRxIn m c + n)) (c + o) 8 = rd m (c + o) 8 :=
    fun o h1 h2 => rd_wr_field m c Words.«c.rx-in».off o _ h1 h2
  have hro : cRxOut (wr m (c + Words.«c.rx-in».off) 8 (cRxIn m c + n)) c = cRxOut m c :=
    hother Words.«c.rx-out».off (by decide) (by decide)
  have := hw.rx_out_le_in; have := hw.rx_window; have := hw.rx_no_wrap
  unfold rxRoom rxUnread at hn
  exact ⟨by unfold cState; rw [hother Words.«c.state».off (by decide) (by decide)]; exact hw.state_le,
    by unfold cTxAcked cTxSent; rw [hother Words.«c.tx-acked».off (by decide) (by decide), hother Words.«c.tx-sent».off (by decide) (by decide)]; exact hw.tx_acked_le_sent,
    by unfold cTxSent cTxQueued; rw [hother Words.«c.tx-sent».off (by decide) (by decide), hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw.tx_sent_le_queued,
    by unfold cTxQueued cTxAcked; rw [hother Words.«c.tx-queued».off (by decide) (by decide), hother Words.«c.tx-acked».off (by decide) (by decide)]; exact hw.tx_window,
    by unfold cTxQueued; rw [hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw.tx_no_wrap,
    by rw [hro, hri]; bv_omega,
    by rw [hro, hri]; bv_omega,
    by rw [hri]; bv_omega,
    by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw.mss_lo,
    by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw.mss_hi,
    by unfold cSndWnd; rw [hother Words.«c.snd-wnd».off (by decide) (by decide)]; exact hw.wnd_bound,
    by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide)]; exact hw.fin_acked_sent,
    by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide)]; exact hw.fin_sent_queued⟩

/-- Resetting `c.tx-sent := c.tx-acked` (as `retransmit` does for go-back-N)
and probing a zero window (`0 → 1`) both preserve `WellFormed`. -/
theorem wellFormed_retransmit_reset {m : Mem} {c : Cell} (hw : WellFormed m c) :
    let m1 := if cSndWnd m c = 0#64 then wr m (c + Words.«c.snd-wnd».off) 8 1#64 else m
    WellFormed (wr m1 (c + Words.«c.tx-sent».off) 8 (cTxAcked m1 c)) c := by
  intro m1
  have hw1 : WellFormed m1 c := by
    unfold m1
    split
    · have hwnd : cSndWnd (wr m (c + Words.«c.snd-wnd».off) 8 1#64) c = 1#64 := rd_wr_same _ _ _
      have hother : ∀ o : Cell, 8#64 ≤ o - Words.«c.snd-wnd».off → 8#64 ≤ Words.«c.snd-wnd».off - o →
          rd (wr m (c + Words.«c.snd-wnd».off) 8 1#64) (c + o) 8 = rd m (c + o) 8 :=
        fun o h1 h2 => rd_wr_field m c Words.«c.snd-wnd».off o _ h1 h2
      exact ⟨by unfold cState; rw [hother Words.«c.state».off (by decide) (by decide)]; exact hw.state_le,
        by unfold cTxAcked cTxSent; rw [hother Words.«c.tx-acked».off (by decide) (by decide), hother Words.«c.tx-sent».off (by decide) (by decide)]; exact hw.tx_acked_le_sent,
        by unfold cTxSent cTxQueued; rw [hother Words.«c.tx-sent».off (by decide) (by decide), hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw.tx_sent_le_queued,
        by unfold cTxQueued cTxAcked; rw [hother Words.«c.tx-queued».off (by decide) (by decide), hother Words.«c.tx-acked».off (by decide) (by decide)]; exact hw.tx_window,
        by unfold cTxQueued; rw [hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw.tx_no_wrap,
        by unfold cRxOut cRxIn; rw [hother Words.«c.rx-out».off (by decide) (by decide), hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw.rx_out_le_in,
        by unfold cRxIn cRxOut; rw [hother Words.«c.rx-in».off (by decide) (by decide), hother Words.«c.rx-out».off (by decide) (by decide)]; exact hw.rx_window,
        by unfold cRxIn; rw [hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw.rx_no_wrap,
        by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw.mss_lo,
        by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw.mss_hi,
        by rw [hwnd]; decide,
        by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide)]; exact hw.fin_acked_sent,
        by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide)]; exact hw.fin_sent_queued⟩
    · exact hw
  let m2 := wr m1 (c + Words.«c.tx-sent».off) 8 (cTxAcked m1 c)
  change WellFormed m2 c
  have hts : cTxSent m2 c = cTxAcked m1 c := rd_wr_same _ _ _
  have hother : ∀ o : Cell, 8#64 ≤ o - Words.«c.tx-sent».off → 8#64 ≤ Words.«c.tx-sent».off - o →
      rd m2 (c + o) 8 = rd m1 (c + o) 8 :=
    fun o h1 h2 => rd_wr_field m1 c Words.«c.tx-sent».off o _ h1 h2
  have hta : cTxAcked m2 c = cTxAcked m1 c := hother 56#64 (by decide) (by decide)
  have htq : cTxQueued m2 c = cTxQueued m1 c := hother 72#64 (by decide) (by decide)
  exact ⟨by unfold cState; rw [hother Words.«c.state».off (by decide) (by decide)]; exact hw1.state_le,
    by rw [hta, hts]; exact Nat.le_refl _,
    by rw [hts, htq]; exact Nat.le_trans hw1.tx_acked_le_sent hw1.tx_sent_le_queued,
    by rw [htq, hta]; exact hw1.tx_window,
    by rw [htq]; exact hw1.tx_no_wrap,
    by unfold cRxOut cRxIn; rw [hother Words.«c.rx-out».off (by decide) (by decide), hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw1.rx_out_le_in,
    by unfold cRxIn cRxOut; rw [hother Words.«c.rx-in».off (by decide) (by decide), hother Words.«c.rx-out».off (by decide) (by decide)]; exact hw1.rx_window,
    by unfold cRxIn; rw [hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw1.rx_no_wrap,
    by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw1.mss_lo,
    by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw1.mss_hi,
    by unfold cSndWnd; rw [hother Words.«c.snd-wnd».off (by decide) (by decide)]; exact hw1.wnd_bound,
    by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide)]; exact hw1.fin_acked_sent,
    by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide)]; exact hw1.fin_sent_queued⟩

/-! ## 5. RFC 5961 / RFC 793 off-path non-interference on `Words.«segment-in»` -/

/-- Exact specification of `Words.«acceptable?»` (RFC 793 §3.3). -/
def isAcceptable (m : Mem) (c : Cell) : Bool :=
  let d := s32 (rd m Words.«i-seq».val 8 - rcvNxt m c)
  if d == 0#64 then true
  else if d.slt 0#64 then (0#64).slt (d + rd m Words.«i-len».val 8)
  else d.slt (rxRoom m c)

private theorem sshiftRight63_eq_zero_iff (x : Cell) :
    (BitVec.sshiftRight x 63 = 0#64) ↔ x.slt 0#64 = false := by bv_decide

theorem acceptable_spec (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«acceptable?» ⟨c :: s, r, m, up, e⟩ = .ok ⟨flag (isAcceptable m c) :: s, r, m, up, e⟩ := by
  unfold isAcceptable
  rw [show Words.«acceptable?» = thread Words.«acceptable?».code from rfl]
  simp only [Words.«acceptable?».code]
  have hrn := @rcvNxt_spec
  have hs32 := @s32_spec
  have hrr := @rxRoom_spec
  generalize Words.«rcv-nxt» = RN at hrn ⊢
  generalize Words.«s32» = S32 at hs32 ⊢
  generalize Words.«rx-room» = RR at hrr ⊢
  by_cases h0 : s32 (rd m Words.«i-seq».val 8 - rcvNxt m c) = 0#64
  · simp [thread, forth, hrn, hs32, hrr, h0, flag]
  · by_cases hlt : (s32 (rd m Words.«i-seq».val 8 - rcvNxt m c)).slt 0#64 = true
    · simp [thread, forth, hrn, hs32, hrr, h0, hlt, sshiftRight63_eq_zero_iff, beq_iff_eq, flag]
    · simp only [Bool.not_eq_true] at hlt
      simp [thread, forth, hrn, hs32, hrr, h0, hlt, sshiftRight63_eq_zero_iff, beq_iff_eq, flag]

/-- Exact specification of `Words.«ack-ok?»` (RFC 5961 §5.2):
`-65535 ≤ s32 (i-ack - snd-una) ≤ s32 (snd-nxt - snd-una)`. -/
def isAckOk (m : Mem) (c : Cell) : Bool :=
  let sent := s32 (sndNxt m c - sndUna m c)
  let n := s32 (rd m Words.«i-ack».val 8 - sndUna m c)
  !(sent.slt n) && !(n.slt (-65535#64))

theorem ack_ok_spec (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«ack-ok?» ⟨c :: s, r, m, up, e⟩ = .ok ⟨flag (isAckOk m c) :: s, r, m, up, e⟩ := by
  unfold isAckOk
  have h1 : (18446744073709486081#64 : Cell) = -65535#64 := by decide
  rw [show Words.«ack-ok?» = thread Words.«ack-ok?».code from rfl]
  simp only [Words.«ack-ok?».code]
  have hsn := @sndNxt_spec
  have hsu := @sndUna_spec
  have hs32 := @s32_spec
  generalize Words.«snd-nxt» = SN at hsn ⊢
  generalize Words.«snd-una» = SU at hsu ⊢
  generalize Words.«s32» = S32 at hs32 ⊢
  simp [thread, forth, hsn, hsu, hs32, h1]
  congr 2; bv_decide

/-- Abstracted `rst-in` thread (abstracting `release-conn` and `challenge`). -/
noncomputable def rstInCode (RC CH : Sem) : List Ins :=
  [.call Words.«i-seq», .call Prim.fetch, .call Prim.over, .call Words.«rcv-nxt», .call Prim.equal,
   .zbranch 8, .call RC, .exit,
   .call Words.«i-seq», .call Prim.fetch, .call Prim.over, .call Words.«rcv-nxt», .call Prim.minus,
   .lit 4294967295, .call Prim.and, .call Prim.over, .call Words.«rx-room», .call Prim.uless,
   .zbranch 21, .call CH, .branch 22, .call Prim.drop, .exit]

theorem rstInCode_eq : Words.«rst-in».code = rstInCode Words.«release-conn» Words.«challenge» := rfl

/-- **RFC 5961 §3.2 (RST outside window):** if `i-seq ≠ rcv-nxt` and
`(i-seq - rcv-nxt) mod 2^32 ≥ rx-room`, `rst-in` drops silently with zero writes. -/
theorem rst_in_drop (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hne : rd m Words.«i-seq».val 8 ≠ rcvNxt m c)
    (hout : ((rd m Words.«i-seq».val 8 - rcvNxt m c) &&& 4294967295#64).ult (rxRoom m c) = false) :
    Words.«rst-in» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
  rw [show Words.«rst-in» = thread (rstInCode Words.«release-conn» Words.«challenge») from rfl]
  simp only [rstInCode]
  have hrn := @rcvNxt_spec
  have hrr := @rxRoom_spec
  generalize Words.«rcv-nxt» = RN at hrn ⊢
  generalize Words.«rx-room» = RR at hrr ⊢
  generalize Words.«release-conn» = RC; generalize Words.«challenge» = CH
  simp [thread, forth, hrn, hrr, hne, hout]

/-- **RFC 5961 §3.2 (RST inside window, not exact):** if `i-seq ≠ rcv-nxt` and
`(i-seq - rcv-nxt) mod 2^32 < rx-room`, `rst-in` calls `challenge` and never `release-conn`. -/
theorem rst_in_challenge (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hne : rd m Words.«i-seq».val 8 ≠ rcvNxt m c)
    (hin : ((rd m Words.«i-seq».val 8 - rcvNxt m c) &&& 4294967295#64).ult (rxRoom m c) = true) :
    Words.«rst-in» ⟨c :: s, r, m, up, e⟩ = Words.«challenge» ⟨c :: s, r, m, up, e⟩ := by
  rw [show Words.«rst-in» = thread (rstInCode Words.«release-conn» Words.«challenge») from rfl]
  simp only [rstInCode]
  have hrn := @rcvNxt_spec
  have hrr := @rxRoom_spec
  generalize Words.«rcv-nxt» = RN at hrn ⊢
  generalize Words.«rx-room» = RR at hrr ⊢
  generalize Words.«release-conn» = RC; generalize Words.«challenge» = CH
  simp [thread, forth, hrn, hrr, hne, hin]
  cases CH _ <;> rfl

/-- **RFC 793 SND.WL1 / SND.WL2 (defect 32):** `window-in` is an exact no-op
(leaves `c.snd-wnd`, `c.wl1`, `c.wl2` and all memory untouched) whenever
`s32 (i-ack - snd-una) < 0`, or `s32 (i-seq - c.wl1) < 0`, or
(`s32 (i-seq - c.wl1) = 0` and `s32 (i-ack - c.wl2) < 0`). -/
theorem window_in_rejects_old (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hold : (s32 (rd m Words.«i-ack».val 8 - sndUna m c)).slt 0#64 = true ∨
            (s32 (rd m Words.«i-seq».val 8 - cWl1 m c)).slt 0#64 = true ∨
            (s32 (rd m Words.«i-seq».val 8 - cWl1 m c) = 0#64 ∧
             (s32 (rd m Words.«i-ack».val 8 - cWl2 m c)).slt 0#64 = true)) :
    Words.«window-in» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
  rw [show Words.«window-in» = thread Words.«window-in».code from rfl]
  simp only [Words.«window-in».code]
  have hsu := @sndUna_spec
  have hs32 := @s32_spec
  have hqz := @Core.qdup_zero
  have hqnz := @Core.qdup_nonzero
  generalize Words.«snd-una» = SU at hsu ⊢
  generalize Words.«s32» = S32 at hs32 ⊢
  generalize Words.«?dup» = QD at hqz hqnz ⊢
  simp only [cWl1, cWl2] at hold
  rcases hold with h1 | h2 | ⟨h3a, h3b⟩
  · simp [thread, forth, hsu, hs32, sshiftRight63_eq_zero_iff, h1]
  · by_cases h1 : (s32 (rd m Words.«i-ack».val 8 - sndUna m c)).slt 0#64 = true
    · simp [thread, forth, hsu, hs32, sshiftRight63_eq_zero_iff, h1]
    · simp only [Bool.not_eq_true] at h1
      have h2' : (s32 (rd m Words.«i-seq».val 8 - rd m (c + 176#64) 8)).slt 0#64 = true := h2
      have hne : s32 (rd m Words.«i-seq».val 8 - rd m (c + 176#64) 8) ≠ 0#64 := by
        intro he; rw [he] at h2'; simp at h2'
      simp [thread, forth, hsu, hs32, hqnz _ _ _ _ _ _ hne, sshiftRight63_eq_zero_iff, h1, hne, h2']
  · by_cases h1 : (s32 (rd m Words.«i-ack».val 8 - sndUna m c)).slt 0#64 = true
    · simp [thread, forth, hsu, hs32, sshiftRight63_eq_zero_iff, h1]
    · simp only [Bool.not_eq_true] at h1
      have h3a' : s32 (rd m Words.«i-seq».val 8 - rd m (c + 176#64) 8) = 0#64 := h3a
      have h3b' : (s32 (rd m Words.«i-ack».val 8 - rd m (c + 184#64) 8)).slt 0#64 = true := h3b
      have hqz' : QD ⟨0#64 :: c :: s, r, m, up, e⟩ = .ok ⟨0#64 :: c :: s, r, m, up, e⟩ := hqz (c :: s) r m up e
      simp [thread, forth, hsu, hs32, hqz', sshiftRight63_eq_zero_iff, h1, h3a', h3b']

/-- Abstracted `segment-in` thread (abstracting the side-effecting callees). -/
noncomputable def segmentInCode (RI CO CH LO ENQ WI AK FAI DI FI TO : Sem) : List Ins :=
  [.call Prim.tor, .call Words.«f-rst», .call Words.«i-flag?», .zbranch 7, .call Prim.rfrom, .call RI, .exit,
   .call Words.«f-syn», .call Words.«i-flag?», .zbranch 30, .call Prim.rfetch, .call Words.«c.state», .call Prim.fetch,
   .call Words.«syn-received», .call Prim.equal, .zbranch 27, .call Prim.rfetch, .call Prim.dup,
   .call Words.«c.iss», .call Prim.fetch, .call Words.«f-syn», .call Words.«f-ack», .call Prim.or, .call CO,
   .call Prim.rfrom, .call Prim.drop, .exit, .call Prim.rfrom, .call CH, .exit,
   .call Prim.rfetch, .call Words.«acceptable?», .call Prim.zequal, .zbranch 37, .call Prim.rfrom,
   .call CH, .exit, .call Prim.rfetch, .call Words.«c.state», .call Prim.fetch, .call Words.«syn-received»,
   .call Prim.equal, .zbranch 86, .call Words.«f-ack», .call Words.«i-flag?», .call Prim.zequal,
   .call Words.«i-ack», .call Prim.fetch, .call Prim.rfetch, .call Words.«c.iss», .call Prim.fetch,
   .call Words.«1+», .lit 4294967295, .call Prim.and, .call Words.«<>», .call Prim.or, .zbranch 60,
   .call Prim.rfrom, .call Prim.drop, .exit, .call Words.«established», .call Prim.rfetch,
   .call Words.«c.state», .call Prim.store, .lit 0, .call Prim.rfetch, .call Words.«c.rexmit», .call Prim.store,
   .call Words.«base-rto», .call Prim.rfetch, .call Words.«c.rto», .call Prim.store, .lit 0, .call Prim.rfetch,
   .call Words.«c.retries», .call Prim.store, .call Prim.rfetch, .call Prim.dup, .call Words.«c.lport»,
   .call Prim.fetch, .call LO, .call Words.«?dup», .zbranch 85, .call ENQ, .branch 86, .call Prim.drop,
   .call Words.«f-ack», .call Words.«i-flag?», .call Prim.zequal, .zbranch 93, .call Prim.rfrom, .call Prim.drop,
   .exit, .call Prim.rfetch, .call Words.«ack-ok?», .call Prim.zequal, .zbranch 100, .call Prim.rfrom,
   .call CH, .exit, .call Prim.rfetch, .call WI, .call Prim.rfetch, .call AK, .call Prim.rfetch,
   .call FAI, .call Prim.rfetch, .call Words.«c.state», .call Prim.fetch, .call Words.«closed», .call Prim.equal,
   .zbranch 115, .call Prim.rfrom, .call Prim.drop, .exit, .call Prim.rfetch, .call Words.«receiving?»,
   .zbranch 120, .call Prim.rfetch, .call DI, .call Prim.rfetch, .call FI, .call Prim.rfetch,
   .call Words.«c.state», .call Prim.fetch, .call Words.«closed», .call Prim.equal, .zbranch 131,
   .call Prim.rfrom, .call Prim.drop, .exit, .call Prim.rfrom, .call TO, .exit]

theorem segmentInCode_eq :
    Words.«segment-in».code = segmentInCode Words.«rst-in» Words.«control-out» Words.«challenge»
      Words.«listener-of» Words.«enqueue» Words.«window-in» Words.«acked» Words.«fin-acked-in»
      Words.«data-in» Words.«fin-in» Words.«tcp-output» := rfl

theorem segmentInCode_len (RI CO CH LO ENQ WI AK FAI DI FI TO : Sem) :
    (segmentInCode RI CO CH LO ENQ WI AK FAI DI FI TO).length = 134 := rfl

set_option maxHeartbeats 4000000 in
/-- **Off-path forged RST (outside window):** `segment-in` is an exact no-op (zero memory writes). -/
theorem segment_in_forged_rst_drop (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hrst : hasFlag (rd m Words.«i-flags».val 8) Words.«f-rst».val = true)
    (hne : rd m Words.«i-seq».val 8 ≠ rcvNxt m c)
    (hout : ((rd m Words.«i-seq».val 8 - rcvNxt m c) &&& 4294967295#64).ult (rxRoom m c) = false) :
    Words.«segment-in» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
  rw [show Words.«segment-in» = thread (segmentInCode Words.«rst-in» Words.«control-out» Words.«challenge»
    Words.«listener-of» Words.«enqueue» Words.«window-in» Words.«acked» Words.«fin-acked-in»
    Words.«data-in» Words.«fin-in» Words.«tcp-output») from rfl]
  simp only [thread, segmentInCode_len, segmentInCode]
  have hri := rst_in_drop c s r m up e hne hout
  have hif := @iFlagQ_spec
  generalize Words.«i-flag?» = IFQ at hif ⊢
  generalize Words.«rst-in» = RI at hri ⊢
  generalize Words.«control-out» = CO; generalize Words.«challenge» = CH
  generalize Words.«listener-of» = LO; generalize Words.«enqueue» = ENQ
  generalize Words.«window-in» = WI; generalize Words.«acked» = AK
  generalize Words.«fin-acked-in» = FAI; generalize Words.«data-in» = DI
  generalize Words.«fin-in» = FI; generalize Words.«tcp-output» = TO
  have hrst' : hasFlag (rd m Words.«i-flags».val 8) 4#64 = true := hrst
  simp [forth, hif, hrst', flag, hri]

set_option maxHeartbeats 4000000 in
/-- **Off-path forged RST (in window, not exact):** `segment-in` reduces to `challenge`
(never calls `release-conn`). -/
theorem segment_in_forged_rst_challenge (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hrst : hasFlag (rd m Words.«i-flags».val 8) Words.«f-rst».val = true)
    (hne : rd m Words.«i-seq».val 8 ≠ rcvNxt m c)
    (hin : ((rd m Words.«i-seq».val 8 - rcvNxt m c) &&& 4294967295#64).ult (rxRoom m c) = true) :
    Words.«segment-in» ⟨c :: s, r, m, up, e⟩ = Words.«challenge» ⟨c :: s, r, m, up, e⟩ := by
  rw [show Words.«segment-in» = thread (segmentInCode Words.«rst-in» Words.«control-out» Words.«challenge»
    Words.«listener-of» Words.«enqueue» Words.«window-in» Words.«acked» Words.«fin-acked-in»
    Words.«data-in» Words.«fin-in» Words.«tcp-output») from rfl]
  simp only [thread, segmentInCode_len, segmentInCode]
  have hri := rst_in_challenge c s r m up e hne hin
  have hif := @iFlagQ_spec
  generalize Words.«i-flag?» = IFQ at hif ⊢
  generalize Words.«rst-in» = RI at hri ⊢
  generalize Words.«control-out» = CO; generalize Words.«challenge» = CH at hri ⊢
  generalize Words.«listener-of» = LO; generalize Words.«enqueue» = ENQ
  generalize Words.«window-in» = WI; generalize Words.«acked» = AK
  generalize Words.«fin-acked-in» = FAI; generalize Words.«data-in» = DI
  generalize Words.«fin-in» = FI; generalize Words.«tcp-output» = TO
  have hrst' : hasFlag (rd m Words.«i-flags».val 8) 4#64 = true := hrst
  simp [forth, hif, hrst', flag, hri]
  cases CH _ <;> rfl

set_option maxHeartbeats 4000000 in
/-- **Off-path forged SYN (RFC 5961 §4.2):** a non-RST SYN on any connection not in
`syn-received` reduces directly to `challenge` (never resets or alters state). -/
theorem segment_in_forged_syn_challenge (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hrst : hasFlag (rd m Words.«i-flags».val 8) Words.«f-rst».val = false)
    (hsyn : hasFlag (rd m Words.«i-flags».val 8) Words.«f-syn».val = true)
    (hnsyn : cState m c ≠ Words.«syn-received».val) :
    Words.«segment-in» ⟨c :: s, r, m, up, e⟩ = Words.«challenge» ⟨c :: s, r, m, up, e⟩ := by
  rw [show Words.«segment-in» = thread (segmentInCode Words.«rst-in» Words.«control-out» Words.«challenge»
    Words.«listener-of» Words.«enqueue» Words.«window-in» Words.«acked» Words.«fin-acked-in»
    Words.«data-in» Words.«fin-in» Words.«tcp-output») from rfl]
  simp only [thread, segmentInCode_len, segmentInCode]
  have hif := @iFlagQ_spec
  generalize Words.«i-flag?» = IFQ at hif ⊢
  generalize Words.«rst-in» = RI; generalize Words.«control-out» = CO
  generalize Words.«challenge» = CH; generalize Words.«listener-of» = LO
  generalize Words.«enqueue» = ENQ; generalize Words.«window-in» = WI
  generalize Words.«acked» = AK; generalize Words.«fin-acked-in» = FAI
  generalize Words.«data-in» = DI; generalize Words.«fin-in» = FI
  generalize Words.«tcp-output» = TO
  have hrst' : hasFlag (rd m Words.«i-flags».val 8) 4#64 = false := hrst
  have hsyn' : hasFlag (rd m Words.«i-flags».val 8) 2#64 = true := hsyn
  have hnsyn' : rd m (c + 8#64) 8 ≠ 1#64 := hnsyn
  simp [forth, hif, hrst', hsyn', flag, hnsyn']
  cases CH _ <;> rfl

set_option maxHeartbeats 4000000 in
/-- **Off-path out-of-window segment:** any non-RST, non-SYN segment failing `acceptable?`
reduces directly to `challenge` before inspecting `i-ack` or altering connection state. -/
theorem segment_in_out_of_window (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hrst : hasFlag (rd m Words.«i-flags».val 8) Words.«f-rst».val = false)
    (hsyn : hasFlag (rd m Words.«i-flags».val 8) Words.«f-syn».val = false)
    (hout : isAcceptable m c = false) :
    Words.«segment-in» ⟨c :: s, r, m, up, e⟩ = Words.«challenge» ⟨c :: s, r, m, up, e⟩ := by
  rw [show Words.«segment-in» = thread (segmentInCode Words.«rst-in» Words.«control-out» Words.«challenge»
    Words.«listener-of» Words.«enqueue» Words.«window-in» Words.«acked» Words.«fin-acked-in»
    Words.«data-in» Words.«fin-in» Words.«tcp-output») from rfl]
  simp only [thread, segmentInCode_len, segmentInCode]
  have hif := @iFlagQ_spec
  have hacc := @acceptable_spec
  generalize Words.«i-flag?» = IFQ at hif ⊢
  generalize Words.«acceptable?» = ACC at hacc ⊢
  generalize Words.«rst-in» = RI; generalize Words.«control-out» = CO
  generalize Words.«challenge» = CH; generalize Words.«listener-of» = LO
  generalize Words.«enqueue» = ENQ; generalize Words.«window-in» = WI
  generalize Words.«acked» = AK; generalize Words.«fin-acked-in» = FAI
  generalize Words.«data-in» = DI; generalize Words.«fin-in» = FI
  generalize Words.«tcp-output» = TO
  have hrst' : hasFlag (rd m Words.«i-flags».val 8) 4#64 = false := hrst
  have hsyn' : hasFlag (rd m Words.«i-flags».val 8) 2#64 = false := hsyn
  simp [forth, hif, hacc, hrst', hsyn', hout, flag]
  cases CH _ <;> rfl

set_option maxHeartbeats 4000000 in
/-- **Off-path handshake protection:** in `syn-received`, an acceptable non-RST, non-SYN
segment without `f-ack` or with `i-ack ≠ (c.iss + 1) mod 2^32` is an exact no-op. -/
theorem segment_in_syn_received_bad_ack (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hrst : hasFlag (rd m Words.«i-flags».val 8) Words.«f-rst».val = false)
    (hsyn : hasFlag (rd m Words.«i-flags».val 8) Words.«f-syn».val = false)
    (hacc : isAcceptable m c = true)
    (hsr : cState m c = Words.«syn-received».val)
    (hbad : hasFlag (rd m Words.«i-flags».val 8) Words.«f-ack».val = false ∨
            rd m Words.«i-ack».val 8 ≠ (cIss m c + 1#64) &&& 4294967295#64) :
    Words.«segment-in» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
  rw [show Words.«segment-in» = thread (segmentInCode Words.«rst-in» Words.«control-out» Words.«challenge»
    Words.«listener-of» Words.«enqueue» Words.«window-in» Words.«acked» Words.«fin-acked-in»
    Words.«data-in» Words.«fin-in» Words.«tcp-output») from rfl]
  simp only [thread, segmentInCode_len, segmentInCode]
  have hif := @iFlagQ_spec
  have haccS := @acceptable_spec
  generalize Words.«i-flag?» = IFQ at hif ⊢
  generalize Words.«acceptable?» = ACC at haccS ⊢
  generalize Words.«rst-in» = RI; generalize Words.«control-out» = CO
  generalize Words.«challenge» = CH; generalize Words.«listener-of» = LO
  generalize Words.«enqueue» = ENQ; generalize Words.«window-in» = WI
  generalize Words.«acked» = AK; generalize Words.«fin-acked-in» = FAI
  generalize Words.«data-in» = DI; generalize Words.«fin-in» = FI
  generalize Words.«tcp-output» = TO
  have hrst' : hasFlag (rd m Words.«i-flags».val 8) 4#64 = false := hrst
  have hsyn' : hasFlag (rd m Words.«i-flags».val 8) 2#64 = false := hsyn
  have hsr' : rd m (c + 8#64) 8 = 1#64 := hsr
  rcases hbad with hna | hne
  · have hna' : hasFlag (rd m Words.«i-flags».val 8) 16#64 = false := hna
    simp [forth, hif, haccS, hrst', hsyn', hacc, hsr', hna', flag]
  · have hne' : rd m Words.«i-ack».val 8 ≠ (rd m (c + 40#64) 8 + 1#64) &&& 4294967295#64 := hne
    simp [forth, hif, haccS, hrst', hsyn', hacc, hsr', hne', flag]

set_option maxHeartbeats 4000000 in
/-- **Non-ACK segment:** an acceptable non-RST, non-SYN segment without `f-ack`
(outside `syn-received`) is an exact no-op. -/
theorem segment_in_no_ack (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hrst : hasFlag (rd m Words.«i-flags».val 8) Words.«f-rst».val = false)
    (hsyn : hasFlag (rd m Words.«i-flags».val 8) Words.«f-syn».val = false)
    (hacc : isAcceptable m c = true)
    (hnsyn : cState m c ≠ Words.«syn-received».val)
    (hna : hasFlag (rd m Words.«i-flags».val 8) Words.«f-ack».val = false) :
    Words.«segment-in» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m, up, e⟩ := by
  rw [show Words.«segment-in» = thread (segmentInCode Words.«rst-in» Words.«control-out» Words.«challenge»
    Words.«listener-of» Words.«enqueue» Words.«window-in» Words.«acked» Words.«fin-acked-in»
    Words.«data-in» Words.«fin-in» Words.«tcp-output») from rfl]
  simp only [thread, segmentInCode_len, segmentInCode]
  have hif := @iFlagQ_spec
  have haccS := @acceptable_spec
  generalize Words.«i-flag?» = IFQ at hif ⊢
  generalize Words.«acceptable?» = ACC at haccS ⊢
  generalize Words.«rst-in» = RI; generalize Words.«control-out» = CO
  generalize Words.«challenge» = CH; generalize Words.«listener-of» = LO
  generalize Words.«enqueue» = ENQ; generalize Words.«window-in» = WI
  generalize Words.«acked» = AK; generalize Words.«fin-acked-in» = FAI
  generalize Words.«data-in» = DI; generalize Words.«fin-in» = FI
  generalize Words.«tcp-output» = TO
  have hrst' : hasFlag (rd m Words.«i-flags».val 8) 4#64 = false := hrst
  have hsyn' : hasFlag (rd m Words.«i-flags».val 8) 2#64 = false := hsyn
  have hnsyn' : rd m (c + 8#64) 8 ≠ 1#64 := hnsyn
  have hna' : hasFlag (rd m Words.«i-flags».val 8) 16#64 = false := hna
  simp [forth, hif, haccS, hrst', hsyn', hacc, hnsyn', hna', flag]

set_option maxHeartbeats 4000000 in
/-- **Off-path bad ACK (RFC 5961 §5.2):** an acceptable non-RST, non-SYN ACK segment
(outside `syn-received`) failing `ack-ok?` reduces directly to `challenge` without
calling `window-in`, `acked`, `fin-acked-in`, `data-in`, or `fin-in`. -/
theorem segment_in_bad_ack (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hrst : hasFlag (rd m Words.«i-flags».val 8) Words.«f-rst».val = false)
    (hsyn : hasFlag (rd m Words.«i-flags».val 8) Words.«f-syn».val = false)
    (hacc : isAcceptable m c = true)
    (hnsyn : cState m c ≠ Words.«syn-received».val)
    (hack : hasFlag (rd m Words.«i-flags».val 8) Words.«f-ack».val = true)
    (hbad : isAckOk m c = false) :
    Words.«segment-in» ⟨c :: s, r, m, up, e⟩ = Words.«challenge» ⟨c :: s, r, m, up, e⟩ := by
  rw [show Words.«segment-in» = thread (segmentInCode Words.«rst-in» Words.«control-out» Words.«challenge»
    Words.«listener-of» Words.«enqueue» Words.«window-in» Words.«acked» Words.«fin-acked-in»
    Words.«data-in» Words.«fin-in» Words.«tcp-output») from rfl]
  simp only [thread, segmentInCode_len, segmentInCode]
  have hif := @iFlagQ_spec
  have haccS := @acceptable_spec
  have hao := @ack_ok_spec
  generalize Words.«i-flag?» = IFQ at hif ⊢
  generalize Words.«acceptable?» = ACC at haccS ⊢
  generalize Words.«ack-ok?» = AO at hao ⊢
  generalize Words.«rst-in» = RI; generalize Words.«control-out» = CO
  generalize Words.«challenge» = CH; generalize Words.«listener-of» = LO
  generalize Words.«enqueue» = ENQ; generalize Words.«window-in» = WI
  generalize Words.«acked» = AK; generalize Words.«fin-acked-in» = FAI
  generalize Words.«data-in» = DI; generalize Words.«fin-in» = FI
  generalize Words.«tcp-output» = TO
  have hrst' : hasFlag (rd m Words.«i-flags».val 8) 4#64 = false := hrst
  have hsyn' : hasFlag (rd m Words.«i-flags».val 8) 2#64 = false := hsyn
  have hnsyn' : rd m (c + 8#64) 8 ≠ 1#64 := hnsyn
  have hack' : hasFlag (rd m Words.«i-flags».val 8) 16#64 = true := hack
  simp [forth, hif, haccS, hao, hrst', hsyn', hacc, hnsyn', hack', hbad, flag]
  cases CH _ <;> rfl

/-! ## 7. Accepting-Path State Transitions (`time-wait!`, `fin-acked-in`, `fin-in`, `receiving?`, `timed-out`) -/

/-- Setting `c.state` to any valid TCP state `st ≤ 8` preserves `WellFormed`. -/
theorem wellFormed_set_state (m : Mem) (c st : Cell) (hw : WellFormed m c) (hst : st.toNat ≤ 8) :
    WellFormed (wr m (c + Words.«c.state».off) 8 st) c := by
  have hother : ∀ o : Cell, 8#64 ≤ o - Words.«c.state».off → 8#64 ≤ Words.«c.state».off - o →
      rd (wr m (c + Words.«c.state».off) 8 st) (c + o) 8 = rd m (c + o) 8 :=
    fun o h1 h2 => rd_wr_field m c Words.«c.state».off o st h1 h2
  exact ⟨by unfold cState; rw [rd_wr_same]; exact hst,
    by unfold cTxAcked cTxSent; rw [hother Words.«c.tx-acked».off (by decide) (by decide), hother Words.«c.tx-sent».off (by decide) (by decide)]; exact hw.tx_acked_le_sent,
    by unfold cTxSent cTxQueued; rw [hother Words.«c.tx-sent».off (by decide) (by decide), hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw.tx_sent_le_queued,
    by unfold cTxQueued cTxAcked; rw [hother Words.«c.tx-queued».off (by decide) (by decide), hother Words.«c.tx-acked».off (by decide) (by decide)]; exact hw.tx_window,
    by unfold cTxQueued; rw [hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw.tx_no_wrap,
    by unfold cRxOut cRxIn; rw [hother Words.«c.rx-out».off (by decide) (by decide), hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw.rx_out_le_in,
    by unfold cRxIn cRxOut; rw [hother Words.«c.rx-in».off (by decide) (by decide), hother Words.«c.rx-out».off (by decide) (by decide)]; exact hw.rx_window,
    by unfold cRxIn; rw [hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw.rx_no_wrap,
    by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw.mss_lo,
    by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw.mss_hi,
    by unfold cSndWnd; rw [hother Words.«c.snd-wnd».off (by decide) (by decide)]; exact hw.wnd_bound,
    by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide)]; exact hw.fin_acked_sent,
    by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide)]; exact hw.fin_sent_queued⟩

/-- Setting `c.timeout` preserves `WellFormed`. -/
theorem wellFormed_set_timeout (m : Mem) (c v : Cell) (hw : WellFormed m c) :
    WellFormed (wr m (c + Words.«c.timeout».off) 8 v) c := by
  have hother : ∀ o : Cell, 8#64 ≤ o - Words.«c.timeout».off → 8#64 ≤ Words.«c.timeout».off - o →
      rd (wr m (c + Words.«c.timeout».off) 8 v) (c + o) 8 = rd m (c + o) 8 :=
    fun o h1 h2 => rd_wr_field m c Words.«c.timeout».off o v h1 h2
  exact ⟨by unfold cState; rw [hother Words.«c.state».off (by decide) (by decide)]; exact hw.state_le,
    by unfold cTxAcked cTxSent; rw [hother Words.«c.tx-acked».off (by decide) (by decide), hother Words.«c.tx-sent».off (by decide) (by decide)]; exact hw.tx_acked_le_sent,
    by unfold cTxSent cTxQueued; rw [hother Words.«c.tx-sent».off (by decide) (by decide), hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw.tx_sent_le_queued,
    by unfold cTxQueued cTxAcked; rw [hother Words.«c.tx-queued».off (by decide) (by decide), hother Words.«c.tx-acked».off (by decide) (by decide)]; exact hw.tx_window,
    by unfold cTxQueued; rw [hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw.tx_no_wrap,
    by unfold cRxOut cRxIn; rw [hother Words.«c.rx-out».off (by decide) (by decide), hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw.rx_out_le_in,
    by unfold cRxIn cRxOut; rw [hother Words.«c.rx-in».off (by decide) (by decide), hother Words.«c.rx-out».off (by decide) (by decide)]; exact hw.rx_window,
    by unfold cRxIn; rw [hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw.rx_no_wrap,
    by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw.mss_lo,
    by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw.mss_hi,
    by unfold cSndWnd; rw [hother Words.«c.snd-wnd».off (by decide) (by decide)]; exact hw.wnd_bound,
    by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide)]; exact hw.fin_acked_sent,
    by unfold cFlags; rw [hother Words.«c.flags».off (by decide) (by decide)]; exact hw.fin_sent_queued⟩

/-- Setting `fin-received` in `c.flags` preserves `WellFormed`. -/
theorem wellFormed_fin_received (m : Mem) (c : Cell) (hw : WellFormed m c) :
    WellFormed (wr m (c + Words.«c.flags».off) 8 (cFlags m c ||| Words.«fin-received».val)) c := by
  have hother : ∀ o : Cell, 8#64 ≤ o - Words.«c.flags».off → 8#64 ≤ Words.«c.flags».off - o →
      rd (wr m (c + Words.«c.flags».off) 8 (cFlags m c ||| Words.«fin-received».val)) (c + o) 8 = rd m (c + o) 8 :=
    fun o h1 h2 => rd_wr_field m c Words.«c.flags».off o _ h1 h2
  have hfl : cFlags (wr m (c + Words.«c.flags».off) 8 (cFlags m c ||| Words.«fin-received».val)) c =
      cFlags m c ||| Words.«fin-received».val := rd_wr_same _ _ _
  have hfas : hasFlag (cFlags m c ||| Words.«fin-received».val) Words.«fin-acked».val = true →
      hasFlag (cFlags m c ||| Words.«fin-received».val) Words.«fin-sent».val = true := by
    intro h; have h1 : hasFlag (cFlags m c) Words.«fin-acked».val = true := by
      dsimp only [hasFlag, Words.«fin-received».val, Words.«fin-acked».val] at h ⊢; bv_decide
    have h2 := hw.fin_acked_sent h1
    dsimp only [hasFlag, Words.«fin-received».val, Words.«fin-sent».val] at h2 ⊢; bv_decide
  have hfsq : hasFlag (cFlags m c ||| Words.«fin-received».val) Words.«fin-sent».val = true →
      hasFlag (cFlags m c ||| Words.«fin-received».val) Words.«fin-queued».val = true := by
    intro h; have h1 : hasFlag (cFlags m c) Words.«fin-sent».val = true := by
      dsimp only [hasFlag, Words.«fin-received».val, Words.«fin-sent».val] at h ⊢; bv_decide
    have h2 := hw.fin_sent_queued h1
    dsimp only [hasFlag, Words.«fin-received».val, Words.«fin-queued».val] at h2 ⊢; bv_decide
  exact ⟨by unfold cState; rw [hother Words.«c.state».off (by decide) (by decide)]; exact hw.state_le,
    by unfold cTxAcked cTxSent; rw [hother Words.«c.tx-acked».off (by decide) (by decide), hother Words.«c.tx-sent».off (by decide) (by decide)]; exact hw.tx_acked_le_sent,
    by unfold cTxSent cTxQueued; rw [hother Words.«c.tx-sent».off (by decide) (by decide), hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw.tx_sent_le_queued,
    by unfold cTxQueued cTxAcked; rw [hother Words.«c.tx-queued».off (by decide) (by decide), hother Words.«c.tx-acked».off (by decide) (by decide)]; exact hw.tx_window,
    by unfold cTxQueued; rw [hother Words.«c.tx-queued».off (by decide) (by decide)]; exact hw.tx_no_wrap,
    by unfold cRxOut cRxIn; rw [hother Words.«c.rx-out».off (by decide) (by decide), hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw.rx_out_le_in,
    by unfold cRxIn cRxOut; rw [hother Words.«c.rx-in».off (by decide) (by decide), hother Words.«c.rx-out».off (by decide) (by decide)]; exact hw.rx_window,
    by unfold cRxIn; rw [hother Words.«c.rx-in».off (by decide) (by decide)]; exact hw.rx_no_wrap,
    by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw.mss_lo,
    by unfold cMss; rw [hother Words.«c.mss».off (by decide) (by decide)]; exact hw.mss_hi,
    by unfold cSndWnd; rw [hother Words.«c.snd-wnd».off (by decide) (by decide)]; exact hw.wnd_bound,
    by rw [hfl]; exact hfas, by rw [hfl]; exact hfsq⟩

/-- `time-wait!` transitions `c.state` to `time-wait` (8) and sets `c.timeout`,
preserving `WellFormed`. -/
theorem time_wait_bang_wellFormed (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hw : WellFormed m c)
    (hdl : ∀ m' e', ∃ v m'' e'',
      Words.«deadline» ⟨Words.«time-wait-ms».val :: c :: s, r, m', up, e'⟩ = .ok ⟨v :: c :: s, r, m'', up, e''⟩ ∧
      WellFormed m'' c ∧ cState m'' c = cState m' c) :
    ∃ m' e', Words.«time-wait!» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m', up, e'⟩ ∧
      WellFormed m' c ∧ cState m' c = Words.«time-wait».val := by
  let m1 := wr m (c + Words.«c.state».off) 8 Words.«time-wait».val
  have hw1 : WellFormed m1 c := wellFormed_set_state m c Words.«time-wait».val hw (by decide)
  have hst1 : cState m1 c = Words.«time-wait».val := rd_wr_same _ _ _
  obtain ⟨v, m2, e2, hdl2, hw2, hst2⟩ := hdl m1 e
  dsimp only [m1] at hdl2
  refine ⟨wr m2 (c + Words.«c.timeout».off) 8 v, e2, ?_, wellFormed_set_timeout m2 c v hw2, ?_⟩
  · unfold Words.«time-wait!» Words.«time-wait!».code
    generalize Words.«deadline» = DL at hdl2 ⊢
    simp [forth] at hdl2
    simp [forth, hdl2]
  · unfold cState
    rw [rd_wr_field m2 c Words.«c.timeout».off Words.«c.state».off v (by decide) (by decide)]
    exact hst2.trans hst1

/-- **`fin-acked-in` preserves `WellFormed`** across all states (`fin-wait-1 → fin-wait-2`,
`closing → time-wait`, `last-ack → release-conn`, other → no-op). -/
theorem fin_acked_in_wellFormed (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hw : WellFormed m c)
    (hdl_fw : ∀ m' e', ∃ v m'' e'',
      Words.«deadline» ⟨Words.«fin-wait-ms».val :: c :: s, r, m', up, e'⟩ = .ok ⟨v :: c :: s, r, m'', up, e''⟩ ∧
      WellFormed m'' c ∧ cState m'' c = cState m' c)
    (hdl_tw : ∀ m' e', ∃ v m'' e'',
      Words.«deadline» ⟨Words.«time-wait-ms».val :: c :: s, r, m', up, e'⟩ = .ok ⟨v :: c :: s, r, m'', up, e''⟩ ∧
      WellFormed m'' c ∧ cState m'' c = cState m' c) :
    (hasFlag (cFlags m c) Words.«fin-acked».val = true ∧ cState m c = Words.«last-ack».val →
      Words.«fin-acked-in» ⟨c :: s, r, m, up, e⟩ = Words.«release-conn» ⟨c :: s, r, m, up, e⟩) ∧
    (¬ (hasFlag (cFlags m c) Words.«fin-acked».val = true ∧ cState m c = Words.«last-ack».val) →
      ∃ m' e', Words.«fin-acked-in» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m', up, e'⟩ ∧ WellFormed m' c) := by
  constructor
  · rintro ⟨hfa, hla⟩
    have hfa' : (4#64 &&& rd m (c + 136#64) 8) ≠ 0#64 := by
      unfold hasFlag cFlags at hfa
      simp only [Words.«c.flags».off, Words.«fin-acked».val, bne_iff_ne, ne_eq] at hfa
      rw [BitVec.and_comm]; exact hfa
    have hla' : rd m (c + 8#64) 8 = 4#64 := hla
    unfold Words.«fin-acked-in» Words.«fin-acked-in».code
    generalize Words.«release-conn» = RC; generalize Words.«time-wait!» = TW; generalize Words.«deadline» = DL
    simp [forth, hfa', hla']
    cases RC _ <;> rfl
  · intro hnot
    by_cases hfa : hasFlag (cFlags m c) Words.«fin-acked».val = true
    · have hfa' : (4#64 &&& rd m (c + 136#64) 8) ≠ 0#64 := by
        unfold hasFlag cFlags at hfa
        simp only [Words.«c.flags».off, Words.«fin-acked».val, bne_iff_ne, ne_eq] at hfa
        rw [BitVec.and_comm]; exact hfa
      have hnla : rd m (c + 8#64) 8 ≠ 4#64 := fun h => hnot ⟨hfa, h⟩
      by_cases hfw1 : rd m (c + 8#64) 8 = 5#64
      · let m1 := wr m (c + Words.«c.state».off) 8 Words.«fin-wait-2».val
        have hw1 : WellFormed m1 c := wellFormed_set_state m c Words.«fin-wait-2».val hw (by decide)
        obtain ⟨v, m2, e2, hdl2, hw2, _⟩ := hdl_fw m1 e
        dsimp only [m1] at hdl2
        refine ⟨wr m2 (c + Words.«c.timeout».off) 8 v, e2, ?_, wellFormed_set_timeout m2 c v hw2⟩
        unfold Words.«fin-acked-in» Words.«fin-acked-in».code
        generalize Words.«release-conn» = RC; generalize Words.«time-wait!» = TW
        generalize Words.«deadline» = DL at hdl2 ⊢
        simp [forth] at hdl2
        simp [forth, hfa', hfw1, hdl2]
      · by_cases hcl : rd m (c + 8#64) 8 = 7#64
        · obtain ⟨m', e', htw, hw', _⟩ := time_wait_bang_wellFormed c s r m up e hw hdl_tw
          refine ⟨m', e', ?_, hw'⟩
          unfold Words.«fin-acked-in» Words.«fin-acked-in».code
          generalize Words.«release-conn» = RC; generalize Words.«deadline» = DL
          generalize Words.«time-wait!» = TW at htw ⊢
          simp [forth, hfa', hfw1, hcl, htw]
        · refine ⟨m, e, ?_, hw⟩
          unfold Words.«fin-acked-in» Words.«fin-acked-in».code
          generalize Words.«release-conn» = RC; generalize Words.«time-wait!» = TW; generalize Words.«deadline» = DL
          simp [forth, hfa', hfw1, hcl, hnla]
    · have hfa' : (4#64 &&& rd m (c + 136#64) 8) = 0#64 := by
        unfold hasFlag cFlags at hfa
        simp only [Words.«c.flags».off, Words.«fin-acked».val, bne_iff_ne, ne_eq, Classical.not_not] at hfa
        rw [BitVec.and_comm]; exact hfa
      refine ⟨m, e, ?_, hw⟩
      unfold Words.«fin-acked-in» Words.«fin-acked-in».code
      generalize Words.«release-conn» = RC; generalize Words.«time-wait!» = TW; generalize Words.«deadline» = DL
      simp [forth, hfa']

/-- **`receiving?` exact specification:** returns `-1` iff `c.state ∈ {established, fin-wait-1, fin-wait-2}`,
and `0` in all other states (`syn-received`, `close-wait`, `closing`, `last-ack`, `time-wait`, `closed`). -/
theorem receiving_iff (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«receiving?» ⟨c :: s, r, m, up, e⟩ =
      .ok ⟨(if cState m c = Words.«established».val ∨ cState m c = Words.«fin-wait-1».val ∨
               cState m c = Words.«fin-wait-2».val
            then 18446744073709551615#64 else 0#64) :: s, r, m, up, e⟩ := by
  unfold cState
  by_cases h2 : rd m (c + 8#64) 8 = 2#64
  · simp [forth, h2]
  · by_cases h5 : rd m (c + 8#64) 8 = 5#64
    · simp [forth, h2, h5]
    · by_cases h6 : rd m (c + 8#64) 8 = 6#64
      · simp [forth, h2, h5, h6]
      · simp [forth, h2, h5, h6]

/-- **`timed-out` exact dispatch:** releases the connection directly in `time-wait` or
`fin-wait-2`, and aborts it (sending RST then releasing) in all other states. -/
theorem timed_out_dispatch (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat) :
    Words.«timed-out» ⟨c :: s, r, m, up, e⟩ =
      if cState m c = Words.«time-wait».val ∨ cState m c = Words.«fin-wait-2».val then
        Words.«release-conn» ⟨c :: s, r, m, up, e⟩
      else
        Words.«abort-connection» ⟨c :: s, r, m, up, e⟩ := by
  unfold cState Words.«timed-out» Words.«timed-out».code
  generalize Words.«release-conn» = RC
  generalize Words.«abort-connection» = AC
  by_cases h8 : rd m (c + 8#64) 8 = 8#64
  · simp [forth, h8]; cases RC _ <;> rfl
  · by_cases h6 : rd m (c + 8#64) 8 = 6#64
    · simp [forth, h8, h6]; cases RC _ <;> rfl
    · simp [forth, h8, h6]; cases AC _ <;> rfl

set_option maxHeartbeats 1000000 in
/-- **`fin-in` preserves `WellFormed`** across every branch: non-FIN (no-op), duplicate
FIN (`ack-now`), out-of-order FIN (no-op), and in-order FIN (`established → close-wait`,
`fin-wait-1 → closing`, `fin-wait-2 → time-wait`, other → state unchanged). -/
theorem fin_in_wellFormed (c : Cell) (s r : List Cell) (m : Mem) (up : Cell) (e : Nat)
    (hw : WellFormed m c)
    (hwo : ∀ m' e', WellFormed m' c → ∃ m'' e'',
      Words.«wake-owner» ⟨c :: c :: s, r, m', up, e'⟩ = .ok ⟨c :: s, r, m'', up, e''⟩ ∧
      WellFormed m'' c)
    (hdl_tw : ∀ m' e', ∃ v m'' e'',
      Words.«deadline» ⟨Words.«time-wait-ms».val :: c :: s, r, m', up, e'⟩ = .ok ⟨v :: c :: s, r, m'', up, e''⟩ ∧
      WellFormed m'' c ∧ cState m'' c = cState m' c) :
    ∃ m' e', Words.«fin-in» ⟨c :: s, r, m, up, e⟩ = .ok ⟨s, r, m', up, e'⟩ ∧ WellFormed m' c := by
  by_cases hfin : hasFlag (rd m Words.«i-flags».val 8) Words.«f-fin».val = true
  · have hfin' : (1#64 &&& rd m Words.«i-flags».val 8) ≠ 0#64 := by
      unfold hasFlag at hfin; simp only [Words.«f-fin».val, bne_iff_ne, ne_eq] at hfin
      rw [BitVec.and_comm]; exact hfin
    by_cases hfr : hasFlag (cFlags m c) Words.«fin-received».val = true
    · have hfr' : (8#64 &&& rd m (c + 136#64) 8) ≠ 0#64 := by
        unfold hasFlag cFlags at hfr
        simp only [Words.«c.flags».off, Words.«fin-received».val, bne_iff_ne, ne_eq] at hfr
        rw [BitVec.and_comm]; exact hfr
      refine ⟨wr m (c + Words.«c.flags».off) 8 (cFlags m c ||| Words.«ack-now».val), e, ?_,
        wellFormed_ack_now hw⟩
      unfold Words.«fin-in» Words.«fin-in».code
      generalize Words.«wake-owner» = WO; generalize Words.«time-wait!» = TW
      generalize Words.«rcv-nxt» = RN
      simp [forth, hfin', hfr', cFlags, BitVec.or_comm]
    · have hfr' : (8#64 &&& rd m (c + 136#64) 8) = 0#64 := by
        unfold hasFlag cFlags at hfr
        simp only [Words.«c.flags».off, Words.«fin-received».val, bne_iff_ne, ne_eq, Classical.not_not] at hfr
        rw [BitVec.and_comm]; exact hfr
      have hrn : Words.«rcv-nxt» ⟨c :: ((rd m Words.«i-seq».val 8 + rd m Words.«i-len».val 8) &&& 4294967295#64) :: c :: s, r, m, up, e⟩ =
          .ok ⟨rcvNxt m c :: ((rd m Words.«i-seq».val 8 + rd m Words.«i-len».val 8) &&& 4294967295#64) :: c :: s, r, m, up, e⟩ :=
        rcvNxt_spec c _ r m up e
      by_cases hseq : ((rd m Words.«i-seq».val 8 + rd m Words.«i-len».val 8) &&& 4294967295#64) = rcvNxt m c
      · rw [hseq] at hrn
        let m1 := wr m (c + Words.«c.flags».off) 8 (cFlags m c ||| Words.«fin-received».val)
        have hw1 : WellFormed m1 c := wellFormed_fin_received m c hw
        let m2 := wr m1 (c + Words.«c.flags».off) 8 (cFlags m1 c ||| Words.«ack-now».val)
        have hw2 : WellFormed m2 c := wellFormed_ack_now hw1
        obtain ⟨m3, e3, hwo3, hw3⟩ := hwo m2 e hw2
        have hwo3' : Words.«wake-owner» ⟨c :: c :: s, r,
            wr (wr m (c + 136#64) 8 (8#64 ||| rd m (c + 136#64) 8))
              (c + 136#64) 8
              (32#64 ||| rd (wr m (c + 136#64) 8 (8#64 ||| rd m (c + 136#64) 8)) (c + 136#64) 8),
            up, e⟩ = .ok ⟨c :: s, r, m3, up, e3⟩ := by
          simpa [m2, m1, cFlags, forth, BitVec.or_comm] using hwo3
        by_cases hest : rd m3 (c + 8#64) 8 = 2#64
        · refine ⟨wr m3 (c + Words.«c.state».off) 8 Words.«close-wait».val, e3, ?_,
            wellFormed_set_state m3 c Words.«close-wait».val hw3 (by decide)⟩
          unfold Words.«fin-in» Words.«fin-in».code
          generalize Words.«time-wait!» = TW
          generalize Words.«rcv-nxt» = RN at hrn ⊢
          generalize Words.«wake-owner» = WO at hwo3' ⊢
          simp [forth, hfin', hfr', hrn, hseq, hwo3', hest]
        · by_cases hfw1 : rd m3 (c + 8#64) 8 = 5#64
          · refine ⟨wr m3 (c + Words.«c.state».off) 8 Words.«closing».val, e3, ?_,
              wellFormed_set_state m3 c Words.«closing».val hw3 (by decide)⟩
            unfold Words.«fin-in» Words.«fin-in».code
            generalize Words.«time-wait!» = TW
            generalize Words.«rcv-nxt» = RN at hrn ⊢
            generalize Words.«wake-owner» = WO at hwo3' ⊢
            simp [forth, hfin', hfr', hrn, hseq, hwo3', hest, hfw1]
          · by_cases hfw2 : rd m3 (c + 8#64) 8 = 6#64
            · obtain ⟨m4, e4, htw4, hw4, _⟩ := time_wait_bang_wellFormed c s r m3 up e3 hw3 hdl_tw
              refine ⟨m4, e4, ?_, hw4⟩
              unfold Words.«fin-in» Words.«fin-in».code
              generalize Words.«rcv-nxt» = RN at hrn ⊢
              generalize Words.«wake-owner» = WO at hwo3' ⊢
              generalize Words.«time-wait!» = TW at htw4 ⊢
              simp [forth, hfin', hfr', hrn, hseq, hwo3', hest, hfw1, hfw2, htw4]
            · refine ⟨m3, e3, ?_, hw3⟩
              unfold Words.«fin-in» Words.«fin-in».code
              generalize Words.«time-wait!» = TW
              generalize Words.«rcv-nxt» = RN at hrn ⊢
              generalize Words.«wake-owner» = WO at hwo3' ⊢
              simp [forth, hfin', hfr', hrn, hseq, hwo3', hest, hfw1, hfw2]
      · refine ⟨m, e, ?_, hw⟩
        unfold Words.«fin-in» Words.«fin-in».code
        generalize Words.«wake-owner» = WO; generalize Words.«time-wait!» = TW
        generalize Words.«rcv-nxt» = RN at hrn ⊢
        simp [forth, hfin', hfr', hrn, hseq]
  · have hfin' : (1#64 &&& rd m Words.«i-flags».val 8) = 0#64 := by
      unfold hasFlag at hfin; simp only [Words.«f-fin».val, bne_iff_ne, ne_eq, Classical.not_not] at hfin
      rw [BitVec.and_comm]; exact hfin
    refine ⟨m, e, ?_, hw⟩
    unfold Words.«fin-in» Words.«fin-in».code
    generalize Words.«wake-owner» = WO; generalize Words.«time-wait!» = TW
    generalize Words.«rcv-nxt» = RN
    simp [forth, hfin']

end OS4.TcpState
