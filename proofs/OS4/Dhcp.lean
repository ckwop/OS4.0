import OS4.Words.NetDhcp
import OS4.Memory
import OS4.Loops

/-!
# DHCPv4 client functional & hostile-packet proofs (TD-18)

Proven directly against the compiled dictionary (`OS4.Words.NetDhcp`), zero `sorry`:
1. `dhcp_ip_ok_iff`: exact characterization of valid unicast non-loopback IPv4 addresses.
2. `dhcp_reply_ok_short`: any packet shorter than 240 bytes is rejected immediately.
3. `dhcp_opt_one_frame` & `dhcp_parse_opts_ends`: for ANY memory contents and ANY
   non-negative option length `len < 2^63` (including hostile `olen = 0`, `olen = 255`,
   truncated tails, missing `0xff`), `dhcp-parse-opts` terminates in at most `len`
   rounds (formally justifying its entry in `proofs/yields.txt`) and writes ONLY
   the 5 `dhcp-opt-*` scratch variables.
4. `dhcp_in_idle_noop`, `dhcp_in_bad_reply_noop`, `dhcp_in_bad_yiaddr_offer`:
   hostile, idle, malformed, wrong-`xid`/MAC, or invalid-`yiaddr` packets cannot
   modify `my-ip`, `netmask`, `gateway`, or `dhcp-state`.
5. `clampLease_bounds`, `dhcp_in_offer_transitions`, `dhcp_in_ack_binds`,
   `dhcp_in_nak_resets`: functional state-machine transitions for OFFER, ACK, NAK,
   and lease clamping (`60..86400`, default `3600`).
6. `dhcp_build_discover_len` & `dhcp_build_request_len`: outgoing DISCOVER (248 B)
   and REQUEST (254 or 260 B) framing lengths.
-/

namespace OS4.Dhcp
open OS4

abbrev optTypeA   : Cell := Words.«dhcp-opt-type».val
abbrev optMaskA   : Cell := Words.«dhcp-opt-mask».val
abbrev optRouterA : Cell := Words.«dhcp-opt-router».val
abbrev optServerA : Cell := Words.«dhcp-opt-server».val
abbrev optLeaseA  : Cell := Words.«dhcp-opt-lease».val

abbrev stateA     : Cell := Words.«dhcp-state».val
abbrev offerIpA   : Cell := Words.«dhcp-offer-ip».val
abbrev serverIpA  : Cell := Words.«dhcp-server-ip».val
abbrev leaseA     : Cell := Words.«dhcp-lease».val
abbrev renewAtA   : Cell := Words.«dhcp-renew-at».val
abbrev myIpA      : Cell := Words.«my-ip».val
abbrev netmaskA   : Cell := Words.«netmask».val
abbrev gatewayA   : Cell := Words.«gateway».val
abbrev bufA       : Cell := Words.«dhcp-buf».val

/-- An address `x` lies outside all five 8-byte `dhcp-opt-*` scratch cells. -/
def OutsideOpts (x : Cell) : Prop :=
  8 ≤ (x - optTypeA).toNat ∧
  8 ≤ (x - optMaskA).toNat ∧
  8 ≤ (x - optRouterA).toNat ∧
  8 ≤ (x - optServerA).toNat ∧
  8 ≤ (x - optLeaseA).toNat

/-- Helper: `wr m a 8 v` leaves any address `x` with `8 ≤ (x - a).toNat` unchanged. -/
theorem wr8_other (m : Mem) (a v x : Cell) (h : 8 ≤ (x - a).toNat) :
    wr m a 8 v x = m x := by
  apply wr_apply_other
  intro j hj heq
  have hj' : (BitVec.ofNat 64 j).toNat = j := by simp; omega
  bv_omega

theorem rd1_lt_256 (m : Mem) (a : Cell) : (rd m a 1).toNat < 256 := by
  have h : rd m a 1 = (m a).setWidth 64 := by simp [rd]
  have hlt : (m a).toNat < 256 := (m a).isLt
  rw [h, BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt

/-- Big-endian 32-bit read as performed by `n32@`. -/
def be32 (m : Mem) (a : Cell) : Cell :=
  ((rd m a 1 <<< 8 ||| rd m (a + 1#64) 1) <<< 16) |||
  (rd m (a + 2#64) 1 <<< 8 ||| rd m (a + 3#64) 1)

theorem n32_eval (a : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«n32@» ⟨a :: s, r, m, u, e⟩ = .ok ⟨be32 m a :: s, r, m, u, e⟩ := by
  simp [forth, be32]
  have h1 : a + 2#64 + 1#64 = a + 3#64 := by bv_decide
  rw [h1]

/-! ## 1. IP & Reply Validation -/

set_option maxHeartbeats 4000000 in
/-- `dhcp-ip-ok?` returns `-1` iff `ip ≠ 0`, `ip < $e0000000`, and `ip >>> 24 ≠ 127`,
and `0` otherwise, with no memory writes. -/
theorem dhcp_ip_ok_iff (ip : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«dhcp-ip-ok?» ⟨ip :: s, r, m, u, e⟩ =
      .ok ⟨(if ip ≠ 0#64 ∧ ip.ult 3758096384#64 = true ∧ ip >>> 24 ≠ 127#64
            then (-1#64) else 0#64) :: s, r, m, u, e⟩ := by
  simp only [Words.«dhcp-ip-ok?», Words.«dhcp-ip-ok?».code, thread, run]
  by_cases h1 : ip = 0#64 <;> cases h2 : ip.ult 3758096384#64 <;> by_cases h3 : ip >>> 24 = 127#64 <;>
    simp [forth, h1, h2, h3]

/-- Any packet shorter than 240 bytes is rejected by `dhcp-reply-ok?` with no memory access. -/
theorem dhcp_reply_ok_short (data len : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (h : BitVec.slt len 240#64 = true) :
    Words.«dhcp-reply-ok?» ⟨len :: data :: s, r, m, u, e⟩ = .ok ⟨0#64 :: s, r, m, u, e⟩ := by
  simp [forth, h]

/-! ## 2. Option Parser: Frame & Termination (`dhcp-opt-one`, `dhcp-parse-opts`) -/

set_option maxHeartbeats 4000000 in
/-- `dhcp-opt-one` always returns cleanly and writes ONLY the five `dhcp-opt-*` cells. -/
theorem dhcp_opt_one_frame (addr olen code : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ m', Words.«dhcp-opt-one» ⟨code :: olen :: addr :: s, r, m, u, e⟩ = .ok ⟨s, r, m', u, e⟩ ∧
      ∀ x, OutsideOpts x → m' x = m x := by
  by_cases h53 : code = 53#64
  · by_cases hl : olen = 1#64
    · refine ⟨wr m optTypeA 8 (rd m addr 1), ?_, fun x hx => wr8_other m optTypeA _ x hx.1⟩
      simp [forth, optTypeA, h53, hl]
    · refine ⟨m, by simp [forth, h53, hl], fun _ _ => rfl⟩
  · by_cases h1 : code = 1#64
    · by_cases hl : olen = 4#64
      · refine ⟨wr m optMaskA 8 (be32 m addr), ?_, fun x hx => wr8_other m optMaskA _ x hx.2.1⟩
        have hn := n32_eval addr s r m u e
        simp only [Words.«dhcp-opt-one», Words.«dhcp-opt-one».code, thread, run]
        generalize Words.«n32@» = N32 at hn ⊢
        simp [forth, optMaskA, h53, h1, hl, hn]
      · refine ⟨m, by simp [forth, h53, h1, hl], fun _ _ => rfl⟩
    · by_cases h3 : code = 3#64
      · cases hl : BitVec.slt olen 4#64
        · refine ⟨wr m optRouterA 8 (be32 m addr), ?_, fun x hx => wr8_other m optRouterA _ x hx.2.2.1⟩
          have hn := n32_eval addr s r m u e
          simp only [Words.«dhcp-opt-one», Words.«dhcp-opt-one».code, thread, run]
          generalize Words.«n32@» = N32 at hn ⊢
          simp [forth, optRouterA, h53, h1, h3, hl, hn]
        · refine ⟨m, by simp [forth, h53, h1, h3, hl], fun _ _ => rfl⟩
      · by_cases h54 : code = 54#64
        · by_cases hl : olen = 4#64
          · refine ⟨wr m optServerA 8 (be32 m addr), ?_, fun x hx => wr8_other m optServerA _ x hx.2.2.2.1⟩
            have hn := n32_eval addr s r m u e
            simp only [Words.«dhcp-opt-one», Words.«dhcp-opt-one».code, thread, run]
            generalize Words.«n32@» = N32 at hn ⊢
            simp [forth, optServerA, h53, h1, h3, h54, hl, hn]
          · refine ⟨m, by simp [forth, h53, h1, h3, h54, hl], fun _ _ => rfl⟩
        · by_cases h51 : code = 51#64
          · by_cases hl : olen = 4#64
            · refine ⟨wr m optLeaseA 8 (be32 m addr), ?_, fun x hx => wr8_other m optLeaseA _ x hx.2.2.2.2⟩
              have hn := n32_eval addr s r m u e
              simp only [Words.«dhcp-opt-one», Words.«dhcp-opt-one».code, thread, run]
              generalize Words.«n32@» = N32 at hn ⊢
              simp [forth, optLeaseA, h53, h1, h3, h54, h51, hl, hn]
            · refine ⟨m, by simp [forth, h53, h1, h3, h54, h51, hl], fun _ _ => rfl⟩
          · refine ⟨m, by simp [forth, h53, h1, h3, h54, h51], fun _ _ => rfl⟩

private theorem slt_0_iff {x : Cell} (hx : x.toNat < 2 ^ 63) :
    BitVec.slt 0#64 x = decide (0 < x.toNat) := by
  have h1 : (0#64 : Cell).toInt = 0 := by decide
  have h2 : x.toInt = x.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  simp only [BitVec.slt, h1, h2]
  exact decide_eq_decide.mpr (by omega)

private theorem slt_2_iff {x : Cell} (hx : x.toNat < 2 ^ 63) :
    BitVec.slt x 2#64 = decide (x.toNat < 2) := by
  have h1 : (2#64 : Cell).toInt = 2 := by decide
  have h2 : x.toInt = x.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  simp only [BitVec.slt, h1, h2]
  exact decide_eq_decide.mpr (by omega)

private theorem slt_len_iff {a b : Cell} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    BitVec.slt a b = decide (a.toNat < b.toNat) := by
  have h1 : a.toInt = a.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have h2 : b.toInt = b.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  simp only [BitVec.slt, h1, h2]
  exact decide_eq_decide.mpr (by omega)

set_option maxHeartbeats 8000000 in
/-- Termination & frame of `dhcp-parse-opts`'s loop (from PC 15): for ANY memory
and ANY non-negative `len ≤ n < 2^63`, terminates in at most `n` rounds and writes
ONLY the five `dhcp-opt-*` cells. -/
theorem dhcp_parse_loop_ends (n : Nat) :
    ∀ (addr len : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat),
      len.toNat ≤ n → len.toNat < 2 ^ 63 →
      ∃ k m', run Words.«dhcp-parse-opts».code k 15 ⟨len :: addr :: s, r, m, u, e⟩ =
        .ok ⟨s, r, m', u, e⟩ ∧ ∀ x, OutsideOpts x → m' x = m x := by
  induction n with
  | zero =>
    intro addr len s r m u e hle hlt
    have hz : len.toNat = 0 := by omega
    have hgt : BitVec.slt 0#64 len = false := by rw [slt_0_iff hlt]; simp [hz]
    refine ⟨10, m, ?_, fun _ _ => rfl⟩
    simp [Words.«dhcp-parse-opts».code, forth, hgt]
  | succ n ih =>
    intro addr len s r m u e hle hlt
    by_cases hz : len.toNat = 0
    · have hgt : BitVec.slt 0#64 len = false := by rw [slt_0_iff hlt]; simp [hz]
      refine ⟨10, m, ?_, fun _ _ => rfl⟩
      simp [Words.«dhcp-parse-opts».code, forth, hgt]
    · have hgt : BitVec.slt 0#64 len = true := by rw [slt_0_iff hlt]; simp; omega
      by_cases hc0 : rd m addr 1 = 0#64
      · have hlen' : (len - 1#64).toNat = len.toNat - 1 := by bv_omega
        obtain ⟨k, m', hk, hfr⟩ := ih (addr + 1#64) (len - 1#64) s r m u e (by omega) (by omega)
        refine ⟨k + 13, m', ?_, hfr⟩
        rw [show k + 13 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
        simp [Words.«dhcp-parse-opts».code, forth, hgt, hc0]
        simpa [Words.«dhcp-parse-opts».code, forth, BitVec.add_comm] using hk
      · by_cases hc255 : rd m addr 1 = 255#64
        · refine ⟨20, m, ?_, fun _ _ => rfl⟩
          simp [Words.«dhcp-parse-opts».code, forth, hgt, hc0, hc255]
        · by_cases hl2 : len.toNat < 2
          · have hlt2 : BitVec.slt len 2#64 = true := by rw [slt_2_iff hlt]; simp [hl2]
            refine ⟨25, wr m optTypeA 8 0#64, ?_, fun x hx => wr8_other m optTypeA 0#64 x hx.1⟩
            simp [Words.«dhcp-parse-opts».code, forth, optTypeA, hgt, hc0, hc255, hlt2]
          · have hlt2 : BitVec.slt len 2#64 = false := by rw [slt_2_iff hlt]; simp [hl2]
            have holen_lt : (rd m (addr + 1#64) 1).toNat < 256 := rd1_lt_256 m (addr + 1#64)
            have hstep_nat : (rd m (addr + 1#64) 1 + 2#64).toNat =
                (rd m (addr + 1#64) 1).toNat + 2 := by bv_omega
            have hstep_lt : (rd m (addr + 1#64) 1 + 2#64).toNat < 2 ^ 63 := by omega
            by_cases hov : len.toNat < (rd m (addr + 1#64) 1).toNat + 2
            · have hgtv : BitVec.slt len (rd m (addr + 1#64) 1 + 2#64) = true := by
                rw [slt_len_iff hlt hstep_lt]; simp [hstep_nat, hov]
              refine ⟨35, wr m optTypeA 8 0#64, ?_, fun x hx => wr8_other m optTypeA 0#64 x hx.1⟩
              simp [Words.«dhcp-parse-opts».code, forth, optTypeA, hgt, hc0, hc255, hlt2, hgtv]
            · have hgtv : BitVec.slt len (rd m (addr + 1#64) 1 + 2#64) = false := by
                rw [slt_len_iff hlt hstep_lt]; simp [hstep_nat, hov]
              obtain ⟨m1, hm1, hfr1⟩ := dhcp_opt_one_frame (addr + 2#64)
                (rd m (addr + 1#64) 1) (rd m addr 1)
                (len :: addr :: s) (rd m (addr + 1#64) 1 :: r) m u e
              have hlen' : (len - (rd m (addr + 1#64) 1 + 2#64)).toNat =
                  len.toNat - ((rd m (addr + 1#64) 1).toNat + 2) := by bv_omega
              obtain ⟨k, m2, hk, hfr2⟩ := ih
                (addr + (rd m (addr + 1#64) 1 + 2#64))
                (len - (rd m (addr + 1#64) 1 + 2#64)) s r m1 u e
                (by omega) (by omega)
              refine ⟨k + 40, m2, ?_, fun x hx => (hfr2 x hx).trans (hfr1 x hx)⟩
              rw [show k + 40 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
              simp only [Words.«dhcp-parse-opts».code] at hk ⊢
              generalize Words.«dhcp-opt-one» = OP at hm1 hk ⊢
              simp [forth, hgt, hc0, hc255, hlt2, hgtv, hm1]
              simpa [forth, BitVec.add_comm] using hk

set_option maxHeartbeats 4000000 in
/-- Full `dhcp-parse-opts` terminates for any non-negative `len < 2^63` and any memory,
and writes ONLY the five `dhcp-opt-*` cells. -/
theorem dhcp_parse_opts_ends (addr len : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hlt : len.toNat < 2 ^ 63) :
    ∃ m', Words.«dhcp-parse-opts» ⟨len :: addr :: s, r, m, u, e⟩ = .ok ⟨s, r, m', u, e⟩ ∧
      ∀ x, OutsideOpts x → m' x = m x := by
  let m0 := wr (wr (wr (wr (wr m optTypeA 8 0#64) optMaskA 8 0#64) optRouterA 8 0#64)
    optServerA 8 0#64) optLeaseA 8 0#64
  have hfr0 : ∀ x, OutsideOpts x → m0 x = m x := fun x hx => by
    simp only [m0]
    rw [wr8_other _ optLeaseA _ x hx.2.2.2.2,
        wr8_other _ optServerA _ x hx.2.2.2.1,
        wr8_other _ optRouterA _ x hx.2.2.1,
        wr8_other _ optMaskA _ x hx.2.1,
        wr8_other _ optTypeA _ x hx.1]
  obtain ⟨k, m', hk, hfr⟩ := dhcp_parse_loop_ends len.toNat addr len s r m0 u e (Nat.le_refl _) hlt
  refine ⟨m', ?_, fun x hx => (hfr x hx).trans (hfr0 x hx)⟩
  refine loopThread_eq _ _ (k + 15) _ ?_ (by simp [outOfFuel])
  rw [show k + 15 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simpa [Words.«dhcp-parse-opts».code, forth, optTypeA, optMaskA, optRouterA, optServerA, optLeaseA, m0] using hk

/-! ## 3. Hostile-Packet Isolation & State Machine (`dhcp-in`, `dhcp-apply`) -/

/-- In `dhcp-idle` (0), `dhcp-in` ignores every packet with zero memory changes. -/
theorem dhcp_in_idle_noop (data len : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hidle : rd m stateA 8 = 0#64) :
    Words.«dhcp-in» ⟨len :: data :: s, r, m, u, e⟩ = .ok ⟨s, r, m, u, e⟩ := by
  simp [forth, stateA, hidle]

/-- Any packet failing `dhcp-reply-ok?` leaves all memory unchanged. -/
theorem dhcp_in_bad_reply_noop (data len : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hnidle : rd m stateA 8 ≠ 0#64)
    (hbad : Words.«dhcp-reply-ok?» ⟨len :: data :: len :: data :: s, r, m, u, e⟩ =
      .ok ⟨0#64 :: len :: data :: s, r, m, u, e⟩) :
    Words.«dhcp-in» ⟨len :: data :: s, r, m, u, e⟩ = .ok ⟨s, r, m, u, e⟩ := by
  simp only [Words.«dhcp-in», Words.«dhcp-in».code, thread, run]
  generalize Words.«dhcp-reply-ok?» = RO at hbad ⊢
  simp [forth, stateA, hnidle, hbad]

/-- Lease clamping in `dhcp-apply`: default 3600 when 0, clamped to `[60, 86400]`. -/
def clampLease (raw : Cell) : Cell :=
  let v := if raw = 0#64 then 3600#64 else raw
  let v1 := if BitVec.slt v 60#64 then 60#64 else v
  if BitVec.slt 86400#64 v1 then 86400#64 else v1

theorem clampLease_bounds (raw : Cell) :
    60 ≤ (clampLease raw).toNat ∧ (clampLease raw).toNat ≤ 86400 := by
  unfold clampLease
  by_cases h0 : raw = 0#64
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    cases h1 : BitVec.slt raw 60#64
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : BitVec.slt 86400#64 raw
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : 60#64 ≤ raw ∧ raw ≤ 86400#64 := by bv_decide
        exact ⟨this.1, this.2⟩
      · simp
    · simp

/-- An address `x` lies outside all six 8-byte cells that `dhcp-apply` may write
(`my-ip`, `netmask`, `gateway`, `dhcp-lease`, `dhcp-renew-at`, `dhcp-state`). -/
def OutsideApply (x : Cell) : Prop :=
  8 ≤ (x - myIpA).toNat ∧
  8 ≤ (x - netmaskA).toNat ∧
  8 ≤ (x - gatewayA).toNat ∧
  8 ≤ (x - leaseA).toNat ∧
  8 ≤ (x - renewAtA).toNat ∧
  8 ≤ (x - stateA).toNat

set_option maxHeartbeats 4000000 in
/-- First half of `dhcp-apply` (PC 0..14): stores `yiaddr` in `my-ip` and conditionally
updates `netmask` and `gateway`, leaving at least 22 steps of fuel for PC 14..exit. -/
private theorem dhcp_apply_part1 (yiaddr : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (h_om_ip : 8 ≤ (optMaskA - myIpA).toNat ∧ 8 ≤ (myIpA - optMaskA).toNat)
    (h_or_ip : 8 ≤ (optRouterA - myIpA).toNat ∧ 8 ≤ (myIpA - optRouterA).toNat)
    (h_or_nm : 8 ≤ (optRouterA - netmaskA).toNat ∧ 8 ≤ (netmaskA - optRouterA).toNat) :
    let m1 := wr m myIpA 8 yiaddr
    let m2 := if rd m optMaskA 8 = 0#64 then m1 else wr m1 netmaskA 8 (rd m optMaskA 8)
    let m3 := if rd m optRouterA 8 = 0#64 then m2 else wr m2 gatewayA 8 (rd m optRouterA 8)
    ∃ k, 24 ≤ k ∧
      run Words.«dhcp-apply».code Words.«dhcp-apply».code.length 0 ⟨yiaddr :: s, r, m, u, e⟩ =
        run Words.«dhcp-apply».code k 14 ⟨s, r, m3, u, e⟩ := by
  intro m1 m2 m3
  have hlen : Words.«dhcp-apply».code.length = 38 := rfl
  rw [hlen]
  have h1 : rd m1 optMaskA 8 = rd m optMaskA 8 := rd_wr_other m myIpA optMaskA yiaddr h_om_ip.1 h_om_ip.2
  have h2 : rd m2 optRouterA 8 = rd m optRouterA 8 := by
    dsimp only [m2]; split
    · exact rd_wr_other m myIpA optRouterA yiaddr h_or_ip.1 h_or_ip.2
    · rw [rd_wr_other m1 netmaskA optRouterA _ h_or_nm.1 h_or_nm.2]
      exact rd_wr_other m myIpA optRouterA yiaddr h_or_ip.1 h_or_ip.2
  have step10 : ∀ k, rd m optMaskA 8 = 0#64 → rd m optRouterA 8 = 0#64 →
      run Words.«dhcp-apply».code (k + 10) 0 ⟨yiaddr :: s, r, m, u, e⟩ =
        run Words.«dhcp-apply».code k 14 ⟨s, r, m3, u, e⟩ := by
    intro k hm hr
    have h2' := h2; simp only [m2, m1, hm, ↓reduceIte] at h2'
    rw [show k + 10 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [Words.«dhcp-apply».code, forth, myIpA, optMaskA, optRouterA, m3, m2, m1, h1, h2', hm, hr]
  have step12a : ∀ k, rd m optMaskA 8 = 0#64 → rd m optRouterA 8 ≠ 0#64 →
      run Words.«dhcp-apply».code (k + 12) 0 ⟨yiaddr :: s, r, m, u, e⟩ =
        run Words.«dhcp-apply».code k 14 ⟨s, r, m3, u, e⟩ := by
    intro k hm hr
    have h2' := h2; simp only [m2, m1, hm, ↓reduceIte] at h2'
    rw [show k + 12 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [Words.«dhcp-apply».code, forth, myIpA, optMaskA, optRouterA, gatewayA, m3, m2, m1, h1, h2', hm, hr]
  have step12b : ∀ k, rd m optMaskA 8 ≠ 0#64 → rd m optRouterA 8 = 0#64 →
      run Words.«dhcp-apply».code (k + 12) 0 ⟨yiaddr :: s, r, m, u, e⟩ =
        run Words.«dhcp-apply».code k 14 ⟨s, r, m3, u, e⟩ := by
    intro k hm hr
    have h2' := h2; simp only [m2, m1, hm, ↓reduceIte] at h2'
    rw [show k + 12 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [Words.«dhcp-apply».code, forth, myIpA, optMaskA, netmaskA, optRouterA, m3, m2, m1, h1, h2', hm, hr]
  have step14 : ∀ k, rd m optMaskA 8 ≠ 0#64 → rd m optRouterA 8 ≠ 0#64 →
      run Words.«dhcp-apply».code (k + 14) 0 ⟨yiaddr :: s, r, m, u, e⟩ =
        run Words.«dhcp-apply».code k 14 ⟨s, r, m3, u, e⟩ := by
    intro k hm hr
    have h2' := h2; simp only [m2, m1, hm, ↓reduceIte] at h2'
    rw [show k + 14 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [Words.«dhcp-apply».code, forth, myIpA, optMaskA, netmaskA, optRouterA, gatewayA, m3, m2, m1, h1, h2', hm, hr]
  by_cases hm : rd m optMaskA 8 = 0#64 <;> by_cases hr : rd m optRouterA 8 = 0#64
  · exact ⟨28, by omega, step10 28 hm hr⟩
  · exact ⟨26, by omega, step12a 26 hm hr⟩
  · exact ⟨26, by omega, step12b 26 hm hr⟩
  · exact ⟨24, by omega, step14 24 hm hr⟩

set_option maxHeartbeats 4000000 in
/-- Second half of `dhcp-apply` (PC 14..end): clamps `dhcp-opt-lease` to `[60, 86400]`
(default 3600), stores `dhcp-lease`, schedules `dhcp-renew-at`, sets `dhcp-state := 3`. -/
private theorem dhcp_apply_part2 (k : Nat) (hk : 24 ≤ k) (s r : List Cell) (m3 : Mem) (u : Cell) (e : Nat)
    (dl : Cell) (e' : Nat) :
    let L := clampLease (rd m3 optLeaseA 8)
    let m4 := wr m3 leaseA 8 L
    Words.«deadline» ⟨((L >>> 1) * 1000#64) :: s, r, m4, u, e⟩ = .ok ⟨dl :: s, r, m4, u, e'⟩ →
    run Words.«dhcp-apply».code k 14 ⟨s, r, m3, u, e⟩ =
      .ok ⟨s, r, wr (wr m4 renewAtA 8 dl) stateA 8 3#64, u, e'⟩ := by
  intro L m4 hdl
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 24 := ⟨k - 24, by omega⟩
  rw [show j + 24 = j + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
    1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [Words.«dhcp-apply».code]
  generalize Words.«deadline» = DL at hdl ⊢
  by_cases hl0 : rd m3 optLeaseA 8 = 0#64
  · simp only [L, m4, clampLease, hl0, ↓reduceIte] at hdl ⊢
    have h60 : BitVec.slt 3600#64 60#64 = false := by decide
    have h86 : BitVec.slt 86400#64 3600#64 = false := by decide
    simp only [h60, h86, Bool.false_eq_true, ↓reduceIte] at hdl ⊢
    have hdl' : DL ⟨1800000#64 :: s, r, wr m3 leaseA 8 3600#64, u, e⟩ =
        .ok ⟨dl :: s, r, wr m3 leaseA 8 3600#64, u, e'⟩ := hdl
    simp [forth, optLeaseA, leaseA, renewAtA, stateA, hl0, hdl']
  · cases hs1 : BitVec.slt (rd m3 optLeaseA 8) 60#64
    · cases hs2 : BitVec.slt 86400#64 (rd m3 optLeaseA 8)
      · simp only [L, m4, clampLease, hl0, hs1, hs2, ↓reduceIte, Bool.false_eq_true] at hdl ⊢
        simp [forth, optLeaseA, leaseA, renewAtA, stateA, hl0, hs1, hs2, hdl]
      · simp only [L, m4, clampLease, hl0, hs1, hs2, ↓reduceIte, Bool.false_eq_true] at hdl ⊢
        have hdl' : DL ⟨43200000#64 :: s, r, wr m3 leaseA 8 86400#64, u, e⟩ =
            .ok ⟨dl :: s, r, wr m3 leaseA 8 86400#64, u, e'⟩ := hdl
        simp [forth, optLeaseA, leaseA, renewAtA, stateA, hl0, hs1, hs2, hdl']
    · simp only [L, m4, clampLease, hl0, hs1, ↓reduceIte] at hdl ⊢
      have h86 : BitVec.slt 86400#64 60#64 = false := by decide
      simp only [h86, Bool.false_eq_true, ↓reduceIte] at hdl ⊢
      have hdl' : DL ⟨30000#64 :: s, r, wr m3 leaseA 8 60#64, u, e⟩ =
          .ok ⟨dl :: s, r, wr m3 leaseA 8 60#64, u, e'⟩ := hdl
      simp [forth, optLeaseA, leaseA, renewAtA, stateA, hl0, hs1, hdl']

/-- `dhcp-apply` installs `yiaddr` into `my-ip`, conditionally updates `netmask` and
`gateway` when their options are non-zero, stores `clampLease (rd m optLeaseA 8)` into
`dhcp-lease`, schedules `dhcp-renew-at`, sets `dhcp-state := 3` (`dhcp-bound`), and
leaves every address satisfying `OutsideApply` (e.g. TCP pools/buckets, ARP cache,
UDP ports) completely untouched. -/
theorem dhcp_apply_exact (yiaddr : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (h_om_ip : 8 ≤ (optMaskA - myIpA).toNat ∧ 8 ≤ (myIpA - optMaskA).toNat)
    (h_or_ip : 8 ≤ (optRouterA - myIpA).toNat ∧ 8 ≤ (myIpA - optRouterA).toNat)
    (h_or_nm : 8 ≤ (optRouterA - netmaskA).toNat ∧ 8 ≤ (netmaskA - optRouterA).toNat)
    (h_ol_ip : 8 ≤ (optLeaseA - myIpA).toNat ∧ 8 ≤ (myIpA - optLeaseA).toNat)
    (h_ol_nm : 8 ≤ (optLeaseA - netmaskA).toNat ∧ 8 ≤ (netmaskA - optLeaseA).toNat)
    (h_ol_gw : 8 ≤ (optLeaseA - gatewayA).toNat ∧ 8 ≤ (gatewayA - optLeaseA).toNat)
    (dl : Cell) (e' : Nat) :
    let m1 := wr m myIpA 8 yiaddr
    let m2 := if rd m optMaskA 8 = 0#64 then m1 else wr m1 netmaskA 8 (rd m optMaskA 8)
    let m3 := if rd m optRouterA 8 = 0#64 then m2 else wr m2 gatewayA 8 (rd m optRouterA 8)
    let L := clampLease (rd m optLeaseA 8)
    let m4 := wr m3 leaseA 8 L
    Words.«deadline» ⟨((L >>> 1) * 1000#64) :: s, r, m4, u, e⟩ = .ok ⟨dl :: s, r, m4, u, e'⟩ →
    let m' := wr (wr m4 renewAtA 8 dl) stateA 8 3#64
    Words.«dhcp-apply» ⟨yiaddr :: s, r, m, u, e⟩ = .ok ⟨s, r, m', u, e'⟩ ∧
      ∀ x, OutsideApply x → m' x = m x := by
  intro m1 m2 m3 L m4 hdl m'
  have h3 : rd m3 optLeaseA 8 = rd m optLeaseA 8 := by
    have h2l : rd m2 optLeaseA 8 = rd m optLeaseA 8 := by
      dsimp only [m2]; split
      · exact rd_wr_other m myIpA optLeaseA yiaddr h_ol_ip.1 h_ol_ip.2
      · rw [rd_wr_other m1 netmaskA optLeaseA _ h_ol_nm.1 h_ol_nm.2]
        exact rd_wr_other m myIpA optLeaseA yiaddr h_ol_ip.1 h_ol_ip.2
    dsimp only [m3]; split
    · exact h2l
    · rw [rd_wr_other m2 gatewayA optLeaseA _ h_ol_gw.1 h_ol_gw.2]; exact h2l
  have hframe : ∀ x, OutsideApply x → m' x = m x := fun x hx => by
    dsimp only [m', m4, m3, m2, m1]
    rw [wr8_other _ stateA _ x hx.2.2.2.2.2,
        wr8_other _ renewAtA _ x hx.2.2.2.2.1,
        wr8_other _ leaseA _ x hx.2.2.2.1]
    split
    · split
      · exact wr8_other _ myIpA _ x hx.1
      · rw [wr8_other _ netmaskA _ x hx.2.1]; exact wr8_other _ myIpA _ x hx.1
    · rw [wr8_other _ gatewayA _ x hx.2.2.1]
      split
      · exact wr8_other _ myIpA _ x hx.1
      · rw [wr8_other _ netmaskA _ x hx.2.1]; exact wr8_other _ myIpA _ x hx.1
  refine ⟨?_, hframe⟩
  change run Words.«dhcp-apply».code Words.«dhcp-apply».code.length 0 ⟨yiaddr :: s, r, m, u, e⟩ = _
  obtain ⟨k, hk, hp1⟩ := dhcp_apply_part1 yiaddr s r m u e h_om_ip h_or_ip h_or_nm
  rw [hp1]
  have hp2 := dhcp_apply_part2 k hk s r m3 u e dl e'
  rw [h3] at hp2
  exact hp2 hdl

set_option maxHeartbeats 4000000 in
/-- `dhcp-in` on a valid reply with an invalid `yiaddr` (rejected by `dhcp-ip-ok?`)
in `dhcp-selecting` (OFFER) leaves `dhcp-state`, `my-ip`, `netmask`, and `gateway` untouched. -/
theorem dhcp_in_bad_yiaddr_offer (data len : Cell) (s r : List Cell) (m m1 : Mem) (u : Cell) (e : Nat)
    (hsel : rd m stateA 8 = 1#64)
    (hok : Words.«dhcp-reply-ok?» ⟨len :: data :: len :: data :: s, r, m, u, e⟩ =
      .ok ⟨18446744073709551615#64 :: len :: data :: s, r, m, u, e⟩)
    (hpo : Words.«dhcp-parse-opts» ⟨(len - 240#64) :: (data + 240#64) :: s,
      be32 m (data + 16#64) :: r, m, u, e⟩ = .ok ⟨s, be32 m (data + 16#64) :: r, m1, u, e⟩)
    (hoff : rd m1 optTypeA 8 = 2#64)
    (hst1 : rd m1 stateA 8 = 1#64)
    (hbadip : Words.«dhcp-ip-ok?» ⟨be32 m (data + 16#64) :: be32 m (data + 16#64) :: s, r, m1, u, e⟩ =
      .ok ⟨0#64 :: be32 m (data + 16#64) :: s, r, m1, u, e⟩) :
    Words.«dhcp-in» ⟨len :: data :: s, r, m, u, e⟩ = .ok ⟨s, r, m1, u, e⟩ := by
  have hn := n32_eval (data + 16#64) (len :: data :: s) r m u e
  simp only [Words.«dhcp-in», Words.«dhcp-in».code, thread, run]
  generalize Words.«dhcp-reply-ok?» = RO at hok ⊢
  generalize Words.«n32@» = N32 at hn ⊢
  generalize Words.«dhcp-parse-opts» = PO at hpo ⊢
  generalize Words.«dhcp-ip-ok?» = IO at hbadip ⊢
  simp [forth, stateA, optTypeA, hsel, hok, hn, hpo, hoff, hst1, hbadip, BitVec.add_comm]

set_option maxHeartbeats 4000000 in
/-- `dhcp-in` on a valid reply with an invalid `yiaddr` (rejected by `dhcp-ip-ok?`)
in `dhcp-requesting` (ACK) leaves `dhcp-state`, `my-ip`, `netmask`, and `gateway` untouched. -/
theorem dhcp_in_bad_yiaddr_ack (data len : Cell) (s r : List Cell) (m m1 : Mem) (u : Cell) (e : Nat)
    (hreq : rd m stateA 8 = 2#64)
    (hok : Words.«dhcp-reply-ok?» ⟨len :: data :: len :: data :: s, r, m, u, e⟩ =
      .ok ⟨18446744073709551615#64 :: len :: data :: s, r, m, u, e⟩)
    (hpo : Words.«dhcp-parse-opts» ⟨(len - 240#64) :: (data + 240#64) :: s,
      be32 m (data + 16#64) :: r, m, u, e⟩ = .ok ⟨s, be32 m (data + 16#64) :: r, m1, u, e⟩)
    (hack : rd m1 optTypeA 8 = 5#64)
    (hst1 : rd m1 stateA 8 = 2#64)
    (hbadip : Words.«dhcp-ip-ok?» ⟨be32 m (data + 16#64) :: be32 m (data + 16#64) :: s, r, m1, u, e⟩ =
      .ok ⟨0#64 :: be32 m (data + 16#64) :: s, r, m1, u, e⟩) :
    Words.«dhcp-in» ⟨len :: data :: s, r, m, u, e⟩ = .ok ⟨s, r, m1, u, e⟩ := by
  have hn := n32_eval (data + 16#64) (len :: data :: s) r m u e
  simp only [Words.«dhcp-in», Words.«dhcp-in».code, thread, run]
  generalize Words.«dhcp-reply-ok?» = RO at hok ⊢
  generalize Words.«n32@» = N32 at hn ⊢
  generalize Words.«dhcp-parse-opts» = PO at hpo ⊢
  generalize Words.«dhcp-ip-ok?» = IO at hbadip ⊢
  simp [forth, stateA, optTypeA, hreq, hok, hn, hpo, hack, hst1, hbadip, BitVec.add_comm]

set_option maxHeartbeats 4000000 in
/-- `dhcp-in` in `dhcp-requesting` on a valid NAK resets `dhcp-state` to `dhcp-idle` (0)
and leaves `my-ip`, `netmask`, and `gateway` untouched. -/
theorem dhcp_in_nak_resets (data len : Cell) (s r : List Cell) (m m1 : Mem) (u : Cell) (e : Nat)
    (hreq : rd m stateA 8 = 2#64)
    (hok : Words.«dhcp-reply-ok?» ⟨len :: data :: len :: data :: s, r, m, u, e⟩ =
      .ok ⟨18446744073709551615#64 :: len :: data :: s, r, m, u, e⟩)
    (hpo : Words.«dhcp-parse-opts» ⟨(len - 240#64) :: (data + 240#64) :: s,
      be32 m (data + 16#64) :: r, m, u, e⟩ = .ok ⟨s, be32 m (data + 16#64) :: r, m1, u, e⟩)
    (hnak : rd m1 optTypeA 8 = 6#64)
    (hst1 : rd m1 stateA 8 = 2#64) :
    Words.«dhcp-in» ⟨len :: data :: s, r, m, u, e⟩ =
      .ok ⟨s, r, wr m1 stateA 8 0#64, u, e⟩ := by
  have hn := n32_eval (data + 16#64) (len :: data :: s) r m u e
  simp only [Words.«dhcp-in», Words.«dhcp-in».code, thread, run]
  generalize Words.«dhcp-reply-ok?» = RO at hok ⊢
  generalize Words.«n32@» = N32 at hn ⊢
  generalize Words.«dhcp-parse-opts» = PO at hpo ⊢
  simp [forth, stateA, optTypeA, hreq, hok, hn, hpo, hnak, hst1, BitVec.add_comm]

set_option maxHeartbeats 4000000 in
/-- `dhcp-in` in `dhcp-requesting` on a valid ACK with valid `yiaddr` invokes `dhcp-apply`
on `yiaddr`. -/
theorem dhcp_in_ack_binds (data len : Cell) (s r : List Cell) (m m1 : Mem) (u : Cell) (e : Nat)
    (hreq : rd m stateA 8 = 2#64)
    (hok : Words.«dhcp-reply-ok?» ⟨len :: data :: len :: data :: s, r, m, u, e⟩ =
      .ok ⟨18446744073709551615#64 :: len :: data :: s, r, m, u, e⟩)
    (hpo : Words.«dhcp-parse-opts» ⟨(len - 240#64) :: (data + 240#64) :: s,
      be32 m (data + 16#64) :: r, m, u, e⟩ = .ok ⟨s, be32 m (data + 16#64) :: r, m1, u, e⟩)
    (hack : rd m1 optTypeA 8 = 5#64)
    (hst1 : rd m1 stateA 8 = 2#64)
    (hgoodip : Words.«dhcp-ip-ok?» ⟨be32 m (data + 16#64) :: be32 m (data + 16#64) :: s, r, m1, u, e⟩ =
      .ok ⟨18446744073709551615#64 :: be32 m (data + 16#64) :: s, r, m1, u, e⟩) :
    Words.«dhcp-in» ⟨len :: data :: s, r, m, u, e⟩ =
      Words.«dhcp-apply» ⟨be32 m (data + 16#64) :: s, r, m1, u, e⟩ := by
  have hn := n32_eval (data + 16#64) (len :: data :: s) r m u e
  simp only [Words.«dhcp-in», Words.«dhcp-in».code, thread, run]
  generalize Words.«dhcp-reply-ok?» = RO at hok ⊢
  generalize Words.«n32@» = N32 at hn ⊢
  generalize Words.«dhcp-parse-opts» = PO at hpo ⊢
  generalize Words.«dhcp-ip-ok?» = IO at hgoodip ⊢
  generalize Words.«dhcp-apply» = AP
  simp [forth, stateA, optTypeA, hreq, hok, hn, hpo, hack, hst1, hgoodip, BitVec.add_comm]
  cases AP ⟨be32 m (data + 16#64) :: s, r, m1, u, e⟩ <;> rfl

set_option maxHeartbeats 4000000 in
/-- `dhcp-in` in `dhcp-selecting` on a valid OFFER with valid `yiaddr` stores `yiaddr` in
`dhcp-offer-ip`, `dhcp-opt-server` in `dhcp-server-ip`, sets `dhcp-state := 2` (`dhcp-requesting`),
and runs `dhcp-build-request` followed by `dhcp-send`. -/
theorem dhcp_in_offer_transitions (data len : Cell) (s r : List Cell) (m m1 : Mem) (u : Cell) (e : Nat)
    (hsel : rd m stateA 8 = 1#64)
    (hok : Words.«dhcp-reply-ok?» ⟨len :: data :: len :: data :: s, r, m, u, e⟩ =
      .ok ⟨18446744073709551615#64 :: len :: data :: s, r, m, u, e⟩)
    (hpo : Words.«dhcp-parse-opts» ⟨(len - 240#64) :: (data + 240#64) :: s,
      be32 m (data + 16#64) :: r, m, u, e⟩ = .ok ⟨s, be32 m (data + 16#64) :: r, m1, u, e⟩)
    (hoff : rd m1 optTypeA 8 = 2#64)
    (hst1 : rd m1 stateA 8 = 1#64)
    (hgoodip : Words.«dhcp-ip-ok?» ⟨be32 m (data + 16#64) :: be32 m (data + 16#64) :: s, r, m1, u, e⟩ =
      .ok ⟨18446744073709551615#64 :: be32 m (data + 16#64) :: s, r, m1, u, e⟩)
    (reqLen : Cell) (m2 : Mem) (e2 : Nat)
    (hbr :
      let m' := wr (wr (wr m1 offerIpA 8 (be32 m (data + 16#64)))
        serverIpA 8 (rd (wr m1 offerIpA 8 (be32 m (data + 16#64))) optServerA 8)) stateA 8 2#64
      Words.«dhcp-build-request» ⟨s, r, m', u, e⟩ = .ok ⟨reqLen :: s, r, m2, u, e2⟩) :
    Words.«dhcp-in» ⟨len :: data :: s, r, m, u, e⟩ =
      Words.«dhcp-send» ⟨reqLen :: s, r, m2, u, e2⟩ := by
  have hn := n32_eval (data + 16#64) (len :: data :: s) r m u e
  simp only [Words.«dhcp-in», Words.«dhcp-in».code, thread, run]
  generalize Words.«dhcp-reply-ok?» = RO at hok ⊢
  generalize Words.«n32@» = N32 at hn ⊢
  generalize Words.«dhcp-parse-opts» = PO at hpo ⊢
  generalize Words.«dhcp-ip-ok?» = IO at hgoodip ⊢
  generalize Words.«dhcp-build-request» = BR at hbr ⊢
  generalize Words.«dhcp-send» = DS
  simp [forth, stateA, optTypeA, offerIpA, serverIpA, optServerA, hsel, hok, hn, hpo, hoff, hst1,
    hgoodip, hbr, BitVec.add_comm]
  cases DS ⟨reqLen :: s, r, m2, u, e2⟩ <;> rfl

/-! ## 4. Outgoing Packet Framing (`dhcp-build-discover`, `dhcp-build-request`) -/

theorem dhcp_opt1_ptr (b code p : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ m', Words.«dhcp-opt1!» ⟨p :: code :: b :: s, r, m, u, e⟩ =
      .ok ⟨(p + 3#64) :: s, r, m', u, e⟩ := by
  simp [forth]
  have h : p + 1#64 + 1#64 + 1#64 = p + 3#64 := by bv_decide
  rw [h]

theorem dhcp_opt4_ptr (v code p : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ m', Words.«dhcp-opt4!» ⟨p :: code :: v :: s, r, m, u, e⟩ =
      .ok ⟨(p + 6#64) :: s, r, m', u, e⟩ := by
  simp [forth]
  have h : p + 1#64 + 1#64 + 4#64 = p + 6#64 := by bv_decide
  rw [h]

theorem dhcp_prl_ptr (p : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ m', Words.«dhcp-prl!» ⟨p :: s, r, m, u, e⟩ =
      .ok ⟨(p + 4#64) :: s, r, m', u, e⟩ := by
  simp [forth]
  have h : p + 1#64 + 1#64 + 1#64 + 1#64 = p + 4#64 := by bv_decide
  rw [h]

theorem dhcp_end_len (p : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ m', Words.«dhcp-end!» ⟨p :: s, r, m, u, e⟩ =
      .ok ⟨(p + 1#64 - bufA) :: s, r, m', u, e⟩ := by
  simp only [forth, bufA]
  exact ⟨_, rfl⟩

set_option maxHeartbeats 4000000 in
/-- `dhcp-build-discover` returns exact length `248`. -/
theorem dhcp_build_discover_len (s r : List Cell) (m m0 : Mem) (u : Cell) (e : Nat)
    (hih : Words.«dhcp-init-hdr» ⟨s, r, m, u, e⟩ = .ok ⟨s, r, m0, u, e⟩) :
    ∃ m', Words.«dhcp-build-discover» ⟨s, r, m, u, e⟩ = .ok ⟨248#64 :: s, r, m', u, e⟩ := by
  obtain ⟨m1, h1⟩ := dhcp_opt1_ptr 1#64 53#64 (bufA + 240#64) s r m0 u e
  obtain ⟨m2, h2⟩ := dhcp_prl_ptr (bufA + 240#64 + 3#64) s r m1 u e
  obtain ⟨m3, h3⟩ := dhcp_end_len (bufA + 240#64 + 3#64 + 4#64) s r m2 u e
  refine ⟨m3, ?_⟩
  simp only [Words.«dhcp-build-discover», Words.«dhcp-build-discover».code, thread, run]
  generalize Words.«dhcp-init-hdr» = IH at hih ⊢
  generalize Words.«dhcp-opt1!» = O1 at h1 ⊢
  generalize Words.«dhcp-prl!» = PR at h2 ⊢
  generalize Words.«dhcp-end!» = EN at h3 ⊢
  simp [forth, bufA, hih, h1, h2, h3]
  bv_decide

set_option maxHeartbeats 4000000 in
/-- `dhcp-build-request` returns exact length `254` (when `dhcp-server-ip = 0`)
or `260` (when `dhcp-server-ip ≠ 0`), both strictly within the 300-byte `dhcp-buf`. -/
theorem dhcp_build_request_len (s r : List Cell) (m m0 : Mem) (u : Cell) (e : Nat)
    (hih : Words.«dhcp-init-hdr» ⟨s, r, m, u, e⟩ = .ok ⟨s, r, m0, u, e⟩) :
    ∃ m' len, Words.«dhcp-build-request» ⟨s, r, m, u, e⟩ = .ok ⟨len :: s, r, m', u, e⟩ ∧
      (len = 254#64 ∨ len = 260#64) := by
  obtain ⟨m1, h1⟩ := dhcp_opt1_ptr 3#64 53#64 (bufA + 240#64) s r m0 u e
  obtain ⟨m2, h2⟩ := dhcp_opt4_ptr (rd m1 offerIpA 8) 50#64 (bufA + 240#64 + 3#64) s r m1 u e
  by_cases hs : rd m2 serverIpA 8 = 0#64
  · obtain ⟨m3, h3⟩ := dhcp_prl_ptr (bufA + 240#64 + 3#64 + 6#64) s r m2 u e
    obtain ⟨m4, h4⟩ := dhcp_end_len (bufA + 240#64 + 3#64 + 6#64 + 4#64) s r m3 u e
    refine ⟨m4, 254#64, ?_, Or.inl rfl⟩
    simp only [Words.«dhcp-build-request», Words.«dhcp-build-request».code, thread, run]
    generalize Words.«dhcp-init-hdr» = IH at hih ⊢
    generalize Words.«dhcp-opt1!» = O1 at h1 ⊢
    generalize Words.«dhcp-opt4!» = O4 at h2 ⊢
    generalize Words.«dhcp-prl!» = PR at h3 ⊢
    generalize Words.«dhcp-end!» = EN at h4 ⊢
    simp [forth, bufA, offerIpA, serverIpA, hih, h1, h2, hs, h3, h4]
    bv_decide
  · obtain ⟨m3, h3⟩ := dhcp_opt4_ptr (rd m2 serverIpA 8) 54#64 (bufA + 240#64 + 3#64 + 6#64) s r m2 u e
    obtain ⟨m4, h4⟩ := dhcp_prl_ptr (bufA + 240#64 + 3#64 + 6#64 + 6#64) s r m3 u e
    obtain ⟨m5, h5⟩ := dhcp_end_len (bufA + 240#64 + 3#64 + 6#64 + 6#64 + 4#64) s r m4 u e
    refine ⟨m5, 260#64, ?_, Or.inr rfl⟩
    simp only [Words.«dhcp-build-request», Words.«dhcp-build-request».code, thread, run]
    generalize Words.«dhcp-init-hdr» = IH at hih ⊢
    generalize Words.«dhcp-opt1!» = O1 at h1 ⊢
    generalize Words.«dhcp-opt4!» = O4 at h2 h3 ⊢
    generalize Words.«dhcp-prl!» = PR at h4 ⊢
    generalize Words.«dhcp-end!» = EN at h5 ⊢
    simp [forth, bufA, offerIpA, serverIpA, hih, h1, h2, hs, h3, h4, h5]
    bv_decide

end OS4.Dhcp
