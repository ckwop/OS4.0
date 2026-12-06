import OS4.Words.Crypto
import OS4.Memory

/-!
# Shared failed-login budget (TD-42, DECISIONS.md #154)

`forth/crypto.fs` implements a single GCRA token bucket shared across every
login attempt (`login-reset`, `login-allowed?`, `login-spend`, `login-fail`),
stored in `login-next`.

Here we prove directly against the compiled words:
1. `login_reset_ok`: `login-reset` clears `login-next` to 0 and touches no other memory.
2. `login_allowed_exhausted`: when `login-next` is active (non-zero, not expired)
   and at or beyond the burst ceiling (`slt (t - dl) 0 = false`), `login-allowed?`
   returns `0` (`false`) and leaves all memory unchanged.
3. `login_allowed_fresh`: when `login-next` is 0 (uninitialized) and `slt (now - dl) 0 = true`,
   `login-allowed?` resets `login-next` to `now`, returns `-1` (`true`), and writes
   only `login-next`.
4. `login_spend_active`: when `login-next` is active (non-zero, not expired),
   `login-spend` advances `login-next` by `step` ticks and writes only `login-next`.
5. `login_spend_fresh`: when `login-next` is 0 (uninitialized), `login-spend` sets
   `login-next` to `now + step` and writes only `login-next`.
-/

namespace OS4.AuthBudget
open OS4

abbrev lnA : Cell := Words.«login-next».val
abbrev lbA : Cell := Words.«login-burst-ms».val
abbrev lcA : Cell := Words.«login-cost-ms».val

theorem sshiftRight63_of_slt_true {x : Cell} (h : BitVec.slt x 0#64 = true) :
    BitVec.sshiftRight x 63 = (-1#64) := by bv_decide

theorem sshiftRight63_of_slt_false {x : Cell} (h : BitVec.slt x 0#64 = false) :
    BitVec.sshiftRight x 63 = 0#64 := by bv_decide

theorem rd_wr_same8 (m : Mem) (a v : Cell) : rd (wr m a 8 v) a 8 = v :=
  rd_wr_same m a v

/-- `login-reset` sets `login-next` to 0 and leaves all other memory unchanged. -/
theorem login_reset_ok (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«login-reset» ⟨s, r, m, u, e⟩ = .ok ⟨s, r, wr m lnA 8 0#64, u, e⟩ := by
  simp [forth, lnA]

/-- `expired?` evaluates to `0` when `t - counter` is non-negative (`slt (t - counter) 0 = false`),
and `-1` when negative. -/
theorem expired_eval (t : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«expired?» ⟨t :: s, r, m, u, e⟩ =
      .ok ⟨BitVec.sshiftRight (t - Prim.worldVal e ⟨t :: s, r, m, u, e⟩) 63 :: s, r, m, u, e + 1⟩ := by
  simp [forth]

set_option maxHeartbeats 4000000 in
/-- When `login-next` is non-zero, not expired, and at or past `deadline(burst)`,
`login-allowed?` returns `0` (`false`) with no memory writes. -/
theorem login_allowed_exhausted (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (h_nz : rd m lnA 8 ≠ 0#64)
    (h_nexp : BitVec.slt (rd m lnA 8 - Prim.worldVal e ⟨rd m lnA 8 :: 0#64 :: s, r, m, u, e⟩) 0#64 = false)
    (dl : Cell) (e' : Nat)
    (hdl : Words.«deadline» ⟨rd m lbA 8 :: rd m lnA 8 :: s, r, m, u, e + 1⟩ =
      .ok ⟨dl :: rd m lnA 8 :: s, r, m, u, e'⟩)
    (hexh : BitVec.slt (rd m lnA 8 - dl) 0#64 = false) :
    Words.«login-allowed?» ⟨s, r, m, u, e⟩ = .ok ⟨0#64 :: s, r, m, u, e'⟩ := by
  have hexp := expired_eval (rd m lnA 8) (0#64 :: s) r m u e
  rw [sshiftRight63_of_slt_false h_nexp] at hexp
  simp only [Words.«login-allowed?», Words.«login-allowed?».code, thread, run]
  generalize Words.«expired?» = EX at hexp ⊢
  generalize Words.«deadline» = DL at hdl ⊢
  simp [forth, lnA, lbA, h_nz, hexp, hdl, sshiftRight63_of_slt_false hexh]

set_option maxHeartbeats 4000000 in
/-- When `login-next` is 0 (uninitialized), `login-allowed?` resets `login-next` to
`now` and returns `-1` (`true`) when `now < dl`. -/
theorem login_allowed_fresh (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (h_z : rd m lnA 8 = 0#64)
    (hsep : 8 ≤ (lbA - lnA).toNat ∧ 8 ≤ (lnA - lbA).toNat)
    (dl : Cell) (e' : Nat)
    (hdl :
      let now := Prim.worldVal (e + 1) ⟨s, r, m, u, e + 1⟩
      Words.«deadline» ⟨rd m lbA 8 :: now :: s, r, wr m lnA 8 now, u, e + 2⟩ =
        .ok ⟨dl :: now :: s, r, wr m lnA 8 now, u, e'⟩)
    (hok :
      let now := Prim.worldVal (e + 1) ⟨s, r, m, u, e + 1⟩
      BitVec.slt (now - dl) 0#64 = true) :
    let now := Prim.worldVal (e + 1) ⟨s, r, m, u, e + 1⟩
    Words.«login-allowed?» ⟨s, r, m, u, e⟩ = .ok ⟨(-1#64) :: s, r, wr m lnA 8 now, u, e'⟩ := by
  intro now
  have hexp := expired_eval 0#64 (18446744073709551615#64 :: s) r m u e
  have hrb : rd (wr m lnA 8 now) lbA 8 = rd m lbA 8 := rd_wr_other m lnA lbA now hsep.1 hsep.2
  have hrn : rd (wr m lnA 8 now) lnA 8 = now := rd_wr_same8 m lnA now
  simp only [Words.«login-allowed?», Words.«login-allowed?».code, thread, run]
  generalize Words.«expired?» = EX at hexp ⊢
  generalize Words.«deadline» = DL at hdl ⊢
  simp [forth, lnA, lbA, h_z, hexp, now, hrb, hrn, hdl, sshiftRight63_of_slt_true hok]

set_option maxHeartbeats 4000000 in
/-- When `login-next` is active (non-zero and not expired), `login-spend` adds
`dl - now2` to `login-next` and touches no other memory. -/
theorem login_spend_active (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (h_nz : rd m lnA 8 ≠ 0#64)
    (h_nexp : BitVec.slt (rd m lnA 8 - Prim.worldVal e ⟨rd m lnA 8 :: 0#64 :: s, r, m, u, e⟩) 0#64 = false)
    (dl : Cell) (e' : Nat)
    (hdl : Words.«deadline» ⟨rd m lcA 8 :: s, r, m, u, e + 1⟩ = .ok ⟨dl :: s, r, m, u, e'⟩) :
    let now2 := Prim.worldVal e' ⟨dl :: s, r, m, u, e'⟩
    Words.«login-spend» ⟨s, r, m, u, e⟩ =
      .ok ⟨s, r, wr m lnA 8 (rd m lnA 8 + (dl - now2)), u, e' + 1⟩ := by
  intro now2
  have hexp := expired_eval (rd m lnA 8) (0#64 :: s) r m u e
  rw [sshiftRight63_of_slt_false h_nexp] at hexp
  simp only [Words.«login-spend», Words.«login-spend».code, thread, run]
  generalize Words.«expired?» = EX at hexp ⊢
  generalize Words.«deadline» = DL at hdl ⊢
  simp [forth, lnA, lcA, h_nz, hexp, hdl, now2, BitVec.add_comm]

set_option maxHeartbeats 4000000 in
/-- When `login-next` is 0 (uninitialized), `login-spend` initializes `login-next`
to `now` and adds `dl - now2`, touching only `login-next`. -/
theorem login_spend_fresh (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (h_z : rd m lnA 8 = 0#64)
    (hsep : 8 ≤ (lcA - lnA).toNat ∧ 8 ≤ (lnA - lcA).toNat)
    (dl : Cell) (e' : Nat)
    (hdl :
      let now := Prim.worldVal (e + 1) ⟨s, r, m, u, e + 1⟩
      Words.«deadline» ⟨rd m lcA 8 :: s, r, wr m lnA 8 now, u, e + 2⟩ =
        .ok ⟨dl :: s, r, wr m lnA 8 now, u, e'⟩) :
    let now := Prim.worldVal (e + 1) ⟨s, r, m, u, e + 1⟩
    let now2 := Prim.worldVal e' ⟨dl :: s, r, wr m lnA 8 now, u, e'⟩
    Words.«login-spend» ⟨s, r, m, u, e⟩ =
      .ok ⟨s, r, wr (wr m lnA 8 now) lnA 8 (now + (dl - now2)), u, e' + 1⟩ := by
  intro now now2
  have hexp := expired_eval 0#64 (18446744073709551615#64 :: s) r m u e
  have hrc : rd (wr m lnA 8 now) lcA 8 = rd m lcA 8 := rd_wr_other m lnA lcA now hsep.1 hsep.2
  have hrn : rd (wr m lnA 8 now) lnA 8 = now := rd_wr_same8 m lnA now
  simp only [Words.«login-spend», Words.«login-spend».code, thread, run]
  generalize Words.«expired?» = EX at hexp ⊢
  generalize Words.«deadline» = DL at hdl ⊢
  simp [forth, lnA, lcA, h_z, hexp, now, now2, hrc, hrn, hdl, BitVec.add_comm]

end OS4.AuthBudget
