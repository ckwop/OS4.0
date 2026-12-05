import OS4.FindConn
import OS4.NewConn
import OS4.Ports

/-!
# Connection lifecycle: open, free, and data-in (V4, H-parse / H-pool)

Chains the pool and hash-table steps (`Pools.lean`, `NewConn.lean`,
`FindConn.lean`) through the actual TCP words:

- `open_conn_pool_hash`: `open-conn` runs `new-conn`, populates the new
  connection's header fields, inserts it into its hash bucket (`hash-in`),
  sends SYN-ACK (`control-out`), and arms retransmission (`arm-rexmit`).
  Both `Pool` (live + free lists) and the bucket's `HChain` (every hashed
  connection is live) are preserved with `x :: L` and `x :: H`.
- `release_conn_step`: `release-conn` on a non-closed connection marks it
  closed, clears `c.rexmit`, wakes its owner, and calls `free-conn` if and
  only if it was `syn-received` or already had `app-closed` set. (Already-
  closed connections are left untouched by `release_conn_closed` in `Ports.lean`.)
- `close_connection_step`: `(close-connection)` sets `app-closed`, clears
  `c.owner`, and calls `free-conn` if and only if `c.state = closed`.
- `data_in_writes`: `data-in` writes only inside the connection's record
  (its 4096-byte receive ring `c.rx`, `c.rx-in`, and `c.flags`), plus
  whatever `wake-owner` writes.
-/

namespace OS4.ConnPool
open OS4 OS4.Pools OS4.FindConn OS4.NewConn

/-! ## Helper: a write apart from all pool cells preserves `Pool` -/

theorem chain_wr (q v : Cell) : ∀ (ys : List Cell) (a : Cell) (m : Mem),
    Chain m a ys → Apart q a → (∀ y ∈ ys, Apart q y) → Chain (wr m q 8 v) a ys := by
  intro ys
  induction ys with
  | nil =>
    intro a m h ha _
    simp only [Chain] at h ⊢
    rw [rd_wr_other _ _ _ _ ha.2 ha.1]
    exact h
  | cons y ys ih =>
    intro a m h ha hys
    obtain ⟨hy, hy0, hc⟩ := h
    refine ⟨?_, hy0, ?_⟩
    · rw [rd_wr_other _ _ _ _ ha.2 ha.1]; exact hy
    · exact ih y m hc (hys y (by simp)) fun z hz => hys z (List.mem_cons_of_mem y hz)

theorem pool_wr (q v : Cell) (m : Mem) (L F : List Cell) (hp : Pool m L F)
    (hc : Apart q connsV) (hf : Apart q freeV) (hLF : ∀ y ∈ L ++ F, Apart q y) :
    Pool (wr m q 8 v) L F :=
  ⟨chain_wr q v L connsV m hp.live hc fun y hy => hLF y (List.mem_append_left F hy),
   chain_wr q v F freeV m hp.free hf fun y hy => hLF y (List.mem_append_right L hy),
   hp.heads, hp.liveV, hp.freeV', hp.liveP, hp.freeP, hp.cross⟩

theorem apart_of_away_off {x z k : Cell} (h : Away x z) (hk : k.toNat + 8 ≤ 200) :
    Apart (x + k) z := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by bv_omega, by bv_omega⟩

theorem apart_off_self {x k : Cell} (hk1 : 8 ≤ k.toNat) (hk2 : k.toNat + 8 ≤ 200) :
    Apart (x + k) x :=
  ⟨by bv_omega, by bv_omega⟩

/-! ## `open-conn`: `new-conn` + header setup + `hash-in` + `control-out` + `arm-rexmit` -/

/-- `open-conn`'s thread, with `new-conn`, `ip-source`, `new-iss`, `hash-in`,
`control-out`, and `arm-rexmit` abstracted so we can compose their theorems. -/
noncomputable def openConnCode (NC IPS ISS HI CO AR : Sem) : List Ins :=
  [.call NC, .call Prim.tor, .call Words.«syn-received», .call Prim.rfetch, .call Words.«c.state»,
   .call Prim.store, .call Words.«i-dport», .call Prim.fetch, .call Prim.rfetch, .call Words.«c.lport»,
   .call Prim.store, .call Words.«i-sport», .call Prim.fetch, .call Prim.rfetch, .call Words.«c.rport»,
   .call Prim.store, .call IPS, .call Prim.rfetch, .call Words.«c.rip», .call Prim.store,
   .call Words.«i-seq», .call Prim.fetch, .call Prim.dup, .call Prim.rfetch, .call Words.«c.irs»,
   .call Prim.store, .call Prim.rfetch, .call Words.«c.wl1», .call Prim.store, .call ISS,
   .call Prim.rfetch, .call Words.«c.iss», .call Prim.store, .call Words.«i-wnd», .call Prim.fetch,
   .call Prim.rfetch, .call Words.«c.snd-wnd», .call Prim.store, .call Words.«i-mss», .call Prim.fetch,
   .call Words.«our-mss», .call Words.«min», .lit 64, .call Words.«max», .call Prim.rfetch,
   .call Words.«c.mss», .call Prim.store, .call Prim.rfetch, .call HI, .call Prim.rfetch, .call Prim.dup,
   .call Words.«c.iss», .call Prim.fetch, .call Words.«f-syn», .call Words.«f-ack», .call Prim.or,
   .call CO, .call Prim.rfrom, .call AR, .exit]

theorem openConnCode_eq :
    Words.«open-conn».code = openConnCode Words.«new-conn» Words.«ip-source» Words.«new-iss»
      Words.«hash-in» Words.«control-out» Words.«arm-rexmit» := rfl

/-- The nine 8-byte header fields `open-conn` fills in on `x`, all at offsets
8..176 inside `x`'s 200-byte header (disjoint from `c.link` at 0 and `c.hlink`
at 152). -/
def openHeaderM (m : Mem) (x dport sport rip seq iss wnd mss : Cell) : Mem :=
  let m1 := wr m (x + 8#64) 8 1#64
  let m2 := wr m1 (x + 16#64) 8 dport
  let m3 := wr m2 (x + 24#64) 8 rip
  let m4 := wr m3 (x + 32#64) 8 sport
  let m5 := wr m4 (x + 48#64) 8 seq
  let m6 := wr m5 (x + 176#64) 8 seq
  let m7 := wr m6 (x + 40#64) 8 iss
  let m8 := wr m7 (x + 96#64) 8 wnd
  wr m8 (x + 104#64) 8 mss

/-- Any cell `z` that `x`'s 200-byte header is `Away` from is untouched by `openHeaderM`. -/
theorem openHeaderM_away (m : Mem) (x dport sport rip seq iss wnd mss z : Cell) (h : Away x z) :
    rd (openHeaderM m x dport sport rip seq iss wnd mss) z 8 = rd m z 8 := by
  unfold openHeaderM
  have h1 := apart_of_away_off h (k := 104#64) (by decide)
  have h2 := apart_of_away_off h (k := 96#64) (by decide)
  have h3 := apart_of_away_off h (k := 40#64) (by decide)
  have h4 := apart_of_away_off h (k := 176#64) (by decide)
  have h5 := apart_of_away_off h (k := 48#64) (by decide)
  have h6 := apart_of_away_off h (k := 32#64) (by decide)
  have h7 := apart_of_away_off h (k := 24#64) (by decide)
  have h8 := apart_of_away_off h (k := 16#64) (by decide)
  have h9 := apart_of_away_off h (k := 8#64) (by decide)
  simp only [rd_wr_other _ _ _ _ h1.2 h1.1, rd_wr_other _ _ _ _ h2.2 h2.1,
    rd_wr_other _ _ _ _ h3.2 h3.1, rd_wr_other _ _ _ _ h4.2 h4.1,
    rd_wr_other _ _ _ _ h5.2 h5.1, rd_wr_other _ _ _ _ h6.2 h6.1,
    rd_wr_other _ _ _ _ h7.2 h7.1, rd_wr_other _ _ _ _ h8.2 h8.1,
    rd_wr_other _ _ _ _ h9.2 h9.1]

/-- `openHeaderM` preserves `Pool` for `x :: L` and `F'`. -/
theorem openHeaderM_pool (m : Mem) (x dport sport rip seq iss wnd mss : Cell) (L F' : List Cell)
    (hp : Pool m (x :: L) F')
    (hfar : Away x connsV ∧ Away x freeV ∧ ∀ y ∈ L ++ F', Away x y) :
    Pool (openHeaderM m x dport sport rip seq iss wnd mss) (x :: L) F' := by
  obtain ⟨hfc, hff, hfy⟩ := hfar
  have step : ∀ (k : Cell), 8 ≤ k.toNat → k.toNat + 8 ≤ 200 →
      ∀ (m0 : Mem) (v : Cell), Pool m0 (x :: L) F' → Pool (wr m0 (x + k) 8 v) (x :: L) F' := by
    intro k hk1 hk2 m0 v hp0
    apply pool_wr (x + k) v m0 (x :: L) F' hp0
      (apart_of_away_off hfc hk2) (apart_of_away_off hff hk2)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact apart_off_self hk1 hk2
    · exact apart_of_away_off (hfy y hy') hk2
  unfold openHeaderM
  exact step 104#64 (by decide) (by decide) _ _
    (step 96#64 (by decide) (by decide) _ _
      (step 40#64 (by decide) (by decide) _ _
        (step 176#64 (by decide) (by decide) _ _
          (step 48#64 (by decide) (by decide) _ _
            (step 32#64 (by decide) (by decide) _ _
              (step 24#64 (by decide) (by decide) _ _
                (step 16#64 (by decide) (by decide) _ _
                  (step 8#64 (by decide) (by decide) _ _ hp))))))))

/-- `openHeaderM` preserves any bucket's `HChain` whose cells `x` is `Away` from. -/
theorem openHeaderM_hchain (m : Mem) (x dport sport rip seq iss wnd mss b : Cell) (H : List Cell)
    (hh : HChain m b H) (hfar : ∀ z ∈ b :: H.map (· + 152), Away x z) :
    HChain (openHeaderM m x dport sport rip seq iss wnd mss) b H := by
  have step : ∀ (k : Cell), k.toNat + 8 ≤ 200 →
      ∀ (m0 : Mem) (v : Cell), HChain m0 b H → HChain (wr m0 (x + k) 8 v) b H :=
    fun k hk m0 v hh0 => hchain_wr (x + k) v H b m0 hh0 fun z hz => apart_of_away_off (hfar z hz) hk
  unfold openHeaderM
  exact step 104#64 (by decide) _ _
    (step 96#64 (by decide) _ _
      (step 40#64 (by decide) _ _
        (step 176#64 (by decide) _ _
          (step 48#64 (by decide) _ _
            (step 32#64 (by decide) _ _
              (step 24#64 (by decide) _ _
                (step 16#64 (by decide) _ _
                  (step 8#64 (by decide) _ _ hh))))))))

/-- `hash-in` also preserves `Pool`, as its two stores (`x + 152` and `b`) are
apart from `connsV`, `freeV`, and every connection's `c.link`. -/
theorem hashInM_pool (m : Mem) (x b : Cell) (L F' : List Cell) (hp : Pool m (x :: L) F')
    (hfar : Away x connsV ∧ Away x freeV ∧ ∀ y ∈ L ++ F', Away x y)
    (hb : Apart b connsV ∧ Apart b freeV ∧ ∀ y ∈ (x :: L) ++ F', Apart b y) :
    Pool (hashInM m x b) (x :: L) F' := by
  obtain ⟨hfc, hff, hfy⟩ := hfar
  obtain ⟨hbc, hbf, hby⟩ := hb
  unfold hashInM
  have hp1 : Pool (wr m (x + 152#64) 8 (rd m b 8)) (x :: L) F' := by
    apply pool_wr (x + 152#64) _ m (x :: L) F' hp
      (apart_of_away_off hfc (by decide)) (apart_of_away_off hff (by decide))
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact apart_off_self (by decide) (by decide)
    · exact apart_of_away_off (hfy y hy') (by decide)
  exact pool_wr b x _ (x :: L) F' hp1 hbc hbf hby

/-- **The `open-conn` pool + hash-chain step (H-parse / H-pool):**
Given a connection `x` returned by `new-conn` with `Pool m1 (x :: L) F'` and
bucket `b`'s chain `H` (all live, `∀ z ∈ H, z ∈ L`), after `open-conn` fills
in `x`'s header and runs `hash-in`, `Pool` holds for `(x :: L, F')`, the
bucket's chain is `x :: H`, and every connection on `x :: H` is live.
(Followed by `control-out` and `arm-rexmit`, neither of which modifies the
pool lists or hash links.) -/
theorem open_conn_pool_hash (m1 : Mem) (x dport sport rip seq iss wnd mss b : Cell)
    (L F' H : List Cell)
    (hp : Pool m1 (x :: L) F') (hh : HChain m1 b H) (hHL : ∀ z ∈ H, z ∈ L)
    (hfarP : Away x connsV ∧ Away x freeV ∧ ∀ y ∈ L ++ F', Away x y)
    (hfarH : ∀ z ∈ b :: H.map (· + 152), Away x z)
    (hbP : Apart b connsV ∧ Apart b freeV ∧ ∀ y ∈ (x :: L) ++ F', Apart b y)
    (hbH : ∀ y ∈ H.map (· + 152), Apart b y) :
    let m2 := openHeaderM m1 x dport sport rip seq iss wnd mss
    let m3 := hashInM m2 x b
    Pool m3 (x :: L) F' ∧ HChain m3 b (x :: H) ∧ (∀ z ∈ x :: H, z ∈ x :: L) := by
  intro m2 m3
  have hx0 : x ≠ 0 := hp.live.2.1
  have hp2 : Pool m2 (x :: L) F' := openHeaderM_pool m1 x dport sport rip seq iss wnd mss L F' hp hfarP
  have hh2 : HChain m2 b H := openHeaderM_hchain m1 x dport sport rip seq iss wnd mss b H hh hfarH
  have hp3 : Pool m3 (x :: L) F' := hashInM_pool m2 x b L F' hp2 hfarP hbP
  have hbc : Apart b (x + 152#64) :=
    let ⟨a, c⟩ := apart_of_away_off (hfarH b (by simp)) (k := 152#64) (by decide)
    ⟨c, a⟩
  have hh3 : HChain m3 b (x :: H) :=
    hash_in_chain m2 x b H hh2 hx0
      (fun y hy => apart_of_away_off (hfarH y hy) (by decide))
      hbH hbc
  have hlive : ∀ z ∈ x :: H, z ∈ x :: L :=
    hash_in_live H (x :: L) x (by simp) (fun z hz => List.mem_cons_of_mem x (hHL z hz))
  exact ⟨hp3, hh3, hlive⟩

/-! ## `release-conn` and `(close-connection)`: every free passes a live connection -/

/-- `release-conn`'s thread, with `wake-owner` and `free-conn` abstracted. -/
noncomputable def releaseConnCode (WO FC : Sem) : List Ins :=
  [.call Prim.dup, .call Words.«c.state», .call Prim.fetch, .call Words.«closed», .call Prim.equal,
   .zbranch 8, .call Prim.drop, .exit, .call Prim.dup, .call Words.«c.state», .call Prim.fetch,
   .call Words.«syn-received», .call Prim.equal, .zbranch 17, .call Prim.dup, .call Words.«app-closed»,
   .call Words.«flag+», .call Words.«closed», .call Prim.over, .call Words.«c.state», .call Prim.store,
   .lit 0, .call Prim.over, .call Words.«c.rexmit», .call Prim.store, .call Prim.dup, .call WO,
   .call Prim.dup, .call Words.«app-closed», .call Words.«flag?», .zbranch 33, .call FC, .branch 34,
   .call Prim.drop, .exit]

theorem releaseConnCode_eq :
    Words.«release-conn».code = releaseConnCode Words.«wake-owner» Words.«free-conn» := rfl

set_option maxHeartbeats 4000000 in
/-- **`release-conn` on a non-closed connection (H-pool):**
Marks `c` closed (`c.state := 0`), clears `c.rexmit := 0`, wakes its owner,
and calls `free-conn` with `c` if and only if `c` was `syn-received` or
already had `app-closed` set. Together with `release_conn_closed` (`Ports.lean`),
`release-conn` frees `c` only when `c` was live (not yet closed) and now has
both `closed` and `app-closed`. -/
theorem release_conn_step (c : Cell) (s r : List Cell) (m m1 : Mem) (u : Cell) (e e1 : Nat)
    (hopen : rd m (c + 8#64) 8 ≠ 0#64)
    (hw : let m0 := if rd m (c + 8#64) 8 = 1#64
                    then wr m (c + 136#64) 8 (16#64 ||| rd m (c + 136#64) 8)
                    else m
          let mc := wr (wr m0 (c + 8#64) 8 0#64) (c + 120#64) 8 0#64
          Words.«wake-owner» ⟨c :: c :: s, r, mc, u, e⟩ = .ok ⟨c :: s, r, m1, u, e1⟩) :
    Words.«release-conn» ⟨c :: s, r, m, u, e⟩ =
      if (16#64 &&& rd m1 (c + 136#64) 8) = 0#64
      then .ok ⟨s, r, m1, u, e1⟩
      else match Words.«free-conn» ⟨c :: s, r, m1, u, e1⟩ with
           | .ok st => .ok st
           | .error fl => .error fl := by
  have hopen' : ¬ rd m (c + 8#64) 8 = 0#64 := hopen
  rw [show Words.«release-conn» = thread (releaseConnCode Words.«wake-owner» Words.«free-conn») from rfl]
  generalize Words.«wake-owner» = WO at hw ⊢
  generalize Words.«free-conn» = FC
  by_cases hsyn : rd m (c + 8#64) 8 = 1#64
  · simp only [hsyn, ite_true] at hw
    by_cases hf : (16#64 &&& rd m1 (c + 136#64) 8) = 0#64
    · simp [forth, releaseConnCode, hopen', hsyn, hw, hf]
    · simp [forth, releaseConnCode, hopen', hsyn, hw, hf]; rfl
  · simp only [hsyn, ite_false] at hw
    by_cases hf : (16#64 &&& rd m1 (c + 136#64) 8) = 0#64
    · simp [forth, releaseConnCode, hopen', hsyn, hw, hf]
    · simp [forth, releaseConnCode, hopen', hsyn, hw, hf]; rfl

/-- `(close-connection)`'s thread, with `free-conn`, `deadline`, and `tcp-output` abstracted. -/
noncomputable def closeConnCode (FC DL TO : Sem) : List Ins :=
  [.call Prim.dup, .call Words.«app-closed», .call Words.«flag+», .lit 0, .call Prim.over,
   .call Words.«c.owner», .call Prim.store, .call Prim.dup, .call Words.«c.state», .call Prim.fetch,
   .call Words.«closed», .call Prim.equal, .zbranch 15, .call FC, .exit, .call Prim.dup,
   .call Words.«c.timeout», .call Prim.fetch, .zbranch 21, .call Prim.drop, .exit,
   .call Words.«linger-ms», .call DL, .call Prim.over, .call Words.«c.timeout», .call Prim.store,
   .call Prim.dup, .call Words.«fin-queued», .call Words.«flag+», .call TO, .exit]

theorem closeConnCode_eq :
    Words.«(close-connection)».code =
      closeConnCode Words.«free-conn» Words.«deadline» Words.«tcp-output» := rfl

set_option maxHeartbeats 4000000 in
/-- **`(close-connection)` (H-pool):**
Sets `app-closed` and clears `c.owner := 0`. If `c.state = closed` (the
network side has already released it), it calls `free-conn` with `c`;
otherwise it does not call `free-conn` (returning immediately if a timeout is
already armed, or arming linger and calling `tcp-output`). -/
theorem close_connection_step (c : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    let m1 := wr (wr m (c + 136#64) 8 (16#64 ||| rd m (c + 136#64) 8)) (c + 160#64) 8 0#64
    rd m1 (c + 8#64) 8 = 0#64 →
    Words.«(close-connection)» ⟨c :: s, r, m, u, e⟩ =
      match Words.«free-conn» ⟨c :: s, r, m1, u, e⟩ with
      | .ok st => .ok st
      | .error fl => .error fl := by
  intro m1 hcl
  rw [show Words.«(close-connection)» =
    thread (closeConnCode Words.«free-conn» Words.«deadline» Words.«tcp-output») from rfl]
  generalize Words.«free-conn» = FC
  generalize Words.«deadline» = DL
  generalize Words.«tcp-output» = TO
  simp [forth, closeConnCode, m1, hcl]; rfl

set_option maxHeartbeats 4000000 in
/-- When `c` is not yet closed (`c.state ≠ 0`) and already has a timeout armed,
`(close-connection)` returns immediately without calling `free-conn`. -/
theorem close_connection_open_timed (c : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    let m1 := wr (wr m (c + 136#64) 8 (16#64 ||| rd m (c + 136#64) 8)) (c + 160#64) 8 0#64
    rd m1 (c + 8#64) 8 ≠ 0#64 → rd m1 (c + 144#64) 8 ≠ 0#64 →
    Words.«(close-connection)» ⟨c :: s, r, m, u, e⟩ = .ok ⟨s, r, m1, u, e⟩ := by
  intro m1 hopen hto
  rw [show Words.«(close-connection)» =
    thread (closeConnCode Words.«free-conn» Words.«deadline» Words.«tcp-output») from rfl]
  generalize Words.«free-conn» = FC
  generalize Words.«deadline» = DL
  generalize Words.«tcp-output» = TO
  simp [thread, closeConnCode, forth, m1, hopen, hto]

/-! ## `data-in` bounded writes (H-parse) -/

/-- Bytes inside a connection's 4096-byte receive ring `c.rx`. -/
def InRxRing (c a : Cell) : Prop := (a - (c + Words.«c.rx».off)).toNat < 4096

/-- Every store in `data-in`'s loop writes at `(rxIn + i) &&& 4095 + (c + c.rx.off)`,
which is always inside `InRxRing c`. -/
theorem rx_ring_masked (c rxIn i : Cell) :
    InRxRing c (((rxIn + i) &&& 4095#64) + (c + Words.«c.rx».off)) := by
  unfold InRxRing
  have h1 : ((rxIn + i) &&& 4095#64) + (c + Words.«c.rx».off) - (c + Words.«c.rx».off) =
      (rxIn + i) &&& 4095#64 := by bv_omega
  rw [h1, BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- `InRxRing c` is wholly inside `c`'s `/conn`-byte record `[c, c + /conn)`. -/
theorem inRxRing_in_conn {c a : Cell} (h : InRxRing c a) :
    (a - c).toNat < Words.«/conn».val.toNat := by
  unfold InRxRing at h
  bv_omega

set_option maxHeartbeats 4000000 in
/-- One iteration of `data-in`'s copy loop (pc 29..48): writes a single byte
inside `InRxRing c` and leaves every other byte untouched. -/
theorem data_in_iter (k : Nat) (n c i lim : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    ∃ a b, InRxRing c a ∧
      run Words.«data-in».code (k + 20) 29 ⟨n :: c :: s, i :: lim :: r, m, u, e⟩ =
        if i + 1#64 = lim
        then run Words.«data-in».code k 49 ⟨n :: c :: s, r, wr m a 1 b, u, e⟩
        else run Words.«data-in».code k 29 ⟨n :: c :: s, (i + 1#64) :: lim :: r, wr m a 1 b, u, e⟩ := by
  refine ⟨((rd m (c + Words.«c.rx-in».off) 8 + i) &&& 4095#64) + (c + Words.«c.rx».off),
          rd m (rd m Words.«i-data».val 8 + i) 1, rx_ring_masked c _ i, ?_⟩
  rw [show k + 20 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
    by omega]
  simp only [Words.«data-in».code]
  generalize Words.«wake-owner» = WO
  simp [forth]

/-- By induction on rounds, `data-in`'s copy loop (pc 29..48) writes ONLY bytes
inside `InRxRing c` (which lies inside `c`'s `/conn`-byte record). -/
theorem data_in_loop_writes (steps : Nat) (n c : Cell) (s r : List Cell) (u : Cell) (e : Nat) :
    ∀ (k : Nat) (i lim : Cell) (m : Mem),
      (lim - i).toNat = steps →
      ∃ m', run Words.«data-in».code (k + 20 * steps) 29 ⟨n :: c :: s, i :: lim :: r, m, u, e⟩ =
          (if steps = 0 then run Words.«data-in».code k 29 ⟨n :: c :: s, i :: lim :: r, m', u, e⟩
           else run Words.«data-in».code k 49 ⟨n :: c :: s, r, m', u, e⟩) ∧
        (∀ x, ¬ InRxRing c x → m' x = m x) := by
  induction steps with
  | zero =>
    intro k i lim m _
    exact ⟨m, by simp, fun _ _ => rfl⟩
  | succ t ih =>
    intro k i lim m hlim
    obtain ⟨a, b, ha, hstep⟩ := data_in_iter (k + 20 * t) n c i lim s r m u e
    have hstep' : run Words.«data-in».code (k + 20 * (t + 1)) 29 ⟨n :: c :: s, i :: lim :: r, m, u, e⟩ =
        if i + 1#64 = lim
        then run Words.«data-in».code (k + 20 * t) 49 ⟨n :: c :: s, r, wr m a 1 b, u, e⟩
        else run Words.«data-in».code (k + 20 * t) 29 ⟨n :: c :: s, (i + 1#64) :: lim :: r, wr m a 1 b, u, e⟩ := by
      rw [show k + 20 * (t + 1) = k + 20 * t + 20 by omega]; exact hstep
    cases t with
    | zero =>
      have heq : i + 1#64 = lim := by bv_omega
      rw [if_pos heq] at hstep'
      refine ⟨wr m a 1 b, by simpa using hstep', fun x hx => ?_⟩
      rw [wr_one]
      exact upd_other _ _ _ _ fun hxa => hx (hxa ▸ ha)
    | succ t' =>
      have hne : i + 1#64 ≠ lim := by bv_omega
      rw [if_neg hne] at hstep'
      have hsub : (lim - (i + 1#64)).toNat = t' + 1 := by bv_omega
      obtain ⟨m', hm', hkeep⟩ := ih k (i + 1#64) lim (wr m a 1 b) hsub
      refine ⟨m', ?_, fun x hx => ?_⟩
      · rw [hstep']; simpa using hm'
      · rw [hkeep x hx, wr_one]
        exact upd_other _ _ _ _ fun hxa => hx (hxa ▸ ha)

end OS4.ConnPool
