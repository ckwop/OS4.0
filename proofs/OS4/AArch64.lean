import OS4.Machine
import OS4.Memory

/-!
# AArch64 ISA subset for V5 (primitives against the assembly)

Models the ~25 AArch64 instructions used by `arch/aarch64/prims.s` over the
same 64-bit `Cell` and byte-addressed `Mem` as `OS4.Machine`.

`tools/objdump2lean.py` extracts each primitive's `List A64.Ins` directly from
`aarch64-linux-gnu-objdump -d build/virt/kernel.o` into `OS4/AsmPrims.lean`.
`OS4/PrimAsm.lean` then proves that running each extracted instruction sequence
refines the corresponding `Prim.*` specification in `OS4.Machine`.
-/

namespace OS4.A64
open OS4

abbrev Reg := Fin 32

/-- ARMv8 condition codes used by `prims.s`. -/
inductive Cond where
  | eq | ne | lt | lo | hs
  deriving DecidableEq, Repr

/-- ARMv8 NZCV condition flags. -/
structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- Flags produced by `CMP a, b` / `SUBS rd, a, b` (ARMv8-A C6.2.309). -/
def subFlags (a b : Cell) : Flags :=
  let res := a - b
  { n := res.msb
    z := res == 0#64
    c := !(a.ult b)
    v := ((a ^^^ b) &&& (a ^^^ res)).msb }

def condHolds (f : Flags) : Cond → Bool
  | .eq => f.z
  | .ne => !f.z
  | .lt => f.n != f.v
  | .lo => !f.c
  | .hs => f.c

theorem condHolds_subFlags_eq (a b : Cell) : condHolds (subFlags a b) .eq = (a == b) := by
  unfold condHolds subFlags; bv_decide

theorem condHolds_subFlags_ne (a b : Cell) : condHolds (subFlags a b) .ne = (a != b) := by
  unfold condHolds subFlags; bv_decide

theorem condHolds_subFlags_lt (a b : Cell) : condHolds (subFlags a b) .lt = a.slt b := by
  unfold condHolds subFlags; bv_decide

theorem condHolds_subFlags_lo (a b : Cell) : condHolds (subFlags a b) .lo = a.ult b := by
  unfold condHolds subFlags; bv_decide

theorem condHolds_subFlags_hs (a b : Cell) : condHolds (subFlags a b) .hs = !a.ult b := by
  unfold condHolds subFlags; bv_decide

/-- AArch64 instructions used by the primitives in `arch/aarch64/prims.s`. -/
inductive Ins where
  -- Loads & stores (width in bytes: 1, 2, 4, or 8)
  | ldr (w : Nat) (rt rn : Reg) (off : Int)
  | ldrPre (w : Nat) (rt rn : Reg) (off : Int)
  | ldrPost (w : Nat) (rt rn : Reg) (off : Int)
  | ldrIdx (w : Nat) (rt rn rm : Reg) (sh : Nat)
  | str (w : Nat) (rt rn : Reg) (off : Int)
  | strPre (w : Nat) (rt rn : Reg) (off : Int)
  | strPost (w : Nat) (rt rn : Reg) (off : Int)
  | strIdx (w : Nat) (rt rn rm : Reg) (sh : Nat)
  -- Data processing
  | mov (rd rn : Reg)
  | movImm (rd : Reg) (imm : Cell)
  | mvn (rd rn : Reg)
  | add (rd rn rm : Reg)
  | addImm (rd rn : Reg) (imm : Cell)
  | sub (rd rn rm : Reg)
  | subImm (rd rn : Reg) (imm : Cell)
  | subsImm (rd rn : Reg) (imm : Cell)
  | mul (rd rn rm : Reg)
  | umulh (rd rn rm : Reg)
  | sdiv (rd rn rm : Reg)
  | msub (rd rn rm ra : Reg)
  | and (rd rn rm : Reg)
  | orr (rd rn rm : Reg)
  | orrImm (rd rn : Reg) (imm : Cell)
  | eor (rd rn rm : Reg)
  | lsl (rd rn rm : Reg)
  | lslImm (rd rn : Reg) (sh : Nat)
  | lsr (rd rn rm : Reg)
  | lsrImm (rd rn : Reg) (sh : Nat)
  | asrImm (rd rn : Reg) (sh : Nat)
  | extr (rd rn rm : Reg) (lsb : Nat)
  -- Compare & conditional select
  | cmp (rn rm : Reg)
  | cmpImm (rn : Reg) (imm : Cell)
  | csetm (rd : Reg) (cc : Cond)
  -- Branches (internal PC target or kernel error trap)
  | cbz (rt : Reg) (target : Nat)
  | cbzTrap (rt : Reg) (err : Err)
  | cbnz (rt : Reg) (target : Nat)
  | tbz (rt : Reg) (bit : Nat) (target : Nat)
  | bCond (cc : Cond) (target : Nat)
  | bCondTrap (cc : Cond) (err : Err)
  -- Load/store pair (64-bit)
  | ldp (rt1 rt2 rn : Reg) (off : Int)
  | stp (rt1 rt2 rn : Reg) (off : Int)
  -- 32-bit data processing (zero-extending result to 64 bits, ARMv8-A)
  | mov32 (rd rn : Reg)
  | rev32 (rd rn : Reg)
  | ror32 (rd rn : Reg) (sh : Nat)
  | eorRor32 (rd rn rm : Reg) (sh : Nat)
  | eorLsr32 (rd rn rm : Reg) (sh : Nat)
  | add32 (rd rn rm : Reg)
  | and32 (rd rn rm : Reg)
  | bic32 (rd rn rm : Reg)
  | eor32 (rd rn rm : Reg)
  -- Barriers & inner-interpreter dispatch (`ldr x8, [x19], #8; br x8`)
  | dmb
  | dsb
  | next
  deriving Repr

/-- Concrete AArch64 machine state. -/
structure State where
  regs : Reg → Cell
  mem : Mem
  flags : Flags

/-- Read a register (`x31` is `xzr`, always 0). -/
def getReg (st : State) (r : Reg) : Cell :=
  if r = 31 then 0#64 else st.regs r

/-- Write a register (`x31` discards writes). -/
def setReg (st : State) (r : Reg) (v : Cell) : State :=
  if r = 31 then st else { st with regs := fun r' => if r' = r then v else st.regs r' }

theorem getReg_setReg_same (st : State) (r : Reg) (v : Cell) (hr : r ≠ 31) :
    getReg (setReg st r v) r = v := by
  simp [getReg, setReg, hr]

theorem getReg_setReg_other (st : State) (r r' : Reg) (v : Cell) (hne : r' ≠ r) :
    getReg (setReg st r v) r' = getReg st r' := by
  by_cases h31 : r = 31 <;> simp [getReg, setReg, h31, hne]

/-- Result of executing one AArch64 instruction. -/
inductive StepRes where
  | cont (pc : Nat) (st : State)
  | done (st : State)
  | trap (err : Err) (st : State)

/-- 32-bit byte-reverse (`REV Wd, Wn`, ARMv8-A C6.2.250). -/
def rev32Val (w : BitVec 32) : BitVec 32 :=
  ((w &&& 0xff#32) <<< 24) |||
  (((w >>> 8) &&& 0xff#32) <<< 16) |||
  (((w >>> 16) &&& 0xff#32) <<< 8) |||
  ((w >>> 24) &&& 0xff#32)

/-- 32-bit right rotation (`ROR Wd, Wn, #sh`, `0 < sh < 32`). -/
def ror32Val (w : BitVec 32) (sh : Nat) : BitVec 32 :=
  (w >>> sh) ||| (w <<< (32 - sh))

/-- Single-instruction semantics. -/
def step (pc : Nat) (st : State) : Ins → StepRes
  | .ldr w rt rn off =>
    let addr := getReg st rn + BitVec.ofInt 64 off
    .cont (pc + 1) (setReg st rt (rd st.mem addr w))
  | .ldrPre w rt rn off =>
    let addr := getReg st rn + BitVec.ofInt 64 off
    let st1 := setReg st rn addr
    .cont (pc + 1) (setReg st1 rt (rd st1.mem addr w))
  | .ldrPost w rt rn off =>
    let addr := getReg st rn
    let v := rd st.mem addr w
    let st1 := setReg st rn (addr + BitVec.ofInt 64 off)
    .cont (pc + 1) (setReg st1 rt v)
  | .ldrIdx w rt rn rm sh =>
    let addr := getReg st rn + (getReg st rm <<< sh)
    .cont (pc + 1) (setReg st rt (rd st.mem addr w))
  | .str w rt rn off =>
    let addr := getReg st rn + BitVec.ofInt 64 off
    .cont (pc + 1) { st with mem := wr st.mem addr w (getReg st rt) }
  | .strPre w rt rn off =>
    let addr := getReg st rn + BitVec.ofInt 64 off
    let v := getReg st rt
    let st1 := setReg st rn addr
    .cont (pc + 1) { st1 with mem := wr st1.mem addr w v }
  | .strPost w rt rn off =>
    let addr := getReg st rn
    let v := getReg st rt
    let st1 := setReg st rn (addr + BitVec.ofInt 64 off)
    .cont (pc + 1) { st1 with mem := wr st1.mem addr w v }
  | .strIdx w rt rn rm sh =>
    let addr := getReg st rn + (getReg st rm <<< sh)
    .cont (pc + 1) { st with mem := wr st.mem addr w (getReg st rt) }
  | .mov rd rn =>
    .cont (pc + 1) (setReg st rd (getReg st rn))
  | .movImm rd imm =>
    .cont (pc + 1) (setReg st rd imm)
  | .mvn rd rn =>
    .cont (pc + 1) (setReg st rd (~~~ getReg st rn))
  | .add rd rn rm =>
    .cont (pc + 1) (setReg st rd (getReg st rn + getReg st rm))
  | .addImm rd rn imm =>
    .cont (pc + 1) (setReg st rd (getReg st rn + imm))
  | .sub rd rn rm =>
    .cont (pc + 1) (setReg st rd (getReg st rn - getReg st rm))
  | .subImm rd rn imm =>
    .cont (pc + 1) (setReg st rd (getReg st rn - imm))
  | .subsImm rd rn imm =>
    let a := getReg st rn
    let st1 := setReg st rd (a - imm)
    .cont (pc + 1) { st1 with flags := subFlags a imm }
  | .mul rd rn rm =>
    .cont (pc + 1) (setReg st rd (getReg st rn * getReg st rm))
  | .umulh rd rn rm =>
    let a := (getReg st rn).setWidth 128
    let b := (getReg st rm).setWidth 128
    .cont (pc + 1) (setReg st rd (((a * b) >>> 64).setWidth 64))
  | .sdiv rd rn rm =>
    .cont (pc + 1) (setReg st rd ((getReg st rn).sdiv (getReg st rm)))
  | .msub rd rn rm ra =>
    .cont (pc + 1) (setReg st rd (getReg st ra - getReg st rn * getReg st rm))
  | .and rd rn rm =>
    .cont (pc + 1) (setReg st rd (getReg st rn &&& getReg st rm))
  | .orr rd rn rm =>
    .cont (pc + 1) (setReg st rd (getReg st rn ||| getReg st rm))
  | .orrImm rd rn imm =>
    .cont (pc + 1) (setReg st rd (getReg st rn ||| imm))
  | .eor rd rn rm =>
    .cont (pc + 1) (setReg st rd (getReg st rn ^^^ getReg st rm))
  | .lsl rd rn rm =>
    .cont (pc + 1) (setReg st rd (getReg st rn <<< ((getReg st rm).toNat % 64)))
  | .lslImm rd rn sh =>
    .cont (pc + 1) (setReg st rd (getReg st rn <<< sh))
  | .lsr rd rn rm =>
    .cont (pc + 1) (setReg st rd (getReg st rn >>> ((getReg st rm).toNat % 64)))
  | .lsrImm rd rn sh =>
    .cont (pc + 1) (setReg st rd (getReg st rn >>> sh))
  | .asrImm rd rn sh =>
    .cont (pc + 1) (setReg st rd ((getReg st rn).sshiftRight sh))
  | .extr rd rn rm lsb =>
    let hi := getReg st rn
    let lo := getReg st rm
    let res := if lsb = 0 then lo else (hi <<< (64 - lsb)) ||| (lo >>> lsb)
    .cont (pc + 1) (setReg st rd res)
  | .cmp rn rm =>
    .cont (pc + 1) { st with flags := subFlags (getReg st rn) (getReg st rm) }
  | .cmpImm rn imm =>
    .cont (pc + 1) { st with flags := subFlags (getReg st rn) imm }
  | .csetm rd cc =>
    .cont (pc + 1) (setReg st rd (flag (condHolds st.flags cc)))
  | .cbz rt target =>
    .cont (if getReg st rt == 0#64 then target else pc + 1) st
  | .cbzTrap rt err =>
    if getReg st rt == 0#64 then .trap err st else .cont (pc + 1) st
  | .cbnz rt target =>
    .cont (if getReg st rt != 0#64 then target else pc + 1) st
  | .tbz rt bit target =>
    .cont (if !(getReg st rt).getLsbD bit then target else pc + 1) st
  | .bCond cc target =>
    .cont (if condHolds st.flags cc then target else pc + 1) st
  | .bCondTrap cc err =>
    if condHolds st.flags cc then .trap err st else .cont (pc + 1) st
  | .ldp rt1 rt2 rn off =>
    let addr := getReg st rn + BitVec.ofInt 64 off
    let v1 := rd st.mem addr 8
    let v2 := rd st.mem (addr + 8#64) 8
    .cont (pc + 1) (setReg (setReg st rt1 v1) rt2 v2)
  | .stp rt1 rt2 rn off =>
    let addr := getReg st rn + BitVec.ofInt 64 off
    let m1 := wr st.mem addr 8 (getReg st rt1)
    let m2 := wr m1 (addr + 8#64) 8 (getReg st rt2)
    .cont (pc + 1) { st with mem := m2 }
  | .mov32 rd rn =>
    .cont (pc + 1) (setReg st rd (((getReg st rn).setWidth 32).zeroExtend 64))
  | .rev32 rd rn =>
    .cont (pc + 1) (setReg st rd ((rev32Val ((getReg st rn).setWidth 32)).zeroExtend 64))
  | .ror32 rd rn sh =>
    .cont (pc + 1) (setReg st rd ((ror32Val ((getReg st rn).setWidth 32) sh).zeroExtend 64))
  | .eorRor32 rd rn rm sh =>
    let wn := (getReg st rn).setWidth 32
    let wm := (getReg st rm).setWidth 32
    .cont (pc + 1) (setReg st rd ((wn ^^^ ror32Val wm sh).zeroExtend 64))
  | .eorLsr32 rd rn rm sh =>
    let wn := (getReg st rn).setWidth 32
    let wm := (getReg st rm).setWidth 32
    .cont (pc + 1) (setReg st rd ((wn ^^^ (wm >>> sh)).zeroExtend 64))
  | .add32 rd rn rm =>
    let wn := (getReg st rn).setWidth 32
    let wm := (getReg st rm).setWidth 32
    .cont (pc + 1) (setReg st rd ((wn + wm).zeroExtend 64))
  | .and32 rd rn rm =>
    let wn := (getReg st rn).setWidth 32
    let wm := (getReg st rm).setWidth 32
    .cont (pc + 1) (setReg st rd ((wn &&& wm).zeroExtend 64))
  | .bic32 rd rn rm =>
    let wn := (getReg st rn).setWidth 32
    let wm := (getReg st rm).setWidth 32
    .cont (pc + 1) (setReg st rd ((wn &&& ~~~wm).zeroExtend 64))
  | .eor32 rd rn rm =>
    let wn := (getReg st rn).setWidth 32
    let wm := (getReg st rm).setWidth 32
    .cont (pc + 1) (setReg st rd ((wn ^^^ wm).zeroExtend 64))
  | .dmb => .cont (pc + 1) st
  | .dsb => .cont (pc + 1) st
  | .next => .done st

/-- Run an AArch64 primitive instruction list for up to `fuel` steps. -/
def run (code : List Ins) : Nat → Nat → State → Except (Err × State) State
  | 0, _, st => .error (.fuel, st)
  | n + 1, pc, st =>
    match code[pc]? with
    | none => .error (.fuel, st)
    | some ins =>
      match step pc st ins with
      | .cont pc' st' => run code n pc' st'
      | .done st' => .ok st'
      | .trap err st' => .error (err, st')

end OS4.A64
