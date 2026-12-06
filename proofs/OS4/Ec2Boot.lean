import OS4.Machine

/-!
# EC2 early-boot bit-level proofs (`arch/aarch64/ec2.s`, Stage 2)

Verifies the pure `BitVec 64` arithmetic in `arch/aarch64/ec2.s`:
1. `map_blocks_covers`: `map_blocks_sub`'s 2 MiB block alignment and count
   (`off = phys & 0x1fffff`, `pbase = phys & ~0x1fffff`,
   `nblocks = (off + size + 0x1fffff) >>> 21`) always cover the entire
   requested `[phys, phys + size)` range with no off-by-one truncation.
2. `pte_device_l2_fields` & `pte_normal_l2_fields`: exact ARMv8 L2 2 MiB block
   descriptor bitfields (`UXN=1`, `PXN=1`, `AF=1`, `SH`, `AttrIndx`, `type=0b01`)
   and zero bit collision with any 2 MiB-aligned 48-bit physical address.
3. `mpidr_aff_pack_exact`: `timer_init`'s `MPIDR_EL1` affinity packing matches
   the exact 32-bit `Aff3.Aff2.Aff1.Aff0` layout of `GICR_TYPER[63:32]`.
-/

namespace OS4.Ec2Boot
open OS4

/-- 2 MiB block mask (`0x1fffff`). -/
def mask2M : Cell := 0x1fffff#64

/-- `PTE_DEVICE_L2` from `arch/aarch64/ec2.s`: UXN | PXN | AF | AttrIndx=2 | Block(0b01). -/
def pteDeviceL2 : Cell :=
  (1#64 <<< (54 : Nat)) ||| (1#64 <<< (53 : Nat)) ||| (1#64 <<< (10 : Nat)) ||| (2#64 <<< (2 : Nat)) ||| 1#64

/-- `PTE_NORMAL_L2` from `arch/aarch64/ec2.s`: UXN | PXN | AF | SH=IS(3) | AttrIndx=0 | Block(0b01). -/
def pteNormalL2 : Cell :=
  (1#64 <<< (54 : Nat)) ||| (1#64 <<< (53 : Nat)) ||| (1#64 <<< (10 : Nat)) ||| (3#64 <<< (8 : Nat)) ||| 1#64

/-- 2 MiB-aligned physical base (`bic x4, x0, x2`). -/
def pbase2M (phys : Cell) : Cell := phys &&& ~~~mask2M

/-- Offset within the 2 MiB block (`and x3, x0, x2`). -/
def off2M (phys : Cell) : Cell := phys &&& mask2M

/-- Number of 2 MiB blocks (`(off + size + 0x1fffff) >>> 21`). -/
def nblocks2M (phys size : Cell) : Cell := (off2M phys + size + mask2M) >>> 21

/-- `pbase2M phys + off2M phys = phys` for every 64-bit address. -/
theorem pbase_add_off (phys : Cell) : pbase2M phys + off2M phys = phys := by
  unfold pbase2M off2M mask2M; bv_decide

/-- `pbase2M phys` is 2 MiB aligned (low 21 bits are zero). -/
theorem pbase_aligned (phys : Cell) : pbase2M phys &&& mask2M = 0#64 := by
  unfold pbase2M mask2M; bv_decide

/-- For any `phys` and `size > 0` without 64-bit overflow, the `nblocks2M` 2 MiB
blocks starting at `pbase2M phys` cover the entire requested `[phys, phys + size)` range. -/
theorem map_blocks_covers (phys size : Cell)
    (hsz : 0 < size.toNat)
    (hno_wrap : phys.toNat + size.toNat + 0x1fffff < 2 ^ 64) :
    (pbase2M phys).toNat ≤ phys.toNat ∧
    phys.toNat + size.toNat ≤ (pbase2M phys).toNat + (nblocks2M phys size).toNat * (2 ^ 21) ∧
    0 < (nblocks2M phys size).toNat := by
  have halign : (pbase2M phys).toNat = phys.toNat - phys.toNat % 2 ^ 21 := by
    have h1 : (pbase2M phys + off2M phys).toNat = phys.toNat := by rw [pbase_add_off]
    have h2 : (off2M phys).toNat = phys.toNat % 2 ^ 21 := by
      unfold off2M mask2M; rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod phys.toNat 21
    have h3 : (pbase2M phys).toNat ≤ phys.toNat := by
      have : pbase2M phys ≤ phys := by unfold pbase2M mask2M; bv_decide
      exact this
    have h4 : (pbase2M phys).toNat + (off2M phys).toNat < 2 ^ 64 := by
      have : (off2M phys).toNat < 2 ^ 21 := by rw [h2]; exact Nat.mod_lt _ (by decide)
      have : (pbase2M phys).toNat ≤ 2 ^ 64 - 2 ^ 21 := by
        have : pbase2M phys ≤ 0xffffffffffe00000#64 := by unfold pbase2M mask2M; bv_decide
        exact this
      omega
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt h4] at h1
    omega
  have hoff : (off2M phys).toNat = phys.toNat % 2 ^ 21 := by
    unfold off2M mask2M; rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod phys.toNat 21
  have hnb : (nblocks2M phys size).toNat = ((off2M phys).toNat + size.toNat + 0x1fffff) / 2 ^ 21 := by
    unfold nblocks2M mask2M
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have : (off2M phys + size + 0x1fffff#64).toNat = (off2M phys).toNat + size.toNat + 0x1fffff := by
      have : (off2M phys).toNat < 2 ^ 21 := by rw [hoff]; exact Nat.mod_lt _ (by decide)
      bv_omega
    rw [this]
  rw [halign, hnb, hoff]
  have hmod : phys.toNat % 2 ^ 21 < 2 ^ 21 := Nat.mod_lt _ (by decide)
  omega

/-- `PTE_DEVICE_L2` sets the exact ARMv8 L2 Device-nGnRE block descriptor fields
(UXN=1, PXN=1, AF=1, AttrIndx=2, Block=0b01) and collides with no bits [47:21]. -/
theorem pte_device_l2_fields (pa : BitVec 64)
    (hpa_align : pa &&& mask2M = 0#64)
    (hpa_48 : pa >>> (48 : Nat) = 0#64) :
    (pa &&& pteDeviceL2 = 0#64) ∧
    (((pa ||| pteDeviceL2) >>> (54 : Nat)) &&& 1#64 = 1#64) ∧
    (((pa ||| pteDeviceL2) >>> (53 : Nat)) &&& 1#64 = 1#64) ∧
    (((pa ||| pteDeviceL2) >>> (10 : Nat)) &&& 1#64 = 1#64) ∧
    (((pa ||| pteDeviceL2) >>> (2 : Nat)) &&& 7#64 = 2#64) ∧
    ((pa ||| pteDeviceL2) &&& 3#64 = 1#64) := by
  have hd : pteDeviceL2 = 0x0060000000000409#64 := by decide
  rw [hd]; unfold mask2M at *; bv_decide

/-- `PTE_NORMAL_L2` sets the exact ARMv8 L2 Normal Inner-Shareable block descriptor
fields (UXN=1, PXN=1, AF=1, SH=3, AttrIndx=0, Block=0b01) and collides with no bits [47:21]. -/
theorem pte_normal_l2_fields (pa : BitVec 64)
    (hpa_align : pa &&& mask2M = 0#64)
    (hpa_48 : pa >>> (48 : Nat) = 0#64) :
    (pa &&& pteNormalL2 = 0#64) ∧
    (((pa ||| pteNormalL2) >>> (54 : Nat)) &&& 1#64 = 1#64) ∧
    (((pa ||| pteNormalL2) >>> (53 : Nat)) &&& 1#64 = 1#64) ∧
    (((pa ||| pteNormalL2) >>> (10 : Nat)) &&& 1#64 = 1#64) ∧
    (((pa ||| pteNormalL2) >>> (8 : Nat)) &&& 3#64 = 3#64) ∧
    (((pa ||| pteNormalL2) >>> (2 : Nat)) &&& 7#64 = 0#64) ∧
    ((pa ||| pteNormalL2) &&& 3#64 = 1#64) := by
  have hn : pteNormalL2 = 0x0060000000000701#64 := by decide
  rw [hn]; unfold mask2M at *; bv_decide

/-- `MPIDR_EL1` affinity packing in `timer_init` extracts the exact 32-bit
`Aff3[31:24] | Aff2[23:16] | Aff1[15:8] | Aff0[7:0]` tuple matching `GICR_TYPER[63:32]`. -/
def packMpidrAff (mpidr : BitVec 64) : BitVec 64 :=
  (mpidr &&& 0xffffff#64) ||| (((mpidr >>> (32 : Nat)) &&& 0xff#64) <<< (24 : Nat))

theorem mpidr_aff_pack_exact (mpidr : BitVec 64) :
    (packMpidrAff mpidr &&& 0xff#64 = mpidr &&& 0xff#64) ∧
    (((packMpidrAff mpidr >>> (8 : Nat)) &&& 0xff#64) = ((mpidr >>> (8 : Nat)) &&& 0xff#64)) ∧
    (((packMpidrAff mpidr >>> (16 : Nat)) &&& 0xff#64) = ((mpidr >>> (16 : Nat)) &&& 0xff#64)) ∧
    (((packMpidrAff mpidr >>> (24 : Nat)) &&& 0xff#64) = ((mpidr >>> (32 : Nat)) &&& 0xff#64)) ∧
    (packMpidrAff mpidr >>> (32 : Nat) = 0#64) := by
  unfold packMpidrAff
  bv_decide

end OS4.Ec2Boot
