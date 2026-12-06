import OS4.Words.HalAcpi
import OS4.Words.HalPcie
import OS4.Memory

/-!
# ACPI & PCIe ECAM functional and bounds proofs (`hal/acpi.fs`, `hal/pcie.fs`)

Proven directly against the compiled EC2 dictionary (`OS4.Words.HalAcpi`,
`OS4.Words.HalPcie`), zero `sorry`:
1. `acpi_hdr_null`, `acpi_hdr_bad_len`: `acpi-hdr-ok?` rejects null pointers and
   lengths outside `[36, 65536]` before touching `acpi-sum`.
2. `acpi_entries_short`, `acpi_entries_exact`: `acpi-entries` returns `0` when
   SDT length `< 36` (no underflow) and `(len - 36) / 8` otherwise.
3. `pci_cfg_exact`: `pci-cfg` computes the exact PCIe ECAM address with
   non-overlapping bitfields for `(bus, dev, fn, reg)`.
4. `pci_bar64_flag`, `pci_bar_addr_32`, `pci_bar_addr_64`: exact 32-bit and
   64-bit MMIO BAR decoding over `BitVec 64`.
-/

namespace OS4.AcpiPcie
open OS4

/-- `acpi-hdr-ok?` rejects a null table pointer with no memory access. -/
theorem acpi_hdr_null (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«acpi-hdr-ok?» ⟨0#64 :: s, r, m, u, e⟩ = .ok ⟨0#64 :: s, r, m, u, e⟩ := by
  simp [forth]

/-- `acpi-hdr-ok?` rejects any table whose 32-bit length is `< 36` or `> 65536`,
without invoking `acpi-sum`. -/
theorem acpi_hdr_bad_len (tbl : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hnz : tbl ≠ 0#64)
    (hbad : BitVec.slt (rd m (tbl + 4#64) 4) 36#64 = true ∨
            BitVec.slt 65536#64 (rd m (tbl + 4#64) 4) = true) :
    Words.«acpi-hdr-ok?» ⟨tbl :: s, r, m, u, e⟩ = .ok ⟨0#64 :: s, r, m, u, e⟩ := by
  simp only [Words.«acpi-hdr-ok?», Words.«acpi-hdr-ok?».code, thread, run]
  generalize Words.«acpi-sum» = AS
  rcases hbad with h1 | h2
  · cases h2 : BitVec.slt 65536#64 (rd m (tbl + 4#64) 4) <;> simp [forth, hnz, h1, h2]
  · cases h1 : BitVec.slt (rd m (tbl + 4#64) 4) 36#64 <;> simp [forth, hnz, h1, h2]

/-- `acpi-entries` returns `0` when SDT length `< 36` (never underflows). -/
theorem acpi_entries_short (xsdt : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hshort : BitVec.slt (rd m (xsdt + 4#64) 4) 36#64 = true) :
    Words.«acpi-entries» ⟨xsdt :: s, r, m, u, e⟩ = .ok ⟨0#64 :: s, r, m, u, e⟩ := by
  simp [forth, hshort]

/-- `acpi-entries` returns `(len - 36) >>> 3` when SDT length `≥ 36`. -/
theorem acpi_entries_exact (xsdt : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hok : BitVec.slt (rd m (xsdt + 4#64) 4) 36#64 = false) :
    Words.«acpi-entries» ⟨xsdt :: s, r, m, u, e⟩ =
      .ok ⟨((rd m (xsdt + 4#64) 4 - 36#64) >>> (3 : Nat)) :: s, r, m, u, e⟩ := by
  simp [forth, hok]

/-- PCIe ECAM offset calculation: `(bus & 255)<<20 | (dev & 31)<<15 | (fn & 7)<<12 | (reg & 4095)`. -/
def ecamOffset (bus dev fn reg : BitVec 64) : BitVec 64 :=
  ((bus &&& 255#64) <<< (20 : Nat)) |||
  ((dev &&& 31#64) <<< (15 : Nat)) |||
  ((fn &&& 7#64) <<< (12 : Nat)) |||
  (reg &&& 4095#64)

/-- The four ECAM offset bitfields are pairwise disjoint and stay below 256 MiB. -/
theorem ecamOffset_disjoint (bus dev fn reg : BitVec 64) :
    (((ecamOffset bus dev fn reg >>> (20 : Nat)) &&& 255#64) = (bus &&& 255#64)) ∧
    (((ecamOffset bus dev fn reg >>> (15 : Nat)) &&& 31#64) = (dev &&& 31#64)) ∧
    (((ecamOffset bus dev fn reg >>> (12 : Nat)) &&& 7#64) = (fn &&& 7#64)) ∧
    ((ecamOffset bus dev fn reg &&& 4095#64) = (reg &&& 4095#64)) ∧
    (ecamOffset bus dev fn reg >>> (28 : Nat) = 0#64) := by
  unfold ecamOffset
  bv_decide

set_option maxHeartbeats 4000000 in
/-- `pci-cfg` computes `ecamOffset bus dev fn reg + ecam-base` with no memory writes. -/
theorem pci_cfg_exact (bus dev fn reg : BitVec 64) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«pci-cfg» ⟨reg :: fn :: dev :: bus :: s, r, m, u, e⟩ =
      .ok ⟨(ecamOffset bus dev fn reg + rd m Words.«ecam-base».val 8) :: s, r, m, u, e⟩ := by
  simp [forth, ecamOffset]
  have h :
      ((reg &&& 4095#64 ||| (fn &&& 7#64) <<< (12 : Nat)) ||| (dev &&& 31#64) <<< (15 : Nat)) |||
        (bus &&& 255#64) <<< (20 : Nat) =
      (((bus &&& 255#64) <<< (20 : Nat) ||| (dev &&& 31#64) <<< (15 : Nat)) |||
        (fn &&& 7#64) <<< (12 : Nat)) ||| reg &&& 4095#64 := by bv_decide
  rw [h]

/-- `pci-bar64?` returns `-1` iff bits `[2:1]` of `low` equal `2` (64-bit MMIO BAR). -/
theorem pci_bar64_flag (low : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«pci-bar64?» ⟨low :: s, r, m, u, e⟩ =
      .ok ⟨(if ((low >>> (1 : Nat)) &&& 3#64) = 2#64 then (-1#64) else 0#64) :: s, r, m, u, e⟩ := by
  by_cases h : ((low >>> (1 : Nat)) &&& 3#64) = 2#64 <;> simp [forth, h]

/-- `pci-bar-addr` for a 32-bit BAR masks the low 4 flag bits and zeroes bits `[63:32]`. -/
theorem pci_bar_addr_32 (low high : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat) :
    Words.«pci-bar-addr» ⟨0#64 :: high :: low :: s, r, m, u, e⟩ =
      .ok ⟨(low &&& 0xfffffff0#64) :: s, r, m, u, e⟩ := by
  simp [forth]

/-- `pci-bar-addr` for a 64-bit BAR combines `(high << 32) | (low & 0xfffffff0)`
with zero bit collision and low 4 flag bits cleared. -/
theorem pci_bar_addr_64 (low high : Cell) (s r : List Cell) (m : Mem) (u : Cell) (e : Nat)
    (hflag : Cell) (hnz : hflag ≠ 0#64) :
    Words.«pci-bar-addr» ⟨hflag :: high :: low :: s, r, m, u, e⟩ =
      .ok ⟨((high <<< (32 : Nat)) ||| (low &&& 0xfffffff0#64)) :: s, r, m, u, e⟩ := by
  simp [forth, hnz]

end OS4.AcpiPcie
