// ec2.s: platform glue for bare metal on AWS Graviton (EC2 t4g) and QEMU
// "-machine virt,gic-version=3 -cpu neoverse-n1", booted by Limine under UEFI.
//
// Discovers hardware from ACPI tables via Limine's RSDP request:
//   - SPCR: PL011 or ARM SBSA Generic UART base address and type
//   - MADT: GICv3 Distributor (GICD) and Redistributor (GICR) base addresses
//   - GTDT: EL1 virtual timer GSIV (defaults to PPI 27)
//   - FADT: PSCI conduit (HVC vs SMC)
// Maps arbitrary 48-bit physical MMIO regions on demand into TTBR0 as 2 MiB
// Device-nGnRE blocks (map_mmio_sub, exposed to Forth as MAP-MMIO).
//
// HAL contract (AAPCS64; may clobber x0-x15, x30):
//   hal_key        -> x0 next input character (waits)
//   hal_key_ready  -> x0 nonzero if a character is waiting
//   hal_emit       x0 character ->
//   hal_idle       wait for an interrupt (the 10 ms timer tick at the latest)
//   hal_bye        x0 exit status -> powers off via PSCI; does not return
//   hal_irq        called by vectors.s on IRQ
//   map_mmio_sub   x0 phys, x1 size -> x0 virt (Device-nGnRE)

	.include "macros.s"

	// PL011 / ARM SBSA Generic UART register offsets
	.equ	UART_FALLBACK, 0x09000000
	.equ	UART_DR, 0x00
	.equ	UART_FR, 0x18
	.equ	UART_CR, 0x30			// PL011 only (omitted on SBSA UART)
	.equ	FR_RXFE, 4			// receive FIFO empty
	.equ	FR_TXFF, 5			// transmit FIFO full
	.equ	CR_ENABLE, 0x301		// UARTEN | TXE | RXE
	.equ	SPCR_TYPE_PL011, 0x03

	// PSCI
	.equ	PSCI_SYSTEM_OFF, 0x84000008

	// Page tables: TTBR0 4 KiB granule, 2 MiB Device-nGnRE blocks at level 2
	.equ	MAIR_DEVICE_NGNRE, 0x04
	.equ	MAIR_IDX_DEVICE, 2		// Limine uses MAIR slots 0 and 1
	.equ	TCR_EPD0, 1 << 7		// disables TTBR0 walks when set
	.equ	PTE_TABLE, 0x3
	.equ	PTE_DEVICE_L2, (1 << 54) | (1 << 53) | (1 << 10) | (MAIR_IDX_DEVICE << 2) | 0x1
	// 2 MiB Normal WB-cacheable Inner-Shareable block (MAIR slot 0 = Limine normal RAM)
	.equ	PTE_NORMAL_L2, (1 << 54) | (1 << 53) | (1 << 10) | (3 << 8) | 0x1
	.equ	MMIO_VA_START, 0x40000000	// virtual 1 GiB upward (511 GiB window in L0[0])
	.equ	MMIO_POOL_PAGES, 32		// up to 32 L2 tables (32 GiB of MMIO)

	// GICv3 registers
	.equ	GICD_CTLR, 0x000
	.equ	GICD_CTLR_ARE_NS, 1 << 4
	.equ	GICD_CTLR_GRP1NS, 1 << 1
	.equ	GICD_CTLR_RWP, 1 << 31
	.equ	GICR_TYPER, 0x008
	.equ	GICR_WAKER, 0x014
	.equ	GICR_WAKER_PS, 1 << 1		// ProcessorSleep
	.equ	GICR_WAKER_CA, 1 << 2		// ChildrenAsleep
	.equ	GICR_STRIDE, 0x20000		// 128 KiB per redistributor (RD + SGI)
	.equ	GICR_SGI_OFF, 0x10000
	.equ	GICR_IGROUPR0, 0x080
	.equ	GICR_ISENABLER0, 0x100
	.equ	GICR_ICENABLER0, 0x180
	.equ	GICR_IPRIORITYR, 0x400

	// GICv3 CPU interface system registers
	.equ	IRQ_VTIMER_DEFAULT, 27
	.equ	IRQ_SPURIOUS, 1023
	.equ	TICKS_PER_SECOND, 100

	.equ	CH_LF, 10
	.equ	CH_CR, 13

// ---------------------------------------------------------------------------
// Limine requests (base revision 3)

	.section .limine_requests, "aw"
	.balign	8
	.quad	0xf6b8f4b39de7d1ae, 0xfab91a6940fcb9cf, 0x785c6ed015d3e316, 0x181e920a7852b9d9
limine_base_revision:
	.quad	0xf9562b2d5c95a6c8, 0x6a7b384944536bdc, 3
limine_memmap:
	.quad	0xc7b1dd30df4c8b88, 0x0a82e883a194f07b, 0x67cf3d9d378a806f, 0xe304acdfc50c3c62, 0, 0
limine_hhdm:
	.quad	0xc7b1dd30df4c8b88, 0x0a82e883a194f07b, 0x48dcf1cb8ad2b852, 0x63984e959a98244b, 0, 0
limine_rsdp:
	.quad	0xc7b1dd30df4c8b88, 0x0a82e883a194f07b, 0xc5e77b6b397e7b43, 0x27637845accdcf3c, 0, 0
	.quad	0xadc0e0531bb10d03, 0x9572709f31764c62

	.equ	REQ_RESPONSE, 40
	.equ	MEMMAP_COUNT, 8
	.equ	MEMMAP_ENTRIES, 16
	.equ	HHDM_OFFSET, 8
	.equ	RSDP_ADDRESS, 8
	.equ	MEMMAP_USABLE, 0

	.section .rodata
msg_revision:
	.ascii	"Limine did not accept base revision 3\n"
	.equ	msg_revision_len, . - msg_revision
msg_nomemory:
	.ascii	"Limine gave no memory map\n"
	.equ	msg_nomemory_len, . - msg_nomemory

// ---------------------------------------------------------------------------

	.text
	.global	_start
_start:
	mov	x0, sp				// run on SP_EL1, keeping Limine's stack
	msr	spsel, #1
	mov	sp, x0
	ldr	x0, =vectors
	msr	vbar_el1, x0
	isb
	bl	boot_info_init
	bl	mmio_init
	bl	rsdp_map_init
	bl	acpi_early_init
	bl	uart_init
	bl	timer_init
	ldr	x0, =limine_base_revision
	ldr	x0, [x0, #16]
	cbz	x0, 1f
	ldr	x0, =msg_revision
	mov	x1, #msg_revision_len
	bl	type_sub
	mov	x0, #1
	b	hal_bye
1:	bl	find_memory
	cbnz	x1, forth_cold
	ldr	x0, =msg_nomemory
	mov	x1, #msg_nomemory_len
	bl	type_sub
	mov	x0, #1
	b	hal_bye

// Save HHDM offset and raw RSDP address from Limine responses.
boot_info_init:
	ldr	x0, =limine_hhdm
	ldr	x0, [x0, #REQ_RESPONSE]
	cbz	x0, 1f
	ldr	x1, [x0, #HHDM_OFFSET]
	ldr	x2, =hhdm_val
	str	x1, [x2]
	ldr	x0, =limine_rsdp
	ldr	x0, [x0, #REQ_RESPONSE]
	cbz	x0, 1f
	ldr	x0, [x0, #RSDP_ADDRESS]
	cbz	x0, 1f
	cmp	x0, x1				// if HHDM-virtual, strip offset to get phys
	b.lo	2f
	sub	x0, x0, x1
2:	ldr	x2, =rsdp_phys
	str	x0, [x2]
1:	ret

// Map RSDP into TTBR0 as normal cacheable memory (Limine rev 3 may not map
// ACPI_RECLAIMABLE in the HHDM).
rsdp_map_init:
	stp	x29, x30, [sp, #-16]!
	ldr	x0, =rsdp_phys
	ldr	x0, [x0]
	cbz	x0, 1f
	mov	x1, #0x1000
	bl	map_ram_sub
	ldr	x1, =rsdp_val
	str	x0, [x1]
1:	ldp	x29, x30, [sp], #16
	ret

// find_memory: -> x0 address, x1 size of largest usable RAM region via HHDM.
find_memory:
	ldr	x0, =limine_memmap
	ldr	x2, [x0, #REQ_RESPONSE]
	ldr	x0, =hhdm_val
	ldr	x3, [x0]
	mov	x0, #0
	mov	x1, #0
	cbz	x2, 9f
	cbz	x3, 9f
	ldr	x4, [x2, #MEMMAP_COUNT]
	ldr	x5, [x2, #MEMMAP_ENTRIES]
1:	cbz	x4, 2f
	ldr	x6, [x5], #8
	ldr	x7, [x6, #16]
	cmp	x7, #MEMMAP_USABLE
	b.ne	3f
	ldr	x7, [x6, #8]
	cmp	x7, x1
	b.ls	3f
	mov	x1, x7
	ldr	x0, [x6]
3:	sub	x4, x4, #1
	b	1b
2:	cbz	x1, 9f
	add	x0, x0, x3
9:	ret

// ---------------------------------------------------------------------------
// Dynamic TTBR0 MMIO mapper: maps arbitrary 48-bit physical ranges as 2 MiB
// Device-nGnRE blocks starting at MMIO_VA_START (1 GiB).

mmio_init:
	ldr	x0, =mmio_l1
	VIRT_TO_PHYS x0, x1
	orr	x0, x0, #PTE_TABLE
	ldr	x1, =mmio_l0
	str	x0, [x1]			// L0[0] -> mmio_l1 (covers 0..512 GiB)
	ldr	x0, =MMIO_VA_START
	ldr	x1, =mmio_next_va
	str	x0, [x1]
	dsb	ish
	mrs	x0, mair_el1
	bic	x0, x0, #(0xff << (8 * MAIR_IDX_DEVICE))
	orr	x0, x0, #(MAIR_DEVICE_NGNRE << (8 * MAIR_IDX_DEVICE))
	msr	mair_el1, x0
	mrs	x0, tcr_el1
	bic	x0, x0, #TCR_EPD0
	msr	tcr_el1, x0
	ldr	x0, =mmio_l0
	VIRT_TO_PHYS x0, x1
	msr	ttbr0_el1, x0
	isb
	tlbi	vmalle1
	dsb	ish
	isb
	ret

// map_mmio_sub: x0 phys, x1 size -> x0 virt (Device-nGnRE).
// map_ram_sub:  x0 phys, x1 size -> x0 virt (Normal cacheable, e.g. ACPI tables).
	.global	map_mmio_sub
map_mmio_sub:
	ldr	x10, =PTE_DEVICE_L2
	b	map_blocks_sub

	.global	map_ram_sub
map_ram_sub:
	ldr	x10, =PTE_NORMAL_L2

map_blocks_sub:
	cbnz	x1, 0f
	mov	x1, #1				// map at least one 2 MiB block
0:	mov	x2, #0x1fffff
	and	x3, x0, x2			// x3 = offset within 2 MiB block
	bic	x4, x0, x2			// x4 = 2 MiB-aligned phys base
	add	x5, x3, x1
	add	x5, x5, x2
	lsr	x5, x5, #21			// x5 = number of 2 MiB blocks
	ldr	x6, =mmio_next_va
	ldr	x7, [x6]			// x7 = vbase
	add	x8, x7, x5, lsl #21
	str	x8, [x6]
	mov	x9, x7				// x9 = current VA
	ldr	x11, =mmio_l1
1:	cbz	x5, 8f
	lsr	x12, x9, #30
	and	x12, x12, #0x1ff		// L1 index
	ldr	x13, [x11, x12, lsl #3]
	cbnz	x13, 2f
	// Allocate a new L2 table page from mmio_pool
	ldr	x14, =mmio_pool_idx
	ldr	x15, [x14]
	cmp	x15, #MMIO_POOL_PAGES
	b.hs	9f
	add	x0, x15, #1
	str	x0, [x14]
	ldr	x13, =mmio_pool
	add	x13, x13, x15, lsl #12		// VA of new L2 table (zeroed in .bss)
	mov	x14, x13
	VIRT_TO_PHYS x14, x15
	orr	x14, x14, #PTE_TABLE
	str	x14, [x11, x12, lsl #3]
	b	3f
2:	bic	x13, x13, #0xfff		// physical address of existing L2 table
	ldr	x14, =hhdm_val
	ldr	x14, [x14]
	add	x13, x13, x14			// VA of L2 table via HHDM
3:	lsr	x12, x9, #21
	and	x12, x12, #0x1ff		// L2 index
	orr	x14, x4, x10			// 2 MiB Device-nGnRE block descriptor
	str	x14, [x13, x12, lsl #3]
	add	x9, x9, #(1 << 21)
	add	x4, x4, #(1 << 21)
	sub	x5, x5, #1
	b	1b
8:	dsb	ish
	tlbi	vmalle1
	dsb	ish
	isb
	add	x0, x7, x3			// return vbase + offset
	ret
9:	mov	x0, #0
	ret

// ---------------------------------------------------------------------------
// Early ACPI discovery: RSDP -> XSDT -> SPCR, MADT ("APIC"), GTDT, FADT ("FACP")

// acpi_find_sub: w0 = 4-byte ASCII signature (little-endian) -> x0 = table VA or 0.
acpi_find_sub:
	stp	x29, x30, [sp, #-48]!
	stp	x19, x20, [sp, #16]
	stp	x21, x22, [sp, #32]
	mov	w19, w0				// target signature
	ldr	x1, =rsdp_val
	ldr	x1, [x1]
	cbz	x1, 9f
	ldr	x0, [x1, #24]			// XsdtAddress (64-bit physical)
	cbz	x0, 9f
	mov	x1, #0x10000
	bl	map_ram_sub
	cbz	x0, 9f
	ldr	w20, [x0, #4]			// XSDT Length
	cmp	w20, #36
	b.lo	9f
	sub	w20, w20, #36
	lsr	w20, w20, #3			// entry count
	add	x21, x0, #36			// entries[]
1:	cbz	w20, 9f
	ldr	x0, [x21], #8
	cbz	x0, 2f
	mov	x1, #0x10000
	bl	map_ram_sub
	cbz	x0, 2f
	ldr	w22, [x0]			// table signature
	cmp	w22, w19
	b.eq	8f
2:	sub	w20, w20, #1
	b	1b
8:	ldp	x21, x22, [sp, #32]
	ldp	x19, x20, [sp, #16]
	ldp	x29, x30, [sp], #48
	ret
9:	mov	x0, #0
	ldp	x21, x22, [sp, #32]
	ldp	x19, x20, [sp, #16]
	ldp	x29, x30, [sp], #48
	ret

acpi_early_init:
	stp	x29, x30, [sp, #-16]!
	// Defaults
	ldr	x0, =UART_FALLBACK
	ldr	x1, =uart_phys
	str	x0, [x1]
	mov	x0, #SPCR_TYPE_PL011
	ldr	x1, =uart_type
	str	x0, [x1]
	mov	x0, #IRQ_VTIMER_DEFAULT
	ldr	x1, =timer_irq
	str	x0, [x1]
	mov	x0, #1				// default: PSCI via HVC
	ldr	x1, =psci_use_hvc
	str	x0, [x1]

	// SPCR: UART base and interface type
	movz	w0, #0x5053			// "SPCR" = 0x52435053
	movk	w0, #0x5243, lsl #16
	bl	acpi_find_sub
	cbz	x0, 1f
	ldr	w1, [x0, #4]
	cmp	w1, #52
	b.lo	1f
	ldrb	w2, [x0, #36]			// Interface Type
	ldr	x3, [x0, #44]			// BaseAddress.Address (64-bit)
	cbz	x3, 1f
	ldr	x4, =uart_phys
	str	x3, [x4]
	ldr	x4, =uart_type
	str	x2, [x4]

	// GTDT: EL1 Virtual Timer GSIV (offset 64)
1:	movz	w0, #0x5447			// "GTDT" = 0x54445447
	movk	w0, #0x5444, lsl #16
	bl	acpi_find_sub
	cbz	x0, 2f
	ldr	w1, [x0, #4]
	cmp	w1, #68
	b.lo	2f
	ldr	w2, [x0, #64]
	cbz	w2, 2f
	ldr	x3, =timer_irq
	str	x2, [x3]

	// FADT ("FACP"): ARM_BOOT_ARCH (16-bit at +129), bit 1 = PSCI_USE_HVC
2:	movz	w0, #0x4146			// "FACP" = 0x50434146
	movk	w0, #0x5043, lsl #16
	bl	acpi_find_sub
	cbz	x0, 3f
	ldr	w1, [x0, #4]
	cmp	w1, #131
	b.lo	3f
	ldrb	w2, [x0, #129]			// low byte of ARM_BOOT_ARCH (unaligned safe)
	ubfx	x2, x2, #1, #1			// bit 1: PSCI_USE_HVC
	ldr	x3, =psci_use_hvc
	str	x2, [x3]

	// MADT ("APIC"): GICD (type 0x0c) and GICR (type 0x0e, or GICC type 0x0b +60)
3:	movz	w0, #0x5041			// "APIC" = 0x43495041
	movk	w0, #0x4349, lsl #16
	bl	acpi_find_sub
	cbz	x0, 9f
	ldr	w1, [x0, #4]			// MADT Length
	cmp	w1, #44
	b.lo	9f
	add	x2, x0, #44			// cursor
	add	x3, x0, x1			// end
4:	cmp	x2, x3
	b.hs	9f
	ldrb	w4, [x2, #0]			// entry type
	ldrb	w5, [x2, #1]			// entry length
	cmp	w5, #2
	b.lo	9f
	add	x6, x2, x5
	cmp	x6, x3
	b.hi	9f
	cmp	w4, #0x0c			// GICD
	b.ne	5f
	cmp	w5, #16
	b.lo	7f
	ldr	x7, [x2, #8]			// Physical Base Address
	ldr	x8, =gicd_phys
	str	x7, [x8]
	b	7f
5:	cmp	w4, #0x0e			// GICR
	b.ne	6f
	cmp	w5, #16
	b.lo	7f
	ldr	x7, [x2, #4]			// Discovery Range Base Address
	ldr	w8, [x2, #12]			// Discovery Range Length
	ldr	x9, =gicr_phys
	str	x7, [x9]
	ldr	x9, =gicr_size
	str	x8, [x9]
	b	7f
6:	cmp	w4, #0x0b			// GICC (fallback GICR base at +60 if no 0x0e)
	b.ne	7f
	cmp	w5, #68
	b.lo	7f
	ldr	x9, =gicr_phys
	ldr	x7, [x9]
	cbnz	x7, 7f
	ldr	x7, [x2, #60]
	cbz	x7, 7f
	str	x7, [x9]
	mov	x8, #GICR_STRIDE
	ldr	x9, =gicr_size
	str	x8, [x9]
7:	mov	x2, x6
	b	4b
9:	ldp	x29, x30, [sp], #16
	ret

// ---------------------------------------------------------------------------
// UART (PL011 or ARM SBSA Generic UART discovered via SPCR)

uart_init:
	stp	x29, x30, [sp, #-16]!
	ldr	x0, =uart_phys
	ldr	x0, [x0]
	mov	x1, #0x1000
	bl	map_mmio_sub
	ldr	x1, =uart_base
	str	x0, [x1]
	ldr	x1, =uart_type
	ldr	x1, [x1]
	cmp	x1, #SPCR_TYPE_PL011
	b.ne	1f				// SBSA Generic UART has no UART_CR
	mov	w2, #CR_ENABLE
	str	w2, [x0, #UART_CR]
1:	ldp	x29, x30, [sp], #16
	ret

// ---------------------------------------------------------------------------
// GICv3 + EL1 virtual timer (100 Hz)

timer_init:
	stp	x29, x30, [sp, #-16]!
	// Map GICD
	ldr	x0, =gicd_phys
	ldr	x0, [x0]
	cbz	x0, 9f
	mov	x1, #0x10000
	bl	map_mmio_sub
	ldr	x1, =gicd_base
	str	x0, [x1]
	mov	w2, #(GICD_CTLR_ARE_NS | GICD_CTLR_GRP1NS)
	str	w2, [x0, #GICD_CTLR]
1:	ldr	w2, [x0, #GICD_CTLR]
	tbnz	w2, #31, 1b			// wait for RWP == 0

	// Map GICR range and locate this CPU's redistributor via MPIDR_EL1 affinity
	ldr	x0, =gicr_phys
	ldr	x0, [x0]
	cbz	x0, 9f
	ldr	x1, =gicr_size
	ldr	x1, [x1]
	cbnz	x1, 2f
	mov	x1, #GICR_STRIDE
2:	bl	map_mmio_sub
	mrs	x2, mpidr_el1
	// Pack affinity bits: aff3[39:32] | aff2[23:16] | aff1[15:8] | aff0[7:0]
	and	x3, x2, #0xffffff
	lsr	x4, x2, #32
	and	x4, x4, #0xff
	orr	x3, x3, x4, lsl #24		// x3 = 32-bit affinity matching GICR_TYPER[63:32]
	mov	x5, x0				// x5 = current GICR frame
3:	ldr	x6, [x5, #GICR_TYPER]
	lsr	x7, x6, #32
	cmp	w7, w3
	b.eq	4f
	tbnz	x6, #4, 4f			// Last bit set: use this one as fallback
	add	x5, x5, #GICR_STRIDE
	b	3b

4:	ldr	x1, =gicr_base
	str	x5, [x1]
	// Wake redistributor: clear ProcessorSleep, wait for ChildrenAsleep == 0
	ldr	w2, [x5, #GICR_WAKER]
	bic	w2, w2, #GICR_WAKER_PS
	str	w2, [x5, #GICR_WAKER]
5:	ldr	w2, [x5, #GICR_WAKER]
	tbnz	w2, #2, 5b

	// Enable virtual timer PPI in SGI_base (Group 1 NS, priority 0x80)
	add	x5, x5, #GICR_SGI_OFF
	ldr	x6, =timer_irq
	ldr	w6, [x6]
	mov	w7, #1
	lsl	w7, w7, w6
	ldr	w2, [x5, #GICR_IGROUPR0]
	orr	w2, w2, w7
	str	w2, [x5, #GICR_IGROUPR0]
	mov	w2, #0x80
	add	x8, x5, #GICR_IPRIORITYR
	strb	w2, [x8, x6]
	str	w7, [x5, #GICR_ISENABLER0]

	// Enable GICv3 CPU system-register interface
	mrs	x0, s3_0_c12_c12_5		// ICC_SRE_EL1
	orr	x0, x0, #1
	msr	s3_0_c12_c12_5, x0
	isb
	mov	x0, #0xff
	msr	s3_0_c4_c6_0, x0		// ICC_PMR_EL1: allow all priorities
	mov	x0, #1
	msr	s3_0_c12_c12_7, x0		// ICC_IGRPEN1_EL1: enable Group 1 NS
	isb

	// Program 100 Hz EL1 virtual timer
	mrs	x0, cntfrq_el0
	mov	x1, #TICKS_PER_SECOND
	udiv	x0, x0, x1
	ldr	x1, =tick_period
	str	x0, [x1]
	msr	cntv_tval_el0, x0
	mov	x0, #1
	msr	cntv_ctl_el0, x0
	isb
	msr	daifclr, #2			// take IRQs
9:	ldp	x29, x30, [sp], #16
	ret

	.global	hal_irq
hal_irq:
	stp	x29, x30, [sp, #-16]!
	mrs	x9, s3_0_c12_c12_0		// ICC_IAR1_EL1
	and	w1, w9, #0xffffff
	cmp	w1, #IRQ_SPURIOUS
	b.eq	9f
	ldr	x0, =timer_irq
	ldr	w2, [x0]
	cmp	w1, w2
	b.eq	1f
	// Unexpected PPI (< 32): mask it in GICR_ICENABLER0
	cmp	w1, #32
	b.hs	8f
	ldr	x0, =gicr_base
	ldr	x0, [x0]
	cbz	x0, 8f
	add	x0, x0, #GICR_SGI_OFF
	add	x0, x0, #GICR_ICENABLER0
	mov	w3, #1
	lsl	w3, w3, w1
	str	w3, [x0]
	b	8f
1:	ldr	x0, =tick_period
	ldr	x0, [x0]
	msr	cntv_tval_el0, x0
	mrs	x0, elr_el1
	str	x9, [sp, #-16]!
	bl	watchdog_sub
	ldr	x9, [sp], #16
	cbz	x0, 8f
	msr	elr_el1, x0
8:	msr	s3_0_c12_c12_1, x9		// ICC_EOIR1_EL1
	isb
9:	ldp	x29, x30, [sp], #16
	ret

	.global	hal_idle
hal_idle:
	wfi
	ret

	.global	hal_key_ready
hal_key_ready:
	ldr	x1, =uart_base
	ldr	x1, [x1]
	ldr	w2, [x1, #UART_FR]
	mvn	w2, w2
	ubfx	x0, x2, #FR_RXFE, #1
	ret

	.global	hal_key
hal_key:
	ldr	x1, =uart_base
	ldr	x1, [x1]
1:	ldr	w2, [x1, #UART_FR]
	tbnz	w2, #FR_RXFE, 1b
	ldr	w0, [x1, #UART_DR]
	and	w0, w0, #0xff
	ret

	.global	hal_emit
hal_emit:
	ldr	x1, =uart_base
	ldr	x1, [x1]
	cmp	w0, #CH_LF
	b.ne	2f
	mov	w3, #CH_CR
1:	ldr	w2, [x1, #UART_FR]
	tbnz	w2, #FR_TXFF, 1b
	str	w3, [x1, #UART_DR]
2:	ldr	w2, [x1, #UART_FR]
	tbnz	w2, #FR_TXFF, 2b
	str	w0, [x1, #UART_DR]
	ret

	.global	hal_bye
hal_bye:
	ldr	x1, =psci_use_hvc
	ldr	x1, [x1]
	ldr	x0, =PSCI_SYSTEM_OFF
	cbz	x1, 1f
	hvc	#0
	b	2f
1:	smc	#0
2:	wfi
	b	2b

	.bss
	.balign	8
	.global	hhdm_val
	.global	rsdp_val
hhdm_val:	.space	8
rsdp_phys:	.space	8
rsdp_val:	.space	8
uart_phys:	.space	8
uart_type:	.space	8
uart_base:	.space	8
gicd_phys:	.space	8
gicd_base:	.space	8
gicr_phys:	.space	8
gicr_size:	.space	8
gicr_base:	.space	8
timer_irq:	.space	8
psci_use_hvc:	.space	8
tick_period:	.space	8
mmio_next_va:	.space	8
mmio_pool_idx:	.space	8
	.balign	4096
mmio_l0:	.space	4096
mmio_l1:	.space	4096
mmio_pool:	.space	4096 * MMIO_POOL_PAGES
