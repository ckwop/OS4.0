# OS 4.0 build. Runs inside the Docker image (see Readme.md); the host has no toolchain.

CROSS   ?= aarch64-linux-gnu-
AS      := $(CROSS)as
LD      := $(CROSS)ld
OBJDUMP := $(CROSS)objdump
ASFLAGS := -g -I arch/aarch64

ARCH          := arch/aarch64
BUILD         := build
LIMINE_DIR    ?= /opt/limine
UEFI_FIRMWARE ?= /usr/share/qemu-efi-aarch64/QEMU_EFI.fd

# The kernel embeds the boot files listed in kernel.s and includes the other
# kernel sources. It is assembled once per platform, choosing the drivers.
KERNEL_DEPS := $(wildcard $(ARCH)/*.s) $(wildcard forth/*.fs forth/*/*.fs) $(wildcard hal/*.fs)

# Data disks: DATA_IMG for running; every test gets a fresh one of its own.
DATA_IMG    ?= $(BUILD)/data.img
BLOCKS_TOOL := python3 tools/blocks.py
TEST_SETUP  := $(BLOCKS_TOOL) format --force {disk} --blocks 1024 --volume-id 42

# App disks (DECISIONS.md #99): FAT, read only, made afresh from the directory
# APP for each run (empty without one); a test's from tests/<name>.app/.
APP         ?=
APP_IMG     := $(BUILD)/app.img
APP_SETUP   := sh tools/app-disk.sh {appdisk} {appdir}

# Hosted: an AArch64 Linux binary run under qemu-aarch64 (milestone 2).
# Arguments: the disks, separated by commas, then optionally our UDP port and
# the peer's, which carry network frames (hal/linux-net.fs).
HOSTED      := $(BUILD)/forth-hosted
HOSTED_CMD   = qemu-aarch64 $(HOSTED) $(1) $(2)

# Network backends for the bare-metal NIC: QEMU's user networking (NAT, with
# the PORTS forwarded) to run; for tests, frames as UDP to the test's own peer.
PORTS    ?= 4000 4001
# (foreach joins with spaces, which would split the -netdev argument.)
NET_USER  = -netdev user$(comma)id=net$(subst $(space),,$(foreach p,$(PORTS),$(comma)hostfwd=tcp::$(p)-:$(p)))
NET_TEST := -netdev dgram,id=net,local.type=inet,local.host=127.0.0.1,local.port={port},remote.type=inet,remote.host=127.0.0.1,remote.port={peerport}

# Bare metal: Limine boots the kernel on QEMU's virt machine (milestone 3).
# The boot disk is virtio-pci and read-only (the OS never writes it, and tests
# share it); the data disk and the app disk ($(3), read-only) are virtio-mmio,
# as our driver expects.
KERNEL_ELF := $(BUILD)/kernel.elf
BOOT_IMG   := $(BUILD)/boot.img
VIRT_CMD    = qemu-system-aarch64 -machine virt,gic-version=2 -cpu cortex-a72 -m 1G -nographic \
              -bios $(UEFI_FIRMWARE) \
              -drive file=$(BOOT_IMG),format=raw,if=virtio,readonly=on \
              -drive file=$(1),format=raw,if=none,id=data,cache=writeback \
              -device virtio-blk-device,drive=data -global virtio-mmio.force-legacy=false \
              -drive file=$(3),format=raw,if=none,id=app,readonly=on \
              -device virtio-blk-device,drive=app \
              $(2) -device virtio-net-device,netdev=net -device virtio-rng-device

comma   := ,
empty   :=
space   := $(empty) $(empty)
CONSOLE := python3 tools/console-run.py
# A test's time limit allows two slow boots on a busy machine (an app's
# reboot tests); a test that passes is never slowed by it.
TESTS   := python3 tools/run-tests.py --disks /tmp/os4-test-disks --setup "$(TEST_SETUP)" --setup "$(APP_SETUP)" --timeout 300
TEST_HOSTED = --cmd "$(CONSOLE) $(call HOSTED_CMD,{disk}$(comma){appdisk},{port} {peerport})"
TEST_VIRT   = --cmd "$(CONSOLE) $(call VIRT_CMD,{disk},$(NET_TEST),{appdisk})"

.PHONY: all build build-ec2 image image-ec2 data app run run-hosted run-ec2-qemu run-tap proofs proofs-extract test test-hosted test-virt test-ec2-qemu test-app check-course ping-check tcp-check tls-check clean FORCE

all: build

build: $(HOSTED) $(KERNEL_ELF)

$(BUILD)/hosted/kernel.o: $(ARCH)/kernel.s $(KERNEL_DEPS)
	@mkdir -p $(@D)
	$(AS) $(ASFLAGS) --defsym HOSTED=1 -o $@ $<

$(BUILD)/virt/kernel.o: $(ARCH)/kernel.s $(KERNEL_DEPS)
	@mkdir -p $(@D)
	$(AS) $(ASFLAGS) -o $@ $<

$(BUILD)/ec2/kernel.o: $(ARCH)/kernel.s $(KERNEL_DEPS)
	@mkdir -p $(@D)
	$(AS) $(ASFLAGS) --defsym EC2=1 -o $@ $<

$(BUILD)/%.o: $(ARCH)/%.s $(ARCH)/macros.s
	@mkdir -p $(@D)
	$(AS) $(ASFLAGS) -o $@ $<

$(HOSTED): $(BUILD)/hosted/kernel.o $(BUILD)/linux.o
	$(LD) -static -o $@ $^

$(KERNEL_ELF): $(BUILD)/virt/kernel.o $(BUILD)/virt.o $(BUILD)/vectors.o $(ARCH)/virt.ld
	$(LD) -T $(ARCH)/virt.ld -static -z max-page-size=0x1000 --no-warn-rwx-segments -o $@ $(filter %.o,$^)

# EC2 / Graviton bare metal (milestone 12): GICv3, ACPI SPCR/MADT/GTDT/FADT, dynamic MMIO.
KERNEL_EC2 := $(BUILD)/kernel-ec2.elf
BOOT_EC2   := $(BUILD)/boot-ec2.img
EC2_CMD    := qemu-system-aarch64 -machine virt,gic-version=3 -cpu neoverse-n1 -m 1G -nographic -nic none \
              -bios $(UEFI_FIRMWARE) \
              -drive file=$(BOOT_EC2),format=raw,if=virtio,readonly=on

build-ec2: $(KERNEL_EC2)

$(KERNEL_EC2): $(BUILD)/ec2/kernel.o $(BUILD)/ec2.o $(BUILD)/vectors.o $(ARCH)/virt.ld
	$(LD) -T $(ARCH)/virt.ld -static -z max-page-size=0x1000 --no-warn-rwx-segments -o $@ $(filter %.o,$^)

image-ec2: $(BOOT_EC2)

$(BOOT_EC2): $(KERNEL_EC2) $(ARCH)/limine.conf
	rm -f $@
	truncate -s 64M $@
	mkfs.fat -F 32 -n OS40BOOT $@ >/dev/null
	mmd -i $@ ::/EFI ::/EFI/BOOT ::/boot
	mcopy -i $@ $(LIMINE_DIR)/BOOTAA64.EFI ::/EFI/BOOT/
	mcopy -i $@ $(ARCH)/limine.conf ::/boot/
	mcopy -i $@ $(KERNEL_EC2) ::/boot/kernel.elf

EC2_DISK := $(BUILD)/ec2-disk.img
image-ec2-gpt: $(EC2_DISK)

$(EC2_DISK): $(BOOT_EC2) tools/make-gpt.py
	python3 tools/make-gpt.py $(BOOT_EC2) $@ 1024

run-ec2-qemu: $(BOOT_EC2)
	@$(EC2_CMD)

# FAT boot disk: Limine as the UEFI removable-media loader, its config, the kernel.
image: $(BOOT_IMG)

$(BOOT_IMG): $(KERNEL_ELF) $(ARCH)/limine.conf
	rm -f $@
	truncate -s 64M $@
	mkfs.fat -F 32 -n OS40BOOT $@ >/dev/null
	mmd -i $@ ::/EFI ::/EFI/BOOT ::/boot
	mcopy -i $@ $(LIMINE_DIR)/BOOTAA64.EFI ::/EFI/BOOT/
	mcopy -i $@ $(ARCH)/limine.conf ::/boot/
	mcopy -i $@ $(KERNEL_ELF) ::/boot/kernel.elf

# A data disk to run with, made once and then kept: it holds your blocks.
data: $(DATA_IMG)

$(DATA_IMG):
	@mkdir -p $(@D)
	$(BLOCKS_TOOL) format $@

# The app disk, made afresh every time from APP: make run APP=examples/hello
app: $(APP_IMG)

$(APP_IMG): FORCE
	@mkdir -p $(@D)
	@sh tools/app-disk.sh $@ $(APP)

# Boot the bare-metal kernel with the serial console on this terminal.
# Leave with bye, Ctrl-D, or Ctrl-A then x.
run: $(BOOT_IMG) $(DATA_IMG) $(APP_IMG)
	@$(call VIRT_CMD,$(DATA_IMG),$(NET_USER),$(APP_IMG))

run-hosted: $(HOSTED) $(DATA_IMG) $(APP_IMG)
	@$(call HOSTED_CMD,$(DATA_IMG)$(comma)$(APP_IMG))

test: check-course test-hosted test-virt proofs

# The course (docs/course) and code tours (.tours) still match the code.
check-course:
	python3 tools/check-course.py

# Proofs (docs/verification.md, DECISIONS.md #105-111): dump the hosted build's
# dictionary as compiled, generate the Lean definitions of its words and their
# stack-effect and footprint theorems and the system tasks' step counts, then
# check every proof.
WORDS_DUMP := $(BUILD)/words.txt
WORDS_LEAN := proofs/OS4/Words.lean
SPECS_LEAN := proofs/OS4/Specs.lean
FINDINGS := $(BUILD)/proof-findings.txt
COSTS_LEAN := proofs/OS4/Costs.lean
YIELDS := $(BUILD)/yields.txt
FOOTS_LEAN := proofs/OS4/Foots.lean
FOOTPRINTS := $(BUILD)/footprints.txt
RUNS := $(BUILD)/stack-runs.txt
GENERATED := $(BUILD)/proofs-generated

# Each step runs only when its inputs change (#110). The dump changes only
# with the build, and the Lean names addresses rather than their values, so
# the same build always generates the same Lean, which lake does not re-check.
# Nothing stale may survive a failure, or lake would re-prove the old code.
$(WORDS_DUMP): $(HOSTED) tools/dump-words.fs | $(DATA_IMG)
	@rm -f $@
	$(CONSOLE) $(call HOSTED_CMD,$(DATA_IMG)) < tools/dump-words.fs | grep '^@@ ' > $@.tmp
	mv $@.tmp $@

$(GENERATED): $(WORDS_DUMP) tools/forth2lean.py proofs/roots.txt proofs/yields.txt proofs/coverage.txt
	@rm -rf $@ $(WORDS_LEAN) $(SPECS_LEAN) $(FINDINGS) $(COSTS_LEAN) $(YIELDS) $(FOOTS_LEAN) $(FOOTPRINTS) $(RUNS) \
	  $(basename $(WORDS_LEAN) $(SPECS_LEAN) $(COSTS_LEAN) $(FOOTS_LEAN))
	python3 tools/forth2lean.py $(WORDS_DUMP) $(WORDS_LEAN) --require proofs/roots.txt --specs $(SPECS_LEAN) --findings $(FINDINGS) \
	  --foots $(FOOTS_LEAN) $(FOOTPRINTS) --yields proofs/yields.txt $(COSTS_LEAN) $(YIELDS) --runs $(RUNS) \
	  --coverage proofs/coverage.txt
	@touch $@

# The bare-metal build's drivers (hal/virtio*.fs; V4): its dictionary, dumped
# over the serial console, and only those files' modules generated, beside the
# hosted build's, under a root of their own (OS4Virt).
WORDS_VIRT := $(BUILD)/words-virt.txt
VIRT_ROOT := proofs/OS4Virt.lean
GENERATED_VIRT := $(BUILD)/proofs-generated-virt

$(WORDS_VIRT): $(BOOT_IMG) tools/dump-words.fs tools/dump-virt.fs | $(DATA_IMG) $(APP_IMG)
	@rm -f $@
	cat tools/dump-virt.fs tools/dump-words.fs | $(CONSOLE) $(call VIRT_CMD,$(DATA_IMG),$(NET_USER),$(APP_IMG)) | grep '^@@ ' > $@.tmp
	mv $@.tmp $@

$(GENERATED_VIRT): $(WORDS_VIRT) $(GENERATED) tools/forth2lean.py
	@rm -f $@ $(VIRT_ROOT)
	python3 tools/forth2lean.py $(WORDS_VIRT) $(WORDS_LEAN) --specs $(SPECS_LEAN) --findings $(BUILD)/proof-findings-virt.txt \
	  --foots $(FOOTS_LEAN) $(BUILD)/footprints-virt.txt --virt $(VIRT_ROOT)
	@touch $@

# The assembled AArch64 primitives (arch/aarch64/prims.s; V5): disassembled
# directly from the bare-metal kernel object file and lifted into Lean.
ASM_PRIMS_DUMP := $(BUILD)/kernel-virt.objdump
ASM_PRIMS_LEAN := proofs/OS4/AsmPrims.lean

$(ASM_PRIMS_DUMP): $(BUILD)/virt/kernel.o
	@rm -f $@
	$(OBJDUMP) -d $< > $@.tmp
	mv $@.tmp $@

$(ASM_PRIMS_LEAN): $(ASM_PRIMS_DUMP) tools/objdump2lean.py
	@rm -f $@
	python3 tools/objdump2lean.py $< $@

# The EC2 bare-metal build's drivers (hal/acpi, pcie, nvme, ena, ec2-*):
# dumped over the serial console from QEMU neoverse-n1 GICv3 under OS4Ec2.
WORDS_EC2 := $(BUILD)/words-ec2.txt
EC2_ROOT := proofs/OS4Ec2.lean
GENERATED_EC2 := $(BUILD)/proofs-generated-ec2

$(WORDS_EC2): $(BOOT_EC2) tools/dump-words.fs tools/dump-virt.fs
	@rm -f $@
	cat tools/dump-virt.fs tools/dump-words.fs | $(CONSOLE) $(EC2_CMD) | grep '^@@ ' > $@.tmp
	mv $@.tmp $@

$(GENERATED_EC2): $(WORDS_EC2) $(GENERATED) tools/forth2lean.py
	@rm -f $@ $(EC2_ROOT)
	python3 tools/forth2lean.py $(WORDS_EC2) $(WORDS_LEAN) --specs $(SPECS_LEAN) --findings $(BUILD)/proof-findings-ec2.txt \
	  --foots $(FOOTS_LEAN) $(BUILD)/footprints-ec2.txt --ec2 $(EC2_ROOT)
	@touch $@

proofs-extract: $(GENERATED) $(GENERATED_VIRT) $(GENERATED_EC2) $(ASM_PRIMS_LEAN)

# Two modules at a time (Lake runs them in Lean's task pool, which
# LEAN_NUM_THREADS sizes): the biggest need over a gigabyte each, and four at
# once overloaded the VM (DECISIONS.md #130). The TCP footprints, the biggest,
# go first and alone. A time limit, so a proof that never finishes fails the
# build instead of holding the VM (#137).
proofs: proofs-extract
	cd proofs && LEAN_NUM_THREADS=1 timeout 5400 lake build OS4.Foots.NetTcp
	cd proofs && LEAN_NUM_THREADS=2 timeout 5400 lake build OS4 OS4Virt OS4Ec2 OS4.Drivers OS4.Pools OS4.Parsers OS4.IpCheck OS4.Icmp OS4.Ports OS4.Passwords OS4.AuthBudget OS4.Crypto OS4.TlsCrypto OS4.TlsSafety OS4.TlsHardening OS4.TlsIsolation OS4.Dhcp OS4.Ec2Boot OS4.AcpiPcie OS4.Nvme OS4.Entropy OS4.Ena OS4.FindConn OS4.NewConn OS4.Arp OS4.ConnPool OS4.LoopBounds OS4.VirtioQueue OS4.TcpState OS4.TcpSafety OS4.RecordCrash OS4.PrimAsm OS4.Sha256Asm OS4.Files OS4.ReadFootprint OS4.ReadFoots OS4.YieldEquiv OS4.MultiTask

# Platform-independent tests in tests/, platform-specific ones beside them.
test-hosted: $(HOSTED)
	$(TESTS) $(TEST_HOSTED) tests tests/hosted

test-virt: $(BOOT_IMG)
	$(TESTS) $(TEST_VIRT) tests tests/baremetal

TEST_EC2 := --cmd "$(CONSOLE) $(EC2_CMD) -drive file={disk},format=raw,if=none,id=nv0,cache=writeback -device nvme,drive=nv0,serial=vol-os4test000000001"
test-ec2-qemu: $(BOOT_EC2)
	$(TESTS) $(TEST_EC2) tests/ec2

# An app's tests, APP/tests/*.in, on both builds, each with APP as its app
# disk (unless the test has a <name>.app of its own). APP must be absolute.
test-app: $(HOSTED) $(BOOT_IMG)
	@test -d "$(APP)/tests" || { echo "make test-app APP=/path/to/app (with a tests directory)" >&2; exit 2; }
	$(TESTS) --app $(APP) $(TEST_HOSTED) $(APP)/tests
	$(TESTS) --app $(APP) $(TEST_VIRT) $(APP)/tests

# The OS on a TAP device, reachable from this container at 10.0.2.15 (the
# container is 10.0.2.2). Needs: docker run --cap-add NET_ADMIN --device /dev/net/tun
NET_TAP := -netdev tap$(comma)id=net$(comma)ifname=tap0$(comma)script=no$(comma)downscript=no

# Boot it with the console on this terminal; ping it from another shell in the
# same container (docker exec).
run-tap: $(BOOT_IMG) $(DATA_IMG) $(APP_IMG)
	@sh tools/tap-up.sh
	@$(call VIRT_CMD,$(DATA_IMG),$(NET_TAP),$(APP_IMG))

# The milestone 6 acceptance test, literally: boot, ping the OS, shut down.
ping-check: $(BOOT_IMG) $(DATA_IMG) $(APP_IMG)
	sh tools/ping-check.sh "$(call VIRT_CMD,$(DATA_IMG),$(NET_TAP),$(APP_IMG))"

# The OS's TCP against a real stack: the host's, through user networking.
tcp-check: $(BOOT_IMG) $(DATA_IMG) $(APP_IMG)
	OS4_PEER="python3 tools/tcp-check.py" $(CONSOLE) $(call VIRT_CMD,$(DATA_IMG),$(NET_USER),$(APP_IMG)) < tools/tcp-check.in

# Hybrid Post-Quantum TLS 1.3 KATs + live OpenSSL 3.5.7 end-to-end tests.
tls-check: $(HOSTED) $(BOOT_IMG)
	python3 tools/test-tls-stageA.py
	python3 tools/test-tls-stageB.py
	python3 tools/test-tls-stageC.py
	python3 tools/test-tls-stageD.py

clean:
	rm -rf $(BUILD) tests/*.actual tests/*/*.actual
