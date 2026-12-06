\ ena.fs: Amazon Elastic Network Adapter (ENA) PCIe driver for EC2 / Graviton.
\ Provides the network HAL that forth/net uses:
\   net-up?   ( -- flag )      there is a network interface
\   net-mac   ( -- addr )      its 6-byte MAC address
\   net-send  ( addr len -- )  send one Ethernet frame
\   net-poll  ( addr -- len )  copy a received frame to addr (room for 2 KiB); 0 if none
\   .ena      ( -- )           show ENA device status and MAC address
\
\ Uses BAR0 MMIO, a 32-entry Admin Queue (AQ/ACQ), one 64-entry host-memory
\ TX queue pair (SQ/CQ), and one 64-entry RX queue pair (SQ/CQ) in polled mode.
\ All DMA structures are 4 KiB-aligned via reserve-4k (defined in hal/nvme.fs).
\ On any admin or TX timeout (-263), ena-reset resets the controller (TD-36).

$1d0f constant ena-vendor               \ Amazon.com, Inc.
$0200 constant ena-class-eth            \ PCI class 02:00 (Ethernet controller)

\ BAR0 register offsets (ena_regs_defs.h)
$00 constant ena-version
$10 constant ena-aq-lo
$14 constant ena-aq-hi
$18 constant ena-aq-caps
$20 constant ena-acq-lo
$24 constant ena-acq-hi
$28 constant ena-acq-caps
$2c constant ena-aq-db
$50 constant ena-dev-ctl
$54 constant ena-dev-sts

\ DEV_CTL / DEV_STS bits
1 constant ena-ctl-reset
1 constant ena-sts-ready
2 constant ena-sts-reset-prog

\ Admin opcodes and feature IDs (ena_admin_defs.h)
1 constant ena-op-create-sq
3 constant ena-op-create-cq
8 constant ena-op-get-feat
1 constant ena-feat-dev-attr

\ Queue geometry (power-of-two depths)
32   constant ena-aq-depth
31   constant ena-aq-mask
64   constant ena-aq-stride             \ 64-byte AQ/ACQ descriptors
64   constant ena-io-depth
63   constant ena-io-mask
2048 constant /ena-buf                  \ 2 KiB per TX/RX DMA buffer
5000 constant ena-timeout-ms            \ 5 s admin/TX timeout

-263 message: device timed out
-265 message: ena error

\ Controller state
variable ena-bar                        \ BAR0 virtual address, or 0 if none
variable ena-up                         \ non-zero once queues are up
create   ena-mac  6 allot

\ DMA ring virtual addresses (4 KiB-aligned, allocated once)
variable ena-aq-sq                      \ 32 * 64 B = 2048 B
variable ena-aq-cq                      \ 32 * 64 B = 2048 B
variable ena-tx-sq                      \ 64 * 16 B = 1024 B
variable ena-tx-cq                      \ 64 *  8 B =  512 B
variable ena-rx-sq                      \ 64 * 16 B = 1024 B
variable ena-rx-cq                      \ 64 * 16 B = 1024 B
variable ena-tx-buf                     \ 2048 B
variable ena-rx-bufs                    \ 64 * 2048 B = 128 KiB

\ Queue indices, phases, and BAR0 doorbell offsets
variable ena-aq-tail                    \ monotonic 16-bit producer counter
variable ena-aq-phase                   \ 1 or 0
variable ena-acq-head                   \ 0..31
variable ena-acq-phase                  \ 1 or 0
variable ena-cmd-id                     \ 12-bit command ID

variable ena-tx-cq-idx
variable ena-tx-db-off
variable ena-tx-tail                    \ monotonic 16-bit producer counter
variable ena-tx-phase
variable ena-tx-cq-head                 \ 0..63
variable ena-tx-cq-phase

variable ena-rx-cq-idx
variable ena-rx-db-off
variable ena-rx-tail                    \ monotonic 16-bit producer counter
variable ena-rx-phase
variable ena-rx-cq-head                 \ 0..63
variable ena-rx-cq-phase

\ ---- Pure descriptor packing / ring math helpers (verified in OS4.Ena)

: ena-ring-next  ( idx phase mask -- idx' phase' )
  rot 1+ and  dup 0= if  swap 1 xor  else  swap  then ;

: ena-aq-cmd-id  ( w -- id )  $fff and ;

\ TX SQ descriptor (ena_eth_io_tx_desc):
\   len_ctrl:  [15:0]=len, [21:16]=req_id[15:10], [24]=phase, [26]=FIRST, [27]=LAST, [28]=COMP_REQ
\   meta_ctrl: [31:22]=req_id[9:0]
: ena-tx-len-ctrl  ( len req-id phase -- u32 )
  1 and 24 lshift
  swap 10 rshift $3f and 16 lshift or
  swap $ffff and or
  $1c000000 or ;

: ena-tx-meta-ctrl  ( req-id -- u32 )
  $3ff and 22 lshift ;

\ RX SQ descriptor ctrl byte (ena_eth_io_rx_desc):
\   [0]=phase, [2]=FIRST, [3]=LAST, [4]=COMP_REQ
: ena-rx-ctrl  ( phase -- u8 )
  1 and $1c or ;

\ RX CQ completion status word: bit 24 is phase
: ena-rx-cdesc-phase  ( status -- phase )
  24 rshift 1 and ;

: ena-rx-buf  ( i -- addr )  /ena-buf * ena-rx-bufs @ + ;

\ ---- BAR0 register access and timeouts

: ena-r@   ( off -- u32 )  ena-bar @ + l@ ;
: ena-r!   ( u32 off -- )  ena-bar @ + l! ;
: ena-deadline  ( ms -- t )  counter-hz 1000 / * counter + ;

: ena-wait-sts  ( mask val -- )  \ wait for (DEV_STS & mask) == val
  ena-timeout-ms ena-deadline >r
  begin
    ena-dev-sts ena-r@ 2 pick and over = if  2drop r> drop exit  then
    counter r@ - 0< 0= if  2drop r> drop -263 throw  then
    pause
  again ;

: ena-dev-reset  ( -- )  \ ENA controller reset handshake (ena_com_dev_reset)
  ena-ctl-reset ena-dev-ctl ena-r!  dsb
  ena-sts-reset-prog ena-sts-reset-prog ena-wait-sts
  0 ena-dev-ctl ena-r!  dsb
  ena-sts-reset-prog 0 ena-wait-sts ;

\ ---- DMA allocation (once)

: ena-alloc  ( -- )
  ena-aq-sq @ if exit then
  4096 reserve-4k ena-aq-sq !
  4096 reserve-4k ena-aq-cq !
  4096 reserve-4k ena-tx-sq !
  4096 reserve-4k ena-tx-cq !
  4096 reserve-4k ena-rx-sq !
  4096 reserve-4k ena-rx-cq !
  4096 reserve-4k ena-tx-buf !
  ena-io-depth /ena-buf * reserve-4k ena-rx-bufs ! ;

: ena-zero-rings  ( -- )
  ena-aq-sq @ 4096 0 fill
  ena-aq-cq @ 4096 0 fill
  ena-tx-sq @ 4096 0 fill
  ena-tx-cq @ 4096 0 fill
  ena-rx-sq @ 4096 0 fill
  ena-rx-cq @ 4096 0 fill
  0 ena-aq-tail !   1 ena-aq-phase !
  0 ena-acq-head !  1 ena-acq-phase !
  0 ena-cmd-id !
  0 ena-tx-tail !   1 ena-tx-phase !
  0 ena-tx-cq-head ! 1 ena-tx-cq-phase !
  0 ena-rx-tail !   1 ena-rx-phase !
  0 ena-rx-cq-head ! 1 ena-rx-cq-phase ! ;

\ ---- Admin Queue (AQ / ACQ)

: ena-aq-setup  ( -- )
  ena-aq-sq @ >phys
  dup $ffffffff and ena-aq-lo ena-r!
  32 rshift         ena-aq-hi ena-r!
  ena-aq-stride 16 lshift ena-aq-depth or ena-aq-caps ena-r!
  ena-aq-cq @ >phys
  dup $ffffffff and ena-acq-lo ena-r!
  32 rshift         ena-acq-hi ena-r!
  ena-aq-stride 16 lshift ena-aq-depth or ena-acq-caps ena-r!
  dsb ;

: ena-aq-slot  ( -- addr )
  ena-aq-tail @ ena-aq-mask and ena-aq-stride * ena-aq-sq @ + ;

: ena-acq-slot  ( -- addr )
  ena-acq-head @ ena-aq-stride * ena-aq-cq @ + ;

: ena-aq-prep  ( opcode -- cmd )  \ clear next AQ slot and fill common header
  ena-aq-slot dup ena-aq-stride 0 fill
  ena-cmd-id @ 1+ $fff and dup ena-cmd-id !
  over w!                                   \ +0: command_id
  swap over 2 + c!                          \ +2: opcode
  ena-aq-phase @ 1 and over 3 + c! ;        \ +3: flags (phase)

: ena-aq-submit  ( -- )  \ ring AQ doorbell and advance tail/phase
  dsb
  ena-aq-tail @ 1+ $ffff and dup ena-aq-tail !
  dup ena-aq-mask and 0= if  ena-aq-phase @ 1 xor ena-aq-phase !  then
  ena-aq-db ena-r! ;

: ena-aq-wait  ( -- resp )  \ poll ACQ until matching completion or timeout
  ena-timeout-ms ena-deadline >r
  begin
    dmb
    ena-acq-slot dup 3 + c@ 1 and ena-acq-phase @ = if
      r> drop
      ena-acq-head @ ena-acq-phase @ ena-aq-mask ena-ring-next
      ena-acq-phase ! ena-acq-head !
      dup 2 + c@ 0<> if  drop -265 throw  then
      dup w@ ena-aq-cmd-id ena-cmd-id @ <> if  drop -265 throw  then
      exit
    then
    drop
    counter r@ - 0< 0= if  r> drop -263 throw  then
    pause
  again ;

: ena-get-mac  ( -- )  \ GET_FEATURE(DEVICE_ATTRIBUTES) -> 6-byte MAC at resp+32
  ena-op-get-feat ena-aq-prep
  ena-feat-dev-attr swap 21 + c!
  ena-aq-submit
  ena-aq-wait 32 + ena-mac 6 cmove ;

: ena-create-cq  ( cq-va entry-words -- cq-idx )
  ena-op-create-cq ena-aq-prep >r
  0 r@ 4 + c!                               \ polled mode (interrupts off)
  r@ 5 + c!                                 \ entry_size_words (2=TX, 4=RX)
  ena-io-depth r@ 6 + w!
  >phys r> 16 + !
  ena-aq-submit
  ena-aq-wait 8 + w@ ;

: ena-create-sq  ( sq-va dir cq-idx -- db-off )
  ena-op-create-sq ena-aq-prep >r
  r@ 8 + w!                                 \ cq_idx
  r@ 4 + c!                                 \ sq_identity ($20=TX, $40=RX)
  1 r@ 6 + c!                               \ sq_caps_2: placement=HOST(1), comp=DESC(0)
  1 r@ 7 + c!                               \ sq_caps_3: contiguous=1
  ena-io-depth r@ 10 + w!
  >phys r> 16 + !
  ena-aq-submit
  ena-aq-wait 12 + l@ ;

\ ---- RX ring posting

: ena-rx-post  ( i -- )  \ post RX buffer i into the RX SQ and ring RX doorbell
  ena-rx-tail @ ena-io-mask and 16 * ena-rx-sq @ + >r
  /ena-buf r@ w!                            \ +0: length = 2048
  0 r@ 2 + c!                               \ +2: reserved
  ena-rx-phase @ ena-rx-ctrl r@ 3 + c!      \ +3: ctrl (FIRST|LAST|COMP_REQ|phase)
  dup r@ 4 + w!                             \ +4: req_id
  0 r@ 6 + w!                               \ +6: reserved
  ena-rx-buf >phys
  dup $ffffffff and r@ 8 + l!               \ +8: buff_addr_lo
  32 rshift         r> 12 + l!              \ +12: buff_addr_hi
  dsb
  ena-rx-tail @ 1+ $ffff and dup ena-rx-tail !
  dup ena-io-mask and 0= if  ena-rx-phase @ 1 xor ena-rx-phase !  then
  ena-rx-db-off @ ena-r! ;

\ ---- Initialization & TD-36 reset

: ena-init-at  ( bar0 -- )  \ bring up ENA controller at mapped BAR0 virtual address
  0 ena-up !
  ena-bar !
  ena-alloc
  ena-dev-reset
  ena-zero-rings
  ena-aq-setup
  ena-get-mac
  ena-tx-cq @ 2 ena-create-cq ena-tx-cq-idx !
  ena-tx-sq @ $20 ena-tx-cq-idx @ ena-create-sq ena-tx-db-off !
  ena-rx-cq @ 4 ena-create-cq ena-rx-cq-idx !
  ena-rx-sq @ $40 ena-rx-cq-idx @ ena-create-sq ena-rx-db-off !
  ena-io-depth 0 do  i ena-rx-post  loop
  true ena-up ! ;

: ena-reset  ( -- )  \ reset NIC and all queues after a timeout (TD-36)
  ena-bar @ ?dup 0= if exit then
  ena-init-at ;

: ena-find  ( -- bus dev fn true | false )  \ find Amazon ENA PCIe Ethernet device
  pci-init  ecam-base @ 0= if  false exit  then
  ecam-buses @ 0 ?do
    32 0 do
      j i 0 pci-present? if
        j i 0 0 pci-w@ ena-vendor =
        j i 0 pci-class@ 8 rshift ena-class-eth = and if
          j i 0 true unloop unloop exit
        then
      then
    loop
  loop
  false ;

: net-open  ( -- )  \ find and start the ENA NIC, once
  ena-up @ if exit then
  ena-bar @ if  ena-reset exit  then
  ena-find 0= if exit then
  >r 2dup r@ pci-enable r>
  0 pci-bar ?dup 0= if exit then
  ['] ena-init-at catch if  drop 0 ena-up !  then ;

\ ---- Network HAL words

: net-up?   ( -- flag )  net-open  ena-up @ 0<> ;
: net-mac   ( -- addr )  ena-mac ;

: ena-tx-wait  ( -- )  \ wait for one TX completion on TX CQ
  ena-timeout-ms ena-deadline >r
  begin
    dmb
    ena-tx-cq-head @ 8 * ena-tx-cq @ +
    3 + c@ 1 and ena-tx-cq-phase @ = if
      r> drop
      ena-tx-cq-head @ ena-tx-cq-phase @ ena-io-mask ena-ring-next
      ena-tx-cq-phase ! ena-tx-cq-head !
      exit
    then
    counter r@ - 0< 0= if  r> drop -263 throw  then
    pause
  again ;

: net-send  ( addr len -- )
  net-up? 0= if  2drop exit  then
  0 max  /ena-buf min
  dup 0= if  2drop exit  then
  >r  ena-tx-buf @ r@ cmove
  ena-tx-tail @ ena-io-mask and
  dup 16 * ena-tx-sq @ +
  dup 16 0 fill
  r>
  2 pick ena-tx-phase @ ena-tx-len-ctrl over l!
  over ena-tx-meta-ctrl over 4 + l!
  ena-tx-buf @ >phys
  dup $ffffffff and 2 pick 8 + l!
  32 rshift $ffff and swap 12 + l!
  drop
  dsb
  ena-tx-tail @ 1+ $ffff and dup ena-tx-tail !
  dup ena-io-mask and 0= if  ena-tx-phase @ 1 xor ena-tx-phase !  then
  ena-tx-db-off @ ena-r!
  ['] ena-tx-wait catch ?dup if  ena-reset throw  then ;

\ The req_id and length come from the device, so neither is trusted:
\ an out-of-range req_id is discarded, and length is clamped to /ena-buf.
: net-poll  ( addr -- len )
  net-up? 0= if  drop 0 exit  then
  dmb
  ena-rx-cq-head @ 16 * ena-rx-cq @ + >r
  r@ l@ ena-rx-cdesc-phase ena-rx-cq-phase @ <> if
    r> drop drop 0 exit
  then
  ena-rx-cq-head @ ena-rx-cq-phase @ ena-io-mask ena-ring-next
  ena-rx-cq-phase ! ena-rx-cq-head !
  r@ 4 + w@                                 ( addr len )
  r> 6 + w@                                 ( addr len req-id )
  dup ena-io-depth u< 0= if  2drop drop 0 exit  then
  swap 0 max /ena-buf min >r                ( addr req-id ) ( R: clen )
  r@ 0> if
    dup ena-rx-buf rot r@ cmove
  else
    nip
  then
  ena-rx-post  r> ;

: .ena  ( -- )
  net-up? 0= if  ." ena: none" cr exit  then
  ." ena: bar0=" ena-bar @ u. ." mac="
  6 0 do  ena-mac i + c@ hex dup 16 < if [char] 0 emit then u. decimal  loop
  cr ;
