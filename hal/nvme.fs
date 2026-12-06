\ nvme.fs: PCIe NVMe block driver for EC2 / EBS (milestone 12).
\ Implements the block HAL:
\   #disks     ( -- n )             NVMe disks found
\   blk-count  ( disk -- u )        size in 1 KiB blocks; 0 if none
\   blk-read   ( addr u disk -- )   block u into the 1 KiB at addr
\   blk-write  ( addr u disk -- )   the 1 KiB at addr to block u
\   blk-flush  ( disk -- )          make completed writes durable
\ Supports 512 B sectors (2 LBAs/block) and 4 KiB sectors (read-modify-write),
\ and performs a full controller reset on timeout (TD-36, DECISIONS.md #153).

4 constant max-nvme
16 constant nvme-qsize          \ power of two: 16 entries per SQ/CQ
15 constant nvme-qmask
5000 constant nvme-timeout-ms
-263 message: a device did not respond in time
-261 message: NVMe controller failed to start

\ NVMe BAR0 register offsets
$00 constant nv-cap
$14 constant nv-cc
$1c constant nv-csts
$24 constant nv-aqa
$28 constant nv-asq
$30 constant nv-acq
$1000 constant nv-dbs

\ NVMe opcodes
0 constant nv-op-flush
1 constant nv-op-write          \ I/O Write (and Admin Create I/O SQ)
2 constant nv-op-read
5 constant nv-op-create-cq
6 constant nv-op-identify

\ Controller record (nv in stack comments)
0
1 cells field nv.bar0           \ mapped BAR0 MMIO base
1 cells field nv.dstrd          \ doorbell stride in bytes
1 cells field nv.asq            \ 4 KiB-aligned Admin SQ (16 x 64 B)
1 cells field nv.acq            \ 4 KiB-aligned Admin CQ (16 x 16 B)
1 cells field nv.asq-tail
1 cells field nv.acq-head
1 cells field nv.acq-phase
1 cells field nv.isq            \ 4 KiB-aligned I/O SQ (16 x 64 B)
1 cells field nv.icq            \ 4 KiB-aligned I/O CQ (16 x 16 B)
1 cells field nv.isq-tail
1 cells field nv.icq-head
1 cells field nv.icq-phase
1 cells field nv.buf            \ 4 KiB-aligned DMA bounce buffer
1 cells field nv.lba-shift      \ 9 (512 B) or 12 (4 KiB)
1 cells field nv.blocks         \ total 1 KiB Forth blocks
1 cells field nv.cid            \ next command ID
20      field nv.serial         \ 20-byte ASCII serial (EBS vol-... ID)
aligned
constant /nvme

create nvmes  max-nvme /nvme * allot
nvmes max-nvme /nvme * 0 fill
: nvme  ( n -- nv )  /nvme * nvmes + ;

: reserve-4k  ( size -- addr )  4096 + reserve  4095 +  -4096 and ;
: alloc-nvmes  ( -- )
  max-nvme 0 do
    i nvme >r
    4096 reserve-4k r@ nv.asq !
    4096 reserve-4k r@ nv.acq !
    4096 reserve-4k r@ nv.isq !
    4096 reserve-4k r@ nv.icq !
    4096 reserve-4k r> nv.buf !
  loop ;
alloc-nvmes

variable #nvme-found   -1 #nvme-found !

\ ---- MMIO helpers

: nv@    ( nv reg -- u )  swap nv.bar0 @ + l@ ;
: nv!    ( u nv reg -- )  swap nv.bar0 @ + l! ;
: nv64!  ( u nv reg -- )
  swap nv.bar0 @ + >r  dup $ffffffff and r@ l!  32 rshift r> 4 + l! ;

: nv-sq-db  ( nv qid -- addr )  2*  over nv.dstrd @ *  nv-dbs +  swap nv.bar0 @ + ;
: nv-cq-db  ( nv qid -- addr )  2* 1+  over nv.dstrd @ *  nv-dbs +  swap nv.bar0 @ + ;

\ ---- Queue reset and submission

: nv-zero-queues  ( nv -- )
  dup nv.asq @ 4096 0 fill
  dup nv.acq @ 4096 0 fill
  dup nv.isq @ 4096 0 fill
  dup nv.icq @ 4096 0 fill
  0 over nv.asq-tail !  0 over nv.acq-head !  1 over nv.acq-phase !
  0 over nv.isq-tail !  0 over nv.icq-head !  1 over nv.icq-phase !
  1 swap nv.cid ! ;

: nv-sq-entry  ( sq tail -- addr )  nvme-qmask and  6 lshift  + ;
: nv-cq-entry  ( cq head -- addr )  nvme-qmask and  4 lshift  + ;

: nv-next-cid  ( nv -- cid )  nv.cid  dup @ dup 1+ $ffff and rot ! ;

\ Fill a 64-byte SQE at addr: opcode, cid, nsid, prp1, cdw10, cdw11, cdw12.
variable sqe-p
: nv-sqe-clear  ( sqe -- )  dup sqe-p !  64 0 fill ;
: nv-sqe-cdw0!  ( op cid -- )  16 lshift or  sqe-p @ l! ;
: nv-sqe-nsid!  ( nsid -- )    sqe-p @ 4 + l! ;
: nv-sqe-prp1!  ( paddr -- )   dup $ffffffff and sqe-p @ 24 + l!  32 rshift sqe-p @ 28 + l! ;
: nv-sqe-cdw10! ( u -- )       sqe-p @ 40 + l! ;
: nv-sqe-cdw11! ( u -- )       sqe-p @ 44 + l! ;
: nv-sqe-cdw12! ( u -- )       sqe-p @ 48 + l! ;

\ Wait for CSTS.RDY to equal want (0 or 1), with timeout.
: nv-wait-rdy  ( nv want -- flag )
  nvme-timeout-ms deadline >r
  begin
    over nv-csts nv@ 1 and  over = if  2drop r> drop true exit  then
    r@ expired? if  2drop r> drop false exit  then
    pause
  again ;

\ Wait for one CQE on Admin CQ (0) or I/O CQ (1). Returns 0 ok, >0 NVMe status, -1 timeout.
: nv-wait-admin  ( nv -- status )  \ 0 ok, >0 NVMe status, -1 timeout
  nvme-timeout-ms deadline >r
  begin
    dup nv.acq @ over nv.acq-head @ nv-cq-entry 12 + l@
    dup 16 rshift 1 and  2 pick nv.acq-phase @ = if
      dmb  17 rshift >r
      dup nv.acq-head @ 1+ nvme-qmask and
      dup 0= if  over nv.acq-phase dup @ 1 xor swap !  then
      dup 2 pick nv.acq-head !
      swap 0 nv-cq-db l!  dsb
      r>  r> drop exit
    then drop
    r@ expired? if  drop r> drop -1 exit  then
    pause
  again ;

: nv-wait-io  ( nv -- status )  \ 0 ok, >0 NVMe status, -1 timeout
  nvme-timeout-ms deadline >r
  begin
    dup nv.icq @ over nv.icq-head @ nv-cq-entry 12 + l@
    dup 16 rshift 1 and  2 pick nv.icq-phase @ = if
      dmb  17 rshift >r
      dup nv.icq-head @ 1+ nvme-qmask and
      dup 0= if  over nv.icq-phase dup @ 1 xor swap !  then
      dup 2 pick nv.icq-head !
      swap 1 nv-cq-db l!  dsb
      r>  r> drop exit
    then drop
    r@ expired? if  drop r> drop -1 exit  then
    pause
  again ;

: nv-ring-admin  ( nv -- )
  dmb  dup nv.asq-tail @ 1+ nvme-qmask and  dup 2 pick nv.asq-tail !
  dsb  swap 0 nv-sq-db l! ;

: nv-ring-io  ( nv -- )
  dmb  dup nv.isq-tail @ 1+ nvme-qmask and  dup 2 pick nv.isq-tail !
  dsb  swap 1 nv-sq-db l! ;

: nv-admin-submit  ( nv -- status )  dup nv-ring-admin  nv-wait-admin ;

\ ---- Controller initialization (also called on TD-36 timeout reset)

: nv-init-ctl  ( nv -- flag )  \ disable, configure queues, identify, create I/O queues
  dup 0 swap nv-cc nv!  dsb
  dup 0 nv-wait-rdy 0= if  drop false exit  then
  dup nv-zero-queues
  $000f000f over nv-aqa nv!
  dup nv.asq @ >phys over nv-asq nv64!
  dup nv.acq @ >phys over nv-acq nv64!
  dsb
  $00460001 over nv-cc nv!  dsb
  dup 1 nv-wait-rdy 0= if  drop false exit  then

  \ Identify Controller (CNS=1) -> serial number at offset 4 (20 bytes)
  dup nv.asq @ over nv.asq-tail @ nv-sq-entry nv-sqe-clear
  nv-op-identify over nv-next-cid nv-sqe-cdw0!
  dup nv.buf @ >phys nv-sqe-prp1!
  1 nv-sqe-cdw10!
  dup nv-admin-submit if  drop false exit  then
  dup nv.buf @ 4 +  over nv.serial  20 cmove

  \ Identify Namespace 1 (CNS=0) -> NSZE at +0, FLBAS at +26, LBAF[i] at +128+4*i
  dup nv.asq @ over nv.asq-tail @ nv-sq-entry nv-sqe-clear
  nv-op-identify over nv-next-cid nv-sqe-cdw0!
  1 nv-sqe-nsid!
  dup nv.buf @ >phys nv-sqe-prp1!
  dup nv-admin-submit if  drop false exit  then
  dup nv.buf @ 26 + c@ $f and  4 *  over nv.buf @ + 128 + l@  16 rshift $ff and
  dup 9 <> over 12 <> and if  2drop false exit  then
  2dup swap nv.lba-shift !
  over nv.buf @ @  swap 9 = if  1 rshift  else  2 lshift  then
  over nv.blocks !

  \ Create I/O Completion Queue 1 (16 entries, physically contiguous)
  dup nv.asq @ over nv.asq-tail @ nv-sq-entry nv-sqe-clear
  nv-op-create-cq over nv-next-cid nv-sqe-cdw0!
  dup nv.icq @ >phys nv-sqe-prp1!
  $000f0001 nv-sqe-cdw10!
  1 nv-sqe-cdw11!
  dup nv-admin-submit if  drop false exit  then

  \ Create I/O Submission Queue 1 (16 entries, CQID=1, physically contiguous)
  dup nv.asq @ over nv.asq-tail @ nv-sq-entry nv-sqe-clear
  nv-op-write over nv-next-cid nv-sqe-cdw0!
  dup nv.isq @ >phys nv-sqe-prp1!
  $000f0001 nv-sqe-cdw10!
  $00010001 nv-sqe-cdw11!
  nv-admin-submit 0= ;

\ ---- PCIe discovery of NVMe controllers (class 01, subclass 08, prog-if 02)

: nv-attach  ( bus dev fn -- )
  #nvme-found @ max-nvme < 0= if  drop 2drop exit  then
  2 pick 2 pick 2 pick pci-enable
  $10 pci-bar  over 0= if  2drop exit  then
  $4000 max map-mmio  dup 0= if  drop exit  then
  #nvme-found @ nvme >r
  r@ nv.bar0 !
  r@ nv-cap 4 + nv@ $f and  4 swap lshift  r@ nv.dstrd !
  r> nv-init-ctl if  1 #nvme-found +!  then ;

: nv-scan-bus  ( bus -- )
  pci-max-devs 0 do
    pci-max-fns 0 do
      dup j i pci-present? if
        dup j i pci-class@  2 = swap 8 = and swap 1 = and if
          dup j i nv-attach
        then
      then
    loop
  loop drop ;

: nvme-open  ( -- )
  #nvme-found @ 0< 0= if exit then
  0 #nvme-found !
  pci-init  ecam-base @ 0= if exit then
  ecam-buses @ 0 ?do  i nv-scan-bus  loop ;

\ ---- I/O submission with TD-36 timeout reset

: nv-io-run  ( nv -- status )  \ submit prepared I/O SQE; reset controller on timeout
  dup nv-ring-io  dup nv-wait-io
  dup 0< if  drop nv-init-ctl drop -263 throw  then
  nip ;

: nv-io-rw  ( slba nlb op nv -- status )
  >r  r@ nv.isq @ r@ nv.isq-tail @ nv-sq-entry nv-sqe-clear
  r@ nv-next-cid nv-sqe-cdw0!
  1 nv-sqe-nsid!
  r@ nv.buf @ >phys nv-sqe-prp1!
  nv-sqe-cdw12!
  dup $ffffffff and nv-sqe-cdw10!  32 rshift nv-sqe-cdw11!
  r> nv-io-run ;

\ ---- LBA translation (pure helpers, proven in proofs/OS4/Nvme.lean)

: nv-lba-512  ( u -- slba nlb )  2* 1 ;
: nv-lba-4k   ( u -- slba off )  dup 2 rshift  swap 3 and 10 lshift ;

\ ---- Block HAL

variable io-nv

: #disks     ( -- n )  nvme-open #nvme-found @ ;
: blk-count  ( n -- u )  dup #disks u< if  nvme nv.blocks @  else  drop 0  then ;

: nv-read-4k  ( addr u -- )  \ read 1 KiB block u from 4 KiB sector into addr
  nv-lba-4k swap  0 nv-op-read io-nv @ nv-io-rw if  2drop -33 throw  then
  io-nv @ nv.buf @ +  swap 1024 cmove ;

: nv-write-4k  ( addr u -- )  \ read-modify-write 1 KiB block u in 4 KiB sector
  nv-lba-4k >r  dup 0 nv-op-read io-nv @ nv-io-rw if  r> drop 2drop -34 throw  then
  swap  io-nv @ nv.buf @ r> +  1024 cmove
  0 nv-op-write io-nv @ nv-io-rw if  -34 throw  then ;

: blk-read  ( addr u n -- )
  2dup blk-count u< 0= if  -33 throw  then
  nvme io-nv !
  io-nv @ nv.lba-shift @ 9 = if
    nv-lba-512 nv-op-read io-nv @ nv-io-rw if  drop -33 throw  then
    io-nv @ nv.buf @ swap 1024 cmove
  else
    nv-read-4k
  then ;

: blk-write  ( addr u n -- )
  2dup blk-count u< 0= if  -34 throw  then
  nvme io-nv !
  io-nv @ nv.lba-shift @ 9 = if
    swap io-nv @ nv.buf @ 1024 cmove
    nv-lba-512 nv-op-write io-nv @ nv-io-rw if  -34 throw  then
  else
    nv-write-4k
  then ;

: blk-flush  ( n -- )
  dup #disks u< 0= if  -34 throw  then
  nvme >r
  r@ nv.isq @ r@ nv.isq-tail @ nv-sq-entry nv-sqe-clear
  nv-op-flush r@ nv-next-cid nv-sqe-cdw0!
  1 nv-sqe-nsid!
  r> nv-io-run if  -34 throw  then ;

: .nvme  ( -- )  \ list discovered NVMe controllers, serials, sizes and sector sizes
  #disks 0 ?do
    ." nvme" i (.) type ." : "
    i nvme >r
    r@ nv.serial 20 type ."  "
    r@ nv.blocks @ (.) type ."  blocks ("
    1 r> nv.lba-shift @ lshift (.) type ."  B sectors)" cr
  loop ;
