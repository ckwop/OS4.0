\ pcie.fs: PCIe ECAM enumeration via ACPI MCFG (milestone 12).
\ Maps the ECAM configuration space with MAP-MMIO, scans buses/devices/functions,
\ decodes 32-bit and 64-bit MMIO BARs, and enables Memory Space + Bus Master.

$4746434d constant sig-mcfg     \ "MCFG"
16 constant pci-max-buses       \ 16 MiB ECAM window (buses 0..15)
32 constant pci-max-devs
8 constant pci-max-fns

variable ecam-base              \ mapped virtual base of PCIe ECAM, or 0
variable ecam-buses             \ number of buses mapped

: pci-init  ( -- )
  ecam-base @ if exit then
  sig-mcfg acpi-find ?dup 0= if exit then
  dup 4 + l@ 60 < if  drop exit  then
  dup 55 + c@  over 54 + c@ - 1+  pci-max-buses min  ecam-buses !
  44 + @  ecam-buses @ 20 lshift  map-mmio  ecam-base ! ;

: pci-cfg  ( bus dev fn reg -- addr )  \ ECAM virtual address of register reg
  $fff and
  swap 7 and 12 lshift or
  swap 31 and 15 lshift or
  swap 255 and 20 lshift or
  ecam-base @ + ;

: pci-c@  ( bus dev fn reg -- u )  pci-cfg c@ ;
: pci-w@  ( bus dev fn reg -- u )  pci-cfg w@ ;
: pci-l@  ( bus dev fn reg -- u )  pci-cfg l@ ;
: pci-w!  ( u bus dev fn reg -- )  pci-cfg w! ;
: pci-l!  ( u bus dev fn reg -- )  pci-cfg l! ;

: pci-present?  ( bus dev fn -- flag )  0 pci-w@ $ffff <> ;
: pci-vendor@   ( bus dev fn -- u )     0 pci-w@ ;
: pci-device@   ( bus dev fn -- u )     2 pci-w@ ;
: pci-class@    ( bus dev fn -- class sub progif )
  8 pci-l@  dup 24 rshift $ff and  over 16 rshift $ff and  rot 8 rshift $ff and ;

: pci-enable  ( bus dev fn -- )  \ enable Memory Space (bit 1) and Bus Master (bit 2)
  2 pick 2 pick 2 pick 4 pci-cfg  dup w@ 6 or  swap w!  drop 2drop ;

\ Decode 32-bit or 64-bit MMIO BAR base address (low 4 flag bits masked off).
: pci-bar-addr  ( low high is64? -- phys )
  if  32 lshift  else  drop 0  then  swap $fffffff0 and  or ;

: pci-bar64?  ( low -- flag )  1 rshift 3 and 2 = ;

variable pb-cfg
variable pb-low
variable pb-high
variable pb-64

: pci-bar  ( bus dev fn reg -- phys size )  \ read and size an MMIO BAR
  pci-cfg pb-cfg !
  pb-cfg @ l@  dup pb-low !
  dup 1 and if  drop 0 0 exit  then               \ I/O BAR, not MMIO
  pci-bar64? pb-64 !
  pb-64 @ if  pb-cfg @ 4 + l@  else  0  then  pb-high !
  \ Size BAR by writing all 1s, reading mask, and restoring
  $ffffffff pb-cfg @ l!
  pb-64 @ if  $ffffffff pb-cfg @ 4 + l!  then
  pb-cfg @ l@  $fffffff0 and
  pb-64 @ if  pb-cfg @ 4 + l@ 32 lshift or  invert 1+
          else  invert $ffffffff and 1+  then
  pb-low @ pb-cfg @ l!
  pb-64 @ if  pb-high @ pb-cfg @ 4 + l!  then
  >r  pb-low @ pb-high @ pb-64 @ pci-bar-addr  r> ;

: .pci-hex2  ( u -- )  base @ >r hex  0 <# # # #> type  r> base ! ;
: .pci-hex4  ( u -- )  base @ >r hex  0 <# # # # # #> type  r> base ! ;

: .pci-bus  ( bus -- )
  pci-max-devs 0 do
    pci-max-fns 0 do
      dup j i pci-present? if
        dup .pci-hex2 [char] : emit j .pci-hex2 [char] . emit i (.) type space
        dup j i pci-vendor@ .pci-hex4 [char] : emit dup j i pci-device@ .pci-hex4 space
        dup j i pci-class@ rot .pci-hex2 [char] / emit swap .pci-hex2 [char] / emit .pci-hex2 cr
      then
    loop
  loop drop ;

: .pci  ( -- )  \ list all PCIe devices on mapped buses
  pci-init  ecam-base @ 0= if  ." no MCFG" cr exit  then
  ecam-buses @ 0 ?do  i .pci-bus  loop ;
