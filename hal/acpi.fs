\ acpi.fs: ACPI XSDT table discovery for EC2 / Graviton (milestone 12).
\ Maps ACPI tables via MAP-RAM (Limine rev 3 does not map ACPI_RECLAIMABLE
\ in the HHDM), validates table lengths and 8-bit checksums.

36 constant /acpi-hdr
65536 constant /acpi-map

variable xsdt-va                \ cached virtual address of XSDT, or 0

: acpi-sum  ( addr len -- byte )  \ 8-bit sum of bytes; valid ACPI table sums to 0
  0 swap  0 ?do  over i + c@ +  loop  nip $ff and ;

: acpi-hdr-ok?  ( table -- flag )  \ length >= 36, <= 65536, and checksum valid
  dup 0= if  drop false exit  then
  dup 4 + l@  dup /acpi-hdr <  over /acpi-map > or if  2drop false exit  then
  acpi-sum 0= ;

: acpi-entries  ( xsdt -- n )  \ number of 64-bit table pointers in XSDT
  4 + l@  dup /acpi-hdr < if  drop 0 exit  then
  /acpi-hdr -  3 rshift ;

: acpi-xsdt  ( -- xsdt | 0 )
  xsdt-va @ ?dup if exit then
  rsdp@ ?dup 0= if 0 exit then
  24 + @ ?dup 0= if 0 exit then
  /acpi-map map-ram  dup acpi-hdr-ok? 0= if  drop 0 exit  then
  dup xsdt-va ! ;

: acpi-find  ( sig32 -- table | 0 )  \ find ACPI table by little-endian 4-byte signature
  acpi-xsdt ?dup 0= if  drop 0 exit  then
  dup acpi-entries 0 ?do
    dup /acpi-hdr + i cells + @ ?dup if
      /acpi-map map-ram
      dup acpi-hdr-ok? if
        dup l@ 3 pick = if  nip nip unloop exit  then
      then drop
    then
  loop 2drop 0 ;

: .acpi  ( -- )  \ list all ACPI tables in XSDT
  acpi-xsdt ?dup 0= if  ." no XSDT" cr exit  then
  dup acpi-entries 0 ?do
    dup /acpi-hdr + i cells + @ ?dup if
      /acpi-map map-ram
      dup 4 type space  4 + l@ (.) type cr
    then
  loop drop ;
