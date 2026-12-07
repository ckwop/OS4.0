\ keccak.fs: Keccak-f[1600], SHA3-256, SHA3-512, SHAKE128, SHAKE256 (FIPS 202).
\ Uses native 64-bit little-endian lanes directly in memory (AArch64 is LE), so
\ byte i of the 200-byte sponge state is simply `k-st i + c@`.

: k-rotl  ( x n -- x' )  ?dup if  2dup lshift -rot 64 swap - rshift or  then ;

create k-rc
  $0000000000000001 , $0000000000008082 , $800000000000808a , $8000000080008000 ,
  $000000000000808b , $0000000080000001 , $8000000080008081 , $8000000000008009 ,
  $000000000000008a , $0000000000000088 , $0000000080008009 , $000000008000000a ,
  $000000008000808b , $800000000000008b , $8000000000008089 , $8000000000008003 ,
  $8000000000008002 , $8000000000000080 , $000000000000800a , $800000008000000a ,
  $8000000080008081 , $8000000000008080 , $0000000080000001 , $8000000080008008 ,

create k-rot
   1 c,  3 c,  6 c, 10 c, 15 c, 21 c, 28 c, 36 c,
  45 c, 55 c,  2 c, 14 c, 27 c, 41 c, 56 c,  8 c,
  25 c, 43 c, 62 c, 18 c, 39 c, 61 c, 20 c, 44 c,

create k-pi
  10 c,  7 c, 11 c, 17 c, 18 c,  3 c,  5 c, 16 c,
   8 c, 21 c, 24 c,  4 c, 15 c, 23 c, 19 c, 13 c,
  12 c,  2 c, 20 c, 14 c, 22 c,  9 c,  6 c,  1 c,

create k-st  25 cells allot
create k-bc  5 cells allot
variable k-rate
variable k-pos

: k-lane  ( i -- addr )  cells k-st + ;
: k-mod5  ( n -- n' )  dup 5 < 0= if 5 - then ;

: k-theta  ( -- )
  5 0 do
    i k-lane @  i 5 + k-lane @ xor  i 10 + k-lane @ xor
    i 15 + k-lane @ xor  i 20 + k-lane @ xor
    i cells k-bc + !
  loop
  5 0 do
    i 4 + k-mod5 cells k-bc + @
    i 1 + k-mod5 cells k-bc + @ 1 k-rotl xor   ( d )
    25 0 do
      dup  j i + k-lane  dup @ rot xor swap !
    5 +loop
    drop
  loop ;

: k-rho-pi  ( -- )
  1 k-lane @                                    ( t )
  24 0 do
    i k-pi + c@                                 ( t j )
    dup k-lane @                                ( t j next-t )
    rot i k-rot + c@ k-rotl                     ( j next-t rotated )
    rot k-lane !                                ( next-t )
  loop drop ;

: k-chi  ( -- )
  25 0 do
    5 0 do  j i + k-lane @  i cells k-bc + !  loop
    5 0 do
      i cells k-bc + @
      i 1 + k-mod5 cells k-bc + @ invert
      i 2 + k-mod5 cells k-bc + @ and xor
      j i + k-lane !
    loop
  5 +loop ;

: keccak-f1600  ( -- )
  24 0 do
    k-theta
    k-rho-pi
    k-chi
    k-st @  i cells k-rc + @ xor  k-st !
  loop ;

\ ---- Streaming sponge API (for SHA3 and SHAKE XOFs)

: keccak-init  ( rate -- )
  k-rate !  0 k-pos !  k-st 200 0 fill ;

: keccak-absorb  ( addr len -- )
  over + swap ?do
    k-st k-pos @ +  dup c@  i c@ xor  swap c!
    1 k-pos +!
    k-pos @ k-rate @ = if  keccak-f1600  0 k-pos !  then
  loop ;

: keccak-pad  ( ds -- )
  k-st k-pos @ +  dup c@ rot xor swap c!
  k-st k-rate @ 1 - +  dup c@ $80 xor swap c!
  keccak-f1600
  0 k-pos ! ;

: keccak-squeeze  ( out len -- )
  over + swap ?do
    k-pos @ k-rate @ = if  keccak-f1600  0 k-pos !  then
    k-st k-pos @ + c@  i c!
    1 k-pos +!
  loop ;

\ ---- Standard FIPS 202 functions

: sha3-256  ( addr len out -- )
  >r  136 keccak-init  keccak-absorb  $06 keccak-pad  r> 32 keccak-squeeze ;

: sha3-512  ( addr len out -- )
  >r   72 keccak-init  keccak-absorb  $06 keccak-pad  r> 64 keccak-squeeze ;

: shake128-init  ( -- )  168 keccak-init ;
: shake128-final ( -- )  $1f keccak-pad ;
: shake128  ( addr len out outlen -- )
  >r >r  shake128-init  keccak-absorb  shake128-final  r> r> keccak-squeeze ;

: shake256-init  ( -- )  136 keccak-init ;
: shake256-final ( -- )  $1f keccak-pad ;
: shake256  ( addr len out outlen -- )
  >r >r  shake256-init  keccak-absorb  shake256-final  r> r> keccak-squeeze ;
