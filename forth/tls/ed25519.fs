\ ed25519.fs: SHA-512 (FIPS 180-4) and Ed25519 signing (RFC 8032).
\ Reuses GF(2^255-19) field arithmetic (`fe-*`) from x25519.fs.

: ror64  ( x n -- x' )  2dup rshift -rot 64 swap - lshift or ;
: be64@  ( addr -- u64 )
  0  8 0 do  8 lshift  over i + c@ or  loop nip ;
: be64!  ( u64 addr -- )
  8 0 do  over 56 i 8 * - rshift $ff and  over i + c!  loop 2drop ;

\ ---- SHA-512 (FIPS 180-4)

create k512
  $428a2f98d728ae22 , $7137449123ef65cd , $b5c0fbcfec4d3b2f , $e9b5dba58189dbbc ,
  $3956c25bf348b538 , $59f111f1b605d019 , $923f82a4af194f9b , $ab1c5ed5da6d8118 ,
  $d807aa98a3030242 , $12835b0145706fbe , $243185be4ee4b28c , $550c7dc3d5ffb4e2 ,
  $72be5d74f27b896f , $80deb1fe3b1696b1 , $9bdc06a725c71235 , $c19bf174cf692694 ,
  $e49b69c19ef14ad2 , $efbe4786384f25e3 , $0fc19dc68b8cd5b5 , $240ca1cc77ac9c65 ,
  $2de92c6f592b0275 , $4a7484aa6ea6e483 , $5cb0a9dcbd41fbd4 , $76f988da831153b5 ,
  $983e5152ee66dfab , $a831c66d2db43210 , $b00327c898fb213f , $bf597fc7beef0ee4 ,
  $c6e00bf33da88fc2 , $d5a79147930aa725 , $06ca6351e003826f , $142929670a0e6e70 ,
  $27b70a8546d22ffc , $2e1b21385c26c926 , $4d2c6dfc5ac42aed , $53380d139d95b3df ,
  $650a73548baf63de , $766a0abb3c77b2a8 , $81c2c92e47edaee6 , $92722c851482353b ,
  $a2bfe8a14cf10364 , $a81a664bbc423001 , $c24b8b70d0f89791 , $c76c51a30654be30 ,
  $d192e819d6ef5218 , $d69906245565a910 , $f40e35855771202a , $106aa07032bbd1b8 ,
  $19a4c116b8d2d0c8 , $1e376c085141ab53 , $2748774cdf8eeb99 , $34b0bcb5e19b48a8 ,
  $391c0cb3c5c95a63 , $4ed8aa4ae3418acb , $5b9cca4f7763e373 , $682e6ff3d6b2b8a3 ,
  $748f82ee5defb2fc , $78a5636f43172f60 , $84c87814a1f0ab72 , $8cc702081a6439ec ,
  $90befffa23631e28 , $a4506cebde82bde9 , $bef9a3f7b2c67915 , $c67178f2e372532b ,
  $ca273eceea26619c , $d186b8c721c0c207 , $eada7dd6cde0eb1e , $f57d4f7fee6ed178 ,
  $06f067aa72176fba , $0a637dc5a2c898a6 , $113f9804bef90dae , $1b710b35131c471b ,
  $28db77f523047d84 , $32caab7b40c72493 , $3c9ebe0a15c9bebc , $431d67c49c100d4c ,
  $4cc5d4becb3e42b6 , $597f299cfc657e2a , $5fcb6fab3ad6faec , $6c44198c4a475817 ,

create h512-init
  $6a09e667f3bcc908 , $bb67ae8584caa73b , $3c6ef372fe94f82b , $a54ff53a5f1d36f1 ,
  $510e527fade682d1 , $9b05688c2b3e6c1f , $1f83d9abfb41bd6b , $5be0cd19137e2179 ,

create s5-h   8 cells allot
create s5-v   8 cells allot
create s5-w  80 cells allot
create s5-buf 128 allot
variable s5-cnt

: s5w@  ( i -- x )  cells s5-w + @ ;
: s5w!  ( x i -- )  cells s5-w + ! ;
: s5v@  ( i -- x )  cells s5-v + @ ;
: s5v!  ( x i -- )  cells s5-v + ! ;

: s5-compress  ( addr -- )
  16 0 do  dup i 8 * + be64@  i s5w!  loop drop
  80 16 do
    i 2 - s5w@   dup 19 ror64  over 61 ror64 xor  swap 6 rshift xor
    i 7 - s5w@   +
    i 15 - s5w@  dup  1 ror64  over  8 ror64 xor  swap 7 rshift xor  +
    i 16 - s5w@  +  i s5w!
  loop
  s5-h s5-v 8 cells move
  80 0 do
    7 s5v@
    4 s5v@  dup 14 ror64  over 18 ror64 xor  swap 41 ror64 xor  +
    4 s5v@ 5 s5v@ and  4 s5v@ invert 6 s5v@ and  xor  +
    i cells k512 + @  +  i s5w@  +                               ( t1 )
    0 s5v@  dup 28 ror64  over 34 ror64 xor  swap 39 ror64 xor
    0 s5v@ 1 s5v@ and  0 s5v@ 2 s5v@ and xor  1 s5v@ 2 s5v@ and xor  +  ( t1 t2 )
    6 s5v@ 7 s5v!  5 s5v@ 6 s5v!  4 s5v@ 5 s5v!
    over 3 s5v@ + 4 s5v!
    2 s5v@ 3 s5v!  1 s5v@ 2 s5v!  0 s5v@ 1 s5v!
    + 0 s5v!
  loop
  8 0 do  i cells s5-h +  dup @ i s5v@ +  swap !  loop ;

: sha512-init  ( -- )  h512-init s5-h 8 cells move  0 s5-cnt ! ;
: sha512-byte  ( c -- )
  s5-cnt @ 127 and s5-buf + c!  1 s5-cnt +!
  s5-cnt @ 127 and 0= if s5-buf s5-compress then ;
: sha512-update  ( addr len -- )  over + swap ?do  i c@ sha512-byte  loop ;
: sha512-final  ( out64 -- )
  s5-cnt @ 8 *
  $80 sha512-byte
  begin s5-cnt @ 127 and 112 <> while 0 sha512-byte repeat
  8 0 do 0 sha512-byte loop                     \ high 64 bits of 128-bit bit-length
  8 0 do  dup 56 i 8 * - rshift $ff and sha512-byte  loop drop
  8 0 do  s5-h i cells + @  over i 8 * + be64!  loop drop ;
: sha512  ( addr len out64 -- )  >r sha512-init sha512-update r> sha512-final ;

\ ---- Ed25519 Extended Twisted Edwards Group (X, Y, Z, T) (each point = 160 bytes)

160 constant /ge
: ge-x  ( p -- fe )  ;
: ge-y  ( p -- fe )  40 + ;
: ge-z  ( p -- fe )  80 + ;
: ge-t  ( p -- fe )  120 + ;

: ge-id  ( p -- )
  dup ge-x fe-zero  dup ge-y fe-one  dup ge-z fe-one  ge-t fe-zero ;

: ge-copy  ( src dst -- )  /ge move ;

\ Constant-time conditional copy: if bit=1, dst := src
: ge-cmov  ( src dst bit -- )
  negate                                        ( src dst mask )
  20 0 do
    2 pick i cells + @  2 pick i cells + @ xor  over and
    2 pick i cells + @ xor  2 pick i cells + !
  loop drop 2drop ;

\ Constants: d = -121665/121666 mod p, 2*d, and Basepoint B (X, Y, Z=1, T=X*Y)
create ed-d-bytes
  $a3 c, $78 c, $59 c, $13 c, $ca c, $4d c, $eb c, $75 c,
  $ab c, $d8 c, $41 c, $41 c, $4d c, $0a c, $70 c, $00 c,
  $98 c, $e8 c, $79 c, $77 c, $79 c, $40 c, $c7 c, $8c c,
  $73 c, $fe c, $6f c, $2b c, $ee c, $6c c, $03 c, $52 c,
create ed-bx-bytes
  $1a c, $d5 c, $25 c, $8f c, $60 c, $2d c, $56 c, $c9 c,
  $b2 c, $a7 c, $25 c, $95 c, $60 c, $c7 c, $2c c, $69 c,
  $5c c, $dc c, $d6 c, $fd c, $31 c, $e2 c, $a4 c, $c0 c,
  $fe c, $53 c, $6e c, $cd c, $d3 c, $36 c, $69 c, $21 c,
create ed-by-bytes
  $58 c, $66 c, $66 c, $66 c, $66 c, $66 c, $66 c, $66 c,
  $66 c, $66 c, $66 c, $66 c, $66 c, $66 c, $66 c, $66 c,
  $66 c, $66 c, $66 c, $66 c, $66 c, $66 c, $66 c, $66 c,
  $66 c, $66 c, $66 c, $66 c, $66 c, $66 c, $66 c, $66 c,

create ed-d   40 allot
create ed-2d  40 allot
create ed-B  /ge allot

: ed-init-consts  ( -- )
  ed-d-bytes  ed-d  fe-frombytes
  ed-d ed-d ed-2d fe-add  ed-2d fe-carry
  ed-bx-bytes ed-B ge-x fe-frombytes
  ed-by-bytes ed-B ge-y fe-frombytes
  ed-B ge-z fe-one
  ed-B ge-x  ed-B ge-y  ed-B ge-t  fe-mul ;
ed-init-consts

\ Complete unified addition for twisted Edwards a = -1 (RFC 8032 §5.1.4)
create ea-A 40 allot  create ea-B 40 allot  create ea-C 40 allot  create ea-D 40 allot
create ea-E 40 allot  create ea-F 40 allot  create ea-G 40 allot  create ea-H 40 allot
create ea-t1 40 allot create ea-t2 40 allot
variable ea-p  variable ea-q  variable ea-o

: ge-add  ( p q out -- )
  ea-o !  ea-q !  ea-p !
  ea-p @ ge-y  ea-p @ ge-x  ea-t1 fe-sub
  ea-q @ ge-y  ea-q @ ge-x  ea-t2 fe-sub
  ea-t1 ea-t2 ea-A fe-mul
  ea-p @ ge-y  ea-p @ ge-x  ea-t1 fe-add
  ea-q @ ge-y  ea-q @ ge-x  ea-t2 fe-add
  ea-t1 ea-t2 ea-B fe-mul
  ea-p @ ge-t  ea-q @ ge-t  ea-t1 fe-mul   ea-t1 ed-2d ea-C fe-mul
  ea-p @ ge-z  ea-q @ ge-z  ea-t1 fe-mul   ea-t1 ea-t1 ea-D fe-add
  ea-B ea-A ea-E fe-sub
  ea-D ea-C ea-F fe-sub
  ea-D ea-C ea-G fe-add
  ea-B ea-A ea-H fe-add
  ea-E ea-F  ea-o @ ge-x fe-mul
  ea-G ea-H  ea-o @ ge-y fe-mul
  ea-E ea-H  ea-o @ ge-t fe-mul
  ea-F ea-G  ea-o @ ge-z fe-mul ;

\ Constant-time scalar multiplication: out = scalar32 * B
create es-r /ge allot  create es-p /ge allot  create es-t /ge allot
variable es-sc

: ge-scalarmult-base  ( scalar32 out -- )
  >r  es-sc !
  es-r ge-id
  ed-B es-p ge-copy
  256 0 do
    es-r es-p es-t ge-add
    es-t es-r  es-sc @ i 3 rshift + c@  i 7 and rshift  1 and  ge-cmov
    es-p es-p es-p ge-add
    i 31 and 31 = if pause then
  loop
  es-r r> ge-copy ;

create ep-zi 40 allot  create ep-x 40 allot  create ep-y 40 allot
create ep-xb 32 allot

: ge-tobytes  ( p out32 -- )
  >r
  dup ge-z ep-zi fe-inv
  dup ge-x ep-zi ep-x fe-mul
      ge-y ep-zi ep-y fe-mul
  ep-x ep-xb fe-tobytes
  ep-y r@ fe-tobytes
  r@ 31 + c@  ep-xb c@ 1 and 7 lshift  or  r> 31 + c! ;

\ ---- Scalar Arithmetic mod L (L = 2^252 + 27742317777372353535851937790883648493)
\ Uses exact 512-bit binary long division mod L (8 x 64-bit LE cells, zero magic constants).

create ed-L
  $5812631a5cf5d3ed , $14def9dea2f79cd6 , $0000000000000000 , $1000000000000000 ,

create sc-rem 5 cells allot           \ 320-bit remainder (4 cells + 1 overflow cell)
create sc-a   4 cells allot
create sc-b   4 cells allot
create sc-p   8 cells allot

variable sh-c
: sc-shl1  ( rem5 bit -- )
  sh-c !
  5 0 do
    dup i cells + @
    dup 63 rshift  swap 1 lshift  sh-c @ or
    2 pick i cells + !
    sh-c !
  loop drop ;

: sc-ge-L?  ( -- flag )
  sc-rem 4 cells + @ 0<> if true exit then
  4 0 do
    3 i -
    sc-rem over cells + @  ed-L rot cells + @
    2dup <> if u< 0= unloop exit then
    2drop
  loop true ;

variable sb-b
: sc-sub-L  ( -- )
  0 sb-b !
  4 0 do
    sc-rem i cells + @  ed-L i cells + @  sb-b @  ( a b bor )
    2 pick over u< if 1 else 0 then sb-b !        \ b1: a < bor
    rot swap -  swap                              ( a' b )
    2dup u< if 1 else 0 then sb-b @ or sb-b !     \ b2: a' < b
    -  sc-rem i cells + !
  loop
  sc-rem 4 cells + @  sb-b @ -  sc-rem 4 cells + ! ;

\ Reduce 64 LE bytes mod L -> 32 LE bytes
variable sc-out  variable sc-c

: sc-reduce  ( in64 out32 -- )
  sc-out !
  sc-rem 5 cells 0 fill
  512 0 do
    511 i -
    over over 3 rshift + c@  swap 7 and rshift  1 and
    sc-rem swap sc-shl1
    sc-ge-L? if sc-sub-L then
  loop drop
  4 0 do  sc-rem i cells + @  sc-out @ i 8 * + le64!  loop ;

\ Compute (a32 * b32 + c32) mod L -> out32
create sc-tmp 64 allot

: sc-muladd  ( a32 b32 c32 out32 -- )
  >r  sc-c !
  4 0 do  dup i 8 * + le64@  sc-b i cells + !  loop drop
  4 0 do  dup i 8 * + le64@  sc-a i cells + !  loop drop
  sc-p 8 cells 0 fill
  4 0 do  sc-c @ i 8 * + le64@  sc-p i cells + !  loop
  \ Schoolbook 4x4 64-bit multiply-accumulate into sc-p[0..7]
  4 0 do
    4 0 do
      sc-a j cells + @  sc-b i cells + @  um*   ( lo hi )
      swap  sc-p i j + cells +                  ( hi lo addr )
      dup @  rot +                              ( hi addr sum )
      dup 2 pick @ u< if 1 else 0 then          ( hi addr sum c1 )
      >r  swap !  r> +                          ( hi+c1 )
      i j + 1 +  begin over 0<> while           ( carry idx )
        swap  over cells sc-p +                 ( idx carry addr )
        dup @  rot +                            ( idx addr sum )
        dup 2 pick @ u< if 1 else 0 then        ( idx addr sum c2 )
        >r  swap !  r>  swap 1 +                ( c2 idx+1 )
      repeat 2drop
    loop
  loop
  8 0 do  sc-p i cells + @  sc-tmp i 8 * + le64!  loop
  sc-tmp r> sc-reduce ;

\ ---- Public RFC 8032 Ed25519 API

create ed-az  64 allot
create ed-r   32 allot
create ed-h   64 allot
create ed-k   32 allot
create ed-pub 32 allot
create ed-pt /ge allot

: ed-clamp  ( addr32 -- )
  dup c@ $f8 and over c!
  31 + dup c@ $7f and $40 or swap c! ;

: ed25519-pubkey  ( seed32 pub32 -- )
  >r  32 ed-az sha512
  ed-az ed-clamp
  ed-az ed-pt ge-scalarmult-base
  ed-pt r> ge-tobytes ;

variable es-msg  variable es-mlen  variable es-sig

: ed25519-sign  ( seed32 msg len sig64 -- )
  es-sig !  es-mlen !  es-msg !
  32 ed-az sha512
  ed-az ed-clamp
  ed-az ed-pt ge-scalarmult-base
  ed-pt ed-pub ge-tobytes
  \ r = SHA-512(prefix || msg) mod L
  sha512-init  ed-az 32 + 32 sha512-update  es-msg @ es-mlen @ sha512-update  ed-h sha512-final
  ed-h ed-r sc-reduce
  \ R = r * B -> sig[0..31]
  ed-r ed-pt ge-scalarmult-base
  ed-pt es-sig @ ge-tobytes
  \ k = SHA-512(R || pub || msg) mod L
  sha512-init
  es-sig @ 32 sha512-update
  ed-pub   32 sha512-update
  es-msg @ es-mlen @ sha512-update
  ed-h sha512-final
  ed-h ed-k sc-reduce
  \ S = (k * a + r) mod L -> sig[32..63]
  ed-k ed-az ed-r  es-sig @ 32 +  sc-muladd ;
