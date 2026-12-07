\ mlkem.fs: ML-KEM-768 (FIPS 203) and X25519MLKEM768 hybrid key exchange.
\ Parameters: n=256, k=3, q=3329, eta1=2, eta2=2, du=10, dv=4.
\ Polynomials are 256 16-bit unsigned coefficients in [0, 3328] (512 bytes each).

3329 constant mk-q
512  constant /poly
1536 constant /vec                    \ k=3 polynomials

: mk-mod  ( x -- x' )  mk-q mod dup 0< if mk-q + then ;
: mk-add  ( a b -- c )  + dup mk-q < 0= if mk-q - then ;
: mk-sub  ( a b -- c )  - dup 0< if mk-q + then ;
: mk-mul  ( a b -- c )  * mk-q mod ;

: poly@  ( poly i -- c )  2 * + dup c@ swap 1 + c@ 8 lshift or ;
: poly!  ( c poly i -- )  2 * +  over $ff and over c!  swap 8 rshift $ff and swap 1 + c! ;
: vec-poly  ( vec i -- poly )  /poly * + ;

\ ---- Precompute FIPS 203 NTT zetas and basemul gammas at boot
create mk-zetas   128 2 * allot
create mk-gammas  128 2 * allot

: bitrev7  ( x -- r )
  0  7 0 do  1 lshift  over i rshift 1 and  or  loop  nip ;

: mk-pow17  ( e -- r )
  1 swap 0 ?do  17 mk-mul  loop ;

: mk-init-tables  ( -- )
  128 0 do
    i bitrev7
    dup mk-pow17          mk-zetas  i poly!
    2 * 1 + mk-pow17      mk-gammas i poly!
  loop ;
mk-init-tables

\ ---- NTT (FIPS 203 Algorithm 9) and InvNTT (Algorithm 10)

variable nt-p  variable nt-i  variable nt-len  variable nt-z

: mk-ntt  ( poly -- )
  nt-p !  1 nt-i !  128 nt-len !
  begin nt-len @ 2 < 0= while
    0 begin dup 256 < while
      mk-zetas nt-i @ poly@ nt-z !  1 nt-i +!
      dup nt-len @ + over do
        nt-p @ i nt-len @ + poly@  nt-z @ mk-mul       ( t )
        nt-p @ i poly@                                  ( t fj )
        2dup swap mk-sub  nt-p @ i nt-len @ + poly!
        mk-add            nt-p @ i poly!
      loop
      nt-len @ 2 * +
    repeat drop
    nt-len @ 1 rshift nt-len !
  repeat ;

: mk-intt  ( poly -- )
  nt-p !  127 nt-i !  2 nt-len !
  begin nt-len @ 128 > 0= while
    0 begin dup 256 < while
      mk-zetas nt-i @ poly@ nt-z !  -1 nt-i +!
      dup nt-len @ + over do
        nt-p @ i poly@                                  ( t )
        nt-p @ i nt-len @ + poly@                       ( t fjl )
        2dup mk-add  nt-p @ i poly!
        swap mk-sub  nt-z @ mk-mul  nt-p @ i nt-len @ + poly!
      loop
      nt-len @ 2 * +
    repeat drop
    nt-len @ 1 lshift nt-len !
  repeat
  256 0 do
    nt-p @ i poly@  3303 mk-mul  nt-p @ i poly!
  loop ;

\ ---- Polynomial arithmetic in NTT and coefficient domains

variable bm-a  variable bm-b  variable bm-o
variable bm-a0 variable bm-a1 variable bm-b0 variable bm-b1

: mk-basemul-acc  ( a b out -- )  \ out += a * b (in NTT domain)
  bm-o !  bm-b !  bm-a !
  128 0 do
    bm-a @ i 2 *     poly@ bm-a0 !
    bm-a @ i 2 * 1 + poly@ bm-a1 !
    bm-b @ i 2 *     poly@ bm-b0 !
    bm-b @ i 2 * 1 + poly@ bm-b1 !
    bm-a0 @ bm-b0 @ mk-mul
    bm-a1 @ bm-b1 @ mk-mul  mk-gammas i poly@ mk-mul  mk-add
    bm-o @ i 2 * poly@ mk-add  bm-o @ i 2 * poly!
    bm-a0 @ bm-b1 @ mk-mul  bm-a1 @ bm-b0 @ mk-mul  mk-add
    bm-o @ i 2 * 1 + poly@ mk-add  bm-o @ i 2 * 1 + poly!
  loop ;

: mk-poly-add  ( a b out -- )
  256 0 do
    2 pick i poly@  2 pick i poly@ mk-add  over i poly!
  loop drop 2drop ;

: mk-poly-sub  ( a b out -- )
  256 0 do
    2 pick i poly@  2 pick i poly@ mk-sub  over i poly!
  loop drop 2drop ;

\ ---- Sampling: SampleNTT (Algorithm 7) and SamplePolyCBD_2 (Algorithm 8)

create mk-seed 34 allot
create mk-xof  168 allot
variable sn-p  variable sn-j  variable sn-pos

variable sb0  variable sb1  variable sb2

: mk-sample-ntt  ( rho32 b1 b2 poly -- )
  sn-p !
  mk-seed 33 + c!  mk-seed 32 + c!  mk-seed 32 move
  shake128-init  mk-seed 34 keccak-absorb  shake128-final
  0 sn-j !
  begin sn-j @ 256 < while
    mk-xof 168 keccak-squeeze
    0 sn-pos !
    begin sn-pos @ 168 <  sn-j @ 256 < and while
      mk-xof sn-pos @ +     c@ sb0 !
      mk-xof sn-pos @ 1 + + c@ sb1 !
      mk-xof sn-pos @ 2 + + c@ sb2 !
      sb0 @  sb1 @ $0f and 8 lshift or
      dup mk-q < if  sn-p @ sn-j @ poly!  1 sn-j +!  else drop then
      sn-j @ 256 < if
        sb1 @ 4 rshift  sb2 @ 4 lshift or
        dup mk-q < if  sn-p @ sn-j @ poly!  1 sn-j +!  else drop then
      then
      3 sn-pos +!
    repeat
  repeat ;

create mk-cbd 128 allot

: mk-sample-cbd2  ( sigma32 n poly -- )
  >r  mk-seed 32 + c!  mk-seed 32 move
  mk-seed 33 mk-cbd 128 shake256
  r>
  128 0 do
    mk-cbd i + c@
    dup 1 and  over 1 rshift 1 and +            ( poly byte a0 )
    over 2 rshift 1 and  2 pick 3 rshift 1 and + ( poly byte a0 b0 )
    mk-sub  2 pick i 2 * poly!
    dup 4 rshift 1 and  over 5 rshift 1 and +
    over 6 rshift 1 and  rot 7 rshift 1 and +
    mk-sub  over i 2 * 1 + poly!
  loop drop ;

\ ---- ByteEncode / ByteDecode & Compress / Decompress (Algorithms 5 & 6)

: mk-encode12  ( poly out384 -- )
  128 0 do
    over i 2 *     poly@
    2 pick i 2 * 1 + poly@                      ( poly out c0 c1 )
    over $ff and            3 pick i 3 *     + c!
    swap 8 rshift  over $0f and 4 lshift or  2 pick i 3 * 1 + + c!
    4 rshift                over i 3 * 2 + + c!
  loop 2drop ;

variable d12-ok
: mk-decode12  ( in384 poly -- ok? )  \ checks every coeff < 3329 (FIPS 203 §7.2)
  true d12-ok !
  128 0 do
    over i 3 * +     c@ sb0 !
    over i 3 * 1 + + c@ sb1 !
    over i 3 * 2 + + c@ sb2 !
    sb0 @  sb1 @ $0f and 8 lshift or
    dup mk-q < 0= if false d12-ok ! then
    over i 2 * poly!
    sb1 @ 4 rshift  sb2 @ 4 lshift or
    dup mk-q < 0= if false d12-ok ! then
    over i 2 * 1 + poly!
  loop 2drop d12-ok @ ;

: mk-compress  ( x d -- y )
  dup >r  lshift 1664 +  mk-q /  1 r> lshift 1 - and ;

: mk-decompress  ( y d -- x )
  >r  mk-q *  1 r@ 1 - lshift +  r> rshift ;

\ Compress & ByteEncode d=10 (320 bytes per poly: 4 coeffs -> 5 bytes)
variable c10-0  variable c10-1  variable c10-2  variable c10-3

: mk-encode-c10  ( poly out320 -- )
  64 0 do
    over i 4 *     poly@ 10 mk-compress c10-0 !
    over i 4 * 1 + poly@ 10 mk-compress c10-1 !
    over i 4 * 2 + poly@ 10 mk-compress c10-2 !
    over i 4 * 3 + poly@ 10 mk-compress c10-3 !
    c10-0 @          $ff and                                over i 5 *     + c!
    c10-0 @ 8 rshift  c10-1 @ 2 lshift or  $ff and          over i 5 * 1 + + c!
    c10-1 @ 6 rshift  c10-2 @ 4 lshift or  $ff and          over i 5 * 2 + + c!
    c10-2 @ 4 rshift  c10-3 @ 6 lshift or  $ff and          over i 5 * 3 + + c!
    c10-3 @ 2 rshift  $ff and                               over i 5 * 4 + + c!
  loop 2drop ;

\ ByteDecode & Decompress d=10 (320 bytes -> poly)
: mk-decode-c10  ( in320 poly -- )
  64 0 do
    over i 5 * +
    dup     c@  over 1 + c@ 8 lshift or  $3ff and  10 mk-decompress  2 pick i 4 *     poly!
    dup 1 + c@ 2 rshift  over 2 + c@ 6 lshift or  $3ff and  10 mk-decompress  2 pick i 4 * 1 + poly!
    dup 2 + c@ 4 rshift  over 3 + c@ 4 lshift or  $3ff and  10 mk-decompress  2 pick i 4 * 2 + poly!
    dup 3 + c@ 6 rshift  swap 4 + c@ 2 lshift or  $3ff and  10 mk-decompress  over   i 4 * 3 + poly!
  loop 2drop ;

\ Compress & ByteEncode d=4 (128 bytes per poly: 2 coeffs -> 1 byte)
: mk-encode-c4  ( poly out128 -- )
  128 0 do
    over i 2 *     poly@ 4 mk-compress
    2 pick i 2 * 1 + poly@ 4 mk-compress 4 lshift or
    over i + c!
  loop 2drop ;

\ ByteDecode & Decompress d=4 (128 bytes -> poly)
: mk-decode-c4  ( in128 poly -- )
  128 0 do
    over i + c@
    dup $0f and  4 mk-decompress  2 pick i 2 *     poly!
    4 rshift     4 mk-decompress  over   i 2 * 1 + poly!
  loop 2drop ;

\ Message encode/decode d=1 (32 bytes <-> poly)
: mk-decode-m  ( m32 poly -- )
  256 0 do
    over i 3 rshift + c@  i 7 and rshift  1 and  1665 *
    over i poly!
  loop 2drop ;

: mk-encode-m  ( poly m32 -- )
  dup 32 0 fill
  256 0 do
    over i poly@ 1 mk-compress  i 7 and lshift
    over i 3 rshift +  dup c@ rot or swap c!
  loop 2drop ;

\ ---- ML-KEM-768 Scratch Buffers & Algorithms 13–21

create mk-v1  /vec allot              \ vector 1 (s_hat / y_hat / t_hat)
create mk-v2  /vec allot              \ vector 2 (e_hat / u)
create mk-v3  /vec allot              \ vector 3 (t_hat / e1)
create mk-a   /poly allot             \ single A[i][j] poly (streamed, saves 4 KiB!)
create mk-p1  /poly allot             \ scratch poly 1
create mk-p2  /poly allot             \ scratch poly 2
create mk-g   64 allot                \ SHA3-512 output (rho||sigma or K||r)
create mk-h   32 allot                \ H(ek)
create mk-in  64 allot                \ G input (m||H(ek) or d||k)
create mk-ct2 1088 allot              \ re-encrypted ct for Decaps
create mk-kb  32 allot                \ implicit rejection K_bar
create mk-mp  32 allot                \ decrypted m'

\ K-PKE.KeyGen ( d32 ek1184 dk1152 -- )
variable kp-ek  variable kp-dk
: kpke-keygen  ( d32 ek1184 dk1152 -- )
  kp-dk !  kp-ek !
  mk-in 32 move  3 mk-in 32 + c!
  mk-in 33 mk-g sha3-512                        \ mk-g[0..31]=rho, [32..63]=sigma
  3 0 do
    mk-g 32 +  i      mk-v1 i vec-poly mk-sample-cbd2   \ s[i]
    mk-v1 i vec-poly mk-ntt                              \ s_hat[i]
    mk-g 32 +  i 3 +  mk-v2 i vec-poly mk-sample-cbd2   \ e[i]
    mk-v2 i vec-poly mk-ntt                              \ e_hat[i]
  loop
  3 0 do
    mk-v3 i vec-poly /poly 0 fill
    3 0 do
      mk-g  i j  mk-a mk-sample-ntt                      \ A_hat[j][i] (j=outer, i=inner!)
      mk-a  mk-v1 i vec-poly  mk-v3 j vec-poly mk-basemul-acc
    loop
    mk-v3 i vec-poly  mk-v2 i vec-poly  mk-v3 i vec-poly mk-poly-add
    pause
  loop
  3 0 do
    mk-v3 i vec-poly  kp-ek @ i 384 * +  mk-encode12
    mk-v1 i vec-poly  kp-dk @ i 384 * +  mk-encode12
  loop
  mk-g  kp-ek @ 1152 +  32 move ;

\ K-PKE.Encrypt ( ek1184 m32 r32 ct1088 -- ok? )
variable ke-ek  variable ke-m  variable ke-r  variable ke-ct
: kpke-encrypt  ( ek1184 m32 r32 ct1088 -- ok? )
  ke-ct !  ke-r !  ke-m !  ke-ek !
  \ Decode t_hat into mk-v3 (validating coeffs < q)
  true
  3 0 do
    ke-ek @ i 384 * +  mk-v3 i vec-poly mk-decode12 and
  loop
  0= if false exit then
  \ Sample y -> mk-v1 (NTT), e1 -> mk-v2, e2 -> mk-p2
  3 0 do
    ke-r @  i      mk-v1 i vec-poly mk-sample-cbd2
    mk-v1 i vec-poly mk-ntt
    ke-r @  i 3 +  mk-v2 i vec-poly mk-sample-cbd2
  loop
  ke-r @  6  mk-p2 mk-sample-cbd2
  \ u[i] = InvNTT(sum_j A_hat^T[i][j] * y_hat[j]) + e1[i]
  3 0 do
    mk-p1 /poly 0 fill
    3 0 do
      ke-ek @ 1152 +  j i  mk-a mk-sample-ntt            \ A_hat^T[j][i] = A_hat[i][j] -> (j, i)
      mk-a  mk-v1 i vec-poly  mk-p1 mk-basemul-acc
    loop
    mk-p1 mk-intt
    mk-p1  mk-v2 i vec-poly  mk-p1 mk-poly-add
    mk-p1  ke-ct @ i 320 * +  mk-encode-c10
    pause
  loop
  \ v = InvNTT(t_hat^T * y_hat) + e2 + mu
  mk-p1 /poly 0 fill
  3 0 do
    mk-v3 i vec-poly  mk-v1 i vec-poly  mk-p1 mk-basemul-acc
  loop
  mk-p1 mk-intt
  mk-p1 mk-p2 mk-p1 mk-poly-add
  ke-m @ mk-p2 mk-decode-m
  mk-p1 mk-p2 mk-p1 mk-poly-add
  mk-p1  ke-ct @ 960 +  mk-encode-c4
  true ;

\ K-PKE.Decrypt ( dk1152 ct1088 m32 -- )
variable kd-dk  variable kd-ct  variable kd-m
: kpke-decrypt  ( dk1152 ct1088 m32 -- )
  kd-m !  kd-ct !  kd-dk !
  3 0 do
    kd-ct @ i 320 * +  mk-v1 i vec-poly mk-decode-c10
    mk-v1 i vec-poly mk-ntt
    kd-dk @ i 384 * +  mk-v2 i vec-poly mk-decode12 drop
  loop
  mk-p1 /poly 0 fill
  3 0 do
    mk-v2 i vec-poly  mk-v1 i vec-poly  mk-p1 mk-basemul-acc
  loop
  mk-p1 mk-intt
  kd-ct @ 960 +  mk-p2 mk-decode-c4
  mk-p2 mk-p1 mk-p1 mk-poly-sub
  mk-p1 kd-m @ mk-encode-m ;

\ ---- Public FIPS 203 ML-KEM-768 API

variable mg-d  variable mg-z  variable mg-ek  variable mg-dk

: mlkem-keygen-derand  ( d32 z32 ek1184 dk2400 -- )
  mg-dk !  mg-ek !  mg-z !  mg-d !
  mg-d @  mg-ek @  mg-dk @  kpke-keygen
  mg-ek @  mg-dk @ 1152 +  1184 move
  mg-ek @ 1184  mg-dk @ 2336 +  sha3-256
  mg-z @   mg-dk @ 2368 +  32 move ;

variable me-ek  variable me-m  variable me-ct  variable me-ss

: mlkem-encaps-derand  ( ek1184 m32 ct1088 ss32 -- ok? )
  me-ss !  me-ct !  me-m !  me-ek !
  me-m @  mk-in  32 move
  me-ek @ 1184  mk-in 32 +  sha3-256
  mk-in 64  mk-g  sha3-512                      \ mk-g[0..31]=K, [32..63]=r
  me-ek @  me-m @  mk-g 32 +  me-ct @  kpke-encrypt
  dup if  mk-g  me-ss @  32 move  then ;

: tls-random-bytes  ( addr len -- )
  0 ?do  random $ff and  over i + c!  loop drop ;

create me-rand 32 allot
: mlkem-encaps  ( ek1184 ct1088 ss32 -- ok? )
  >r >r  me-rand 32 tls-random-bytes  me-rand  r> r>  mlkem-encaps-derand ;

variable md-dk  variable md-ct  variable md-ss

: mlkem-decaps  ( dk2400 ct1088 ss32 -- )
  md-ss !  md-ct !  md-dk !
  md-dk @  md-ct @  mk-mp  kpke-decrypt
  mk-mp  mk-in  32 move
  md-dk @ 2336 +  mk-in 32 +  32 move
  mk-in 64  mk-g  sha3-512                      \ mk-g[0..31]=K', [32..63]=r'
  \ K_bar = SHAKE256(z || ct, 32)
  shake256-init
  md-dk @ 2368 + 32 keccak-absorb
  md-ct @ 1088 keccak-absorb
  shake256-final
  mk-kb 32 keccak-squeeze
  \ Re-encrypt
  md-dk @ 1152 +  mk-mp  mk-g 32 +  mk-ct2  kpke-encrypt drop
  \ Constant-time select K' if ct == ct2 else K_bar
  md-ct @ mk-ct2 1088 bytes-differ 0=           ( eq-mask: -1 if equal else 0 )
  32 0 do
    mk-g i + c@ over and
    mk-kb i + c@ 2 pick invert and  or
    md-ss @ i + c!
  loop drop ;

\ ---- Hybrid X25519MLKEM768 Server Encapsulation (draft-ietf-tls-ecdhe-mlkem)
\ Client key_share: ML-KEM-768 ek (1184 B) || X25519 pub (32 B) = 1216 B
\ Server key_share: ML-KEM-768 ct (1088 B) || X25519 pub (32 B) = 1120 B
\ Shared secret:    ML-KEM-768 ss (32 B)   || X25519 ss (32 B)  = 64 B

create hy-sk 32 allot
variable hy-cli  variable hy-srv  variable hy-ss

: x25519mlkem768-server  ( cli1216 srv1120 ss64 -- ok? )
  hy-ss !  hy-srv !  hy-cli !
  hy-cli @  hy-srv @  hy-ss @  mlkem-encaps  0= if false exit then
  hy-sk 32 tls-random-bytes
  hy-sk  hy-srv @ 1088 +  x25519-base
  hy-sk  hy-cli @ 1184 +  hy-ss @ 32 +  x25519
  hy-sk 32 0 fill
  true ;
