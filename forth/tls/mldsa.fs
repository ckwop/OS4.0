\ mldsa.fs: FIPS 204 ML-DSA-65 (Dilithium3) post-quantum digital signatures.
\ Implements Pure ML-DSA-65 signing (`mldsa65-sign`) for TLS 1.3 CertificateVerify
\ (signature scheme 0x0905), verified directly against OpenSSL 3.5.7.
\ Parameters: q=8380417, n=256, k=6, l=5, eta=4, tau=49, gamma1=2^19,
\             gamma2=261888, beta=196, omega=55, d=13, lambda=192 (c_tilde=48B).

8380417 constant md-q
8347681 constant md-ninv        \ 256^-1 mod q
 524288 constant md-g1          \ gamma1 = 2^19
 261888 constant md-g2          \ gamma2 = (q-1)/32
 523776 constant md-2g2         \ 2*gamma2
    196 constant md-beta        \ tau * eta = 49 * 4
     55 constant md-omega
   2048 constant /md-poly       \ 256 cells (64-bit each, values in [0, q-1])

: md@  ( poly i -- x )  cells + @ ;
: md!  ( x poly i -- )  cells + ! ;

: md-add  ( a b -- c )  + dup md-q < 0= if md-q - then ;
: md-sub  ( a b -- c )  - dup 0< if md-q + then ;
: md-mul  ( a b -- c )  * md-q mod ;
: md-modq ( x -- c )    md-q mod dup 0< if md-q + then ;

\ Centered infinity norm: |x mod+- q|
: md-abs  ( x -- |x| )  dup 4190208 > if md-q swap - then ;

\ ---- 256-entry NTT zetas: 1753^BitRev8(k) mod 8380417

create md-zetas
        1 , 4808194 , 3765607 , 3761513 , 5178923 , 5496691 , 5234739 , 5178987 ,
  7778734 , 3542485 , 2682288 , 2129892 , 3764867 , 7375178 ,  557458 , 7159240 ,
  5010068 , 4317364 , 2663378 , 6705802 , 4855975 , 7946292 ,  676590 , 7044481 ,
  5152541 , 1714295 , 2453983 , 1460718 , 7737789 , 4795319 , 2815639 , 2283733 ,
  3602218 , 3182878 , 2740543 , 4793971 , 5269599 , 2101410 , 3704823 , 1159875 ,
   394148 ,  928749 , 1095468 , 4874037 , 2071829 , 4361428 , 3241972 , 2156050 ,
  3415069 , 1759347 , 7562881 , 4805951 , 3756790 , 6444618 , 6663429 , 4430364 ,
  5483103 , 3192354 ,  556856 , 3870317 , 2917338 , 1853806 , 3345963 , 1858416 ,
  3073009 , 1277625 , 5744944 , 3852015 , 4183372 , 5157610 , 5258977 , 8106357 ,
  2508980 , 2028118 , 1937570 , 4564692 , 2811291 , 5396636 , 7270901 , 4158088 ,
  1528066 ,  482649 , 1148858 , 5418153 , 7814814 ,  169688 , 2462444 , 5046034 ,
  4213992 , 4892034 , 1987814 , 5183169 , 1736313 ,  235407 , 5130263 , 3258457 ,
  5801164 , 1787943 , 5989328 , 6125690 , 3482206 , 4197502 , 7080401 , 6018354 ,
  7062739 , 2461387 , 3035980 ,  621164 , 3901472 , 7153756 , 2925816 , 3374250 ,
  1356448 , 5604662 , 2683270 , 5601629 , 4912752 , 2312838 , 7727142 , 7921254 ,
   348812 , 8052569 , 1011223 , 6026202 , 4561790 , 6458164 , 6143691 , 1744507 ,
     1753 , 6444997 , 5720892 , 6924527 , 2660408 , 6600190 , 8321269 , 2772600 ,
  1182243 ,   87208 ,  636927 , 4415111 , 4423672 , 6084020 , 5095502 , 4663471 ,
  8352605 ,  822541 , 1009365 , 5926272 , 6400920 , 1596822 , 4423473 , 4620952 ,
  6695264 , 4969849 , 2678278 , 4611469 , 4829411 ,  635956 , 8129971 , 5925040 ,
  4234153 , 6607829 , 2192938 , 6653329 , 2387513 , 4768667 , 8111961 , 5199961 ,
  3747250 , 2296099 , 1239911 , 4541938 , 3195676 , 2642980 , 1254190 , 8368000 ,
  2998219 ,  141835 , 8291116 , 2513018 , 7025525 ,  613238 , 7070156 , 6161950 ,
  7921677 , 6458423 , 4040196 , 4908348 , 2039144 , 6500539 , 7561656 , 6201452 ,
  6757063 , 2105286 , 6006015 , 6346610 ,  586241 , 7200804 ,  527981 , 5637006 ,
  6903432 , 1994046 , 2491325 , 6987258 ,  507927 , 7192532 , 7655613 , 6545891 ,
  5346675 , 8041997 , 2647994 , 3009748 , 5767564 , 4148469 ,  749577 , 4357667 ,
  3980599 , 2569011 , 6764887 , 1723229 , 1665318 , 2028038 , 1163598 , 5011144 ,
  3994671 , 8368538 , 7009900 , 3020393 , 3363542 ,  214880 ,  545376 , 7609976 ,
  3105558 , 7277073 ,  508145 , 7826699 ,  860144 , 3430436 ,  140244 , 6866265 ,
  6195333 , 3123762 , 2358373 , 6187330 , 5365997 , 6663603 , 2926054 , 7987710 ,
  8077412 , 3531229 , 4405932 , 4606686 , 1900052 , 7598542 , 1054478 , 7648983 ,

\ ---- Forward and Inverse NTT (FIPS 204 Algorithms 41 & 42)

variable mn-p  variable mn-m  variable mn-len  variable mn-z  variable mn-t

: md-ntt  ( poly -- )
  mn-p !  0 mn-m !  128 mn-len !
  begin mn-len @ 0> while
    0 begin dup 256 < while
      1 mn-m +!
      md-zetas mn-m @ cells + @ mn-z !
      dup mn-len @ + over do
        mn-z @  mn-p @ i mn-len @ + md@  md-mul mn-t !
        mn-p @ i md@  mn-t @ md-sub  mn-p @ i mn-len @ + md!
        mn-p @ i md@  mn-t @ md-add  mn-p @ i md!
      loop
      mn-len @ 2 * +
    repeat drop
    mn-len @ 1 rshift mn-len !
  repeat ;

: md-intt  ( poly -- )
  mn-p !  256 mn-m !  1 mn-len !
  begin mn-len @ 256 < while
    0 begin dup 256 < while
      -1 mn-m +!
      md-q  md-zetas mn-m @ cells + @  - mn-z !
      dup mn-len @ + over do
        mn-p @ i md@ mn-t !
        mn-t @  mn-p @ i mn-len @ + md@  md-add  mn-p @ i md!
        mn-t @  mn-p @ i mn-len @ + md@  md-sub  mn-z @ md-mul  mn-p @ i mn-len @ + md!
      loop
      mn-len @ 2 * +
    repeat drop
    mn-len @ 1 lshift mn-len !
  repeat
  256 0 do  mn-p @ i md@  md-ninv md-mul  mn-p @ i md!  loop ;

\ Pointwise multiply-accumulate: dst += a * b (in NTT domain)
variable mp-a  variable mp-b  variable mp-d
: md-pw-mul  ( a b dst -- )
  mp-d ! mp-b ! mp-a !
  256 0 do  mp-a @ i md@  mp-b @ i md@  md-mul  mp-d @ i md!  loop ;

: md-pw-acc  ( a b dst -- )
  mp-d ! mp-b ! mp-a !
  256 0 do  mp-d @ i md@  mp-a @ i md@  mp-b @ i md@  md-mul  md-add  mp-d @ i md!  loop ;

: md-poly-zero ( p -- )  /md-poly 0 fill ;
: md-poly-copy ( src dst -- )  /md-poly move ;

: md-poly-add  ( a b dst -- )
  mp-d ! mp-b ! mp-a !
  256 0 do  mp-a @ i md@  mp-b @ i md@  md-add  mp-d @ i md!  loop ;

: md-poly-sub  ( a b dst -- )
  mp-d ! mp-b ! mp-a !
  256 0 do  mp-a @ i md@  mp-b @ i md@  md-sub  mp-d @ i md!  loop ;

\ ---- Decompose, HighBits, LowBits, MakeHint (FIPS 204 Algorithms 36-39)

: md-decompose  ( r -- r1 r0 )
  dup md-2g2 mod
  dup md-g2 > if md-2g2 - then                  ( r r0 )
  2dup - dup md-q 1 - = if
    drop  1 -  nip  0 swap
  else
    md-2g2 /  swap  rot drop
  then ;

: md-highbits  ( r -- r1 )  md-decompose drop ;
: md-lowbits   ( r -- r0 )  md-decompose nip ;

: md-makehint  ( z r -- bit )
  dup md-highbits >r
  md-add md-highbits
  r> <> if 1 else 0 then ;

\ ---- Unpacking sk (FIPS 204 Algorithm 25)

\ Unpack 4-bit eta=4 poly (128 bytes -> 256 coeffs in [0, q-1])
variable mu-src  variable mu-dst
: md-unpack-eta4  ( src128 poly -- )
  mu-dst ! mu-src !
  128 0 do
    mu-src @ i + c@
    4 over $0f and -  md-modq  mu-dst @ i 2 * md!
    4 swap 4 rshift - md-modq  mu-dst @ i 2 * 1 + md!
  loop ;

\ Unpack 13-bit t0 poly (416 bytes -> 256 coeffs, each (4096 - u13) mod q)
variable mt-b  variable mt-acc  variable mt-bits  variable mt-idx
: md-unpack-t0  ( src416 poly -- )
  mu-dst ! mu-src !
  0 mt-acc !  0 mt-bits !  0 mt-idx !
  416 0 do
    mu-src @ i + c@  mt-bits @ lshift  mt-acc @ or  mt-acc !
    8 mt-bits +!
    begin mt-bits @ 13 < 0= while
      4096  mt-acc @ $1fff and -  md-modq  mu-dst @ mt-idx @ md!
      1 mt-idx +!
      mt-acc @ 13 rshift mt-acc !
      -13 mt-bits +!
    repeat
  loop ;

\ ---- Sampling: ExpandA, ExpandMask, SampleInBall

create md-sbuf 8 allot
variable ms-cnt

: md-rej-ntt  ( rho32 col row poly -- )
  mu-dst !
  md-sbuf 1 + c!  md-sbuf c!
  shake128-init
  32 keccak-absorb
  md-sbuf 2 keccak-absorb
  shake128-final
  0 ms-cnt !
  begin ms-cnt @ 256 < while
    md-sbuf 3 keccak-squeeze
    md-sbuf c@
    md-sbuf 1 + c@ 8 lshift or
    md-sbuf 2 + c@ $7f and 16 lshift or
    dup md-q < if
      mu-dst @ ms-cnt @ md!  1 ms-cnt +!
    else
      drop
    then
  repeat ;

create md-maskbuf 640 allot

: md-expand-mask-poly  ( rhopp64 kappa_r poly -- )
  mu-dst !
  dup $ff and md-sbuf c!  8 rshift $ff and md-sbuf 1 + c!
  shake256-init
  64 keccak-absorb
  md-sbuf 2 keccak-absorb
  shake256-final
  md-maskbuf 640 keccak-squeeze
  128 0 do
    md-maskbuf i 5 * +  mu-src !
    mu-src @ c@
    mu-src @ 1 + c@ 8 lshift or
    mu-src @ 2 + c@ $0f and 16 lshift or
    md-g1 swap - md-modq  mu-dst @ i 2 * md!
    mu-src @ 2 + c@ 4 rshift
    mu-src @ 3 + c@ 4 lshift or
    mu-src @ 4 + c@ 12 lshift or
    md-g1 swap - md-modq  mu-dst @ i 2 * 1 + md!
  loop ;

variable mb-signs
: md-sample-in-ball  ( ctilde48 poly -- )
  mu-dst !
  mu-dst @ md-poly-zero
  shake256-init
  48 keccak-absorb
  shake256-final
  md-sbuf 8 keccak-squeeze
  md-sbuf le64@ mb-signs !
  256 207 do                                    \ i = 256 - tau (207) .. 255
    begin
      md-sbuf 1 keccak-squeeze
      md-sbuf c@  dup i > while drop
    repeat                                      ( j )
    mu-dst @ over md@  mu-dst @ i md!
    mb-signs @ 1 and if md-q 1 - else 1 then
    mu-dst @ rot md!
    mb-signs @ 1 rshift mb-signs !
  loop ;

\ ---- Packing: w1Encode (768B), z (640B/poly), HintBitPack (61B)

: md-pack-w1-poly  ( wpoly out128 -- )
  mu-dst ! mu-src !
  128 0 do
    mu-src @ i 2 * md@ md-highbits
    mu-src @ i 2 * 1 + md@ md-highbits 4 lshift or
    mu-dst @ i + c!
  loop ;

: md-pack-z-poly  ( zpoly out640 -- )
  mu-dst ! mu-src !
  128 0 do
    mu-src @ i 2 * md@
    dup 4190208 > if md-q - then  md-g1 swap -    ( u0 )
    mu-src @ i 2 * 1 + md@
    dup 4190208 > if md-q - then  md-g1 swap -    ( u0 u1 )
    over $ff and                     mu-dst @ i 5 * +     c!
    over 8 rshift $ff and            mu-dst @ i 5 * + 1 + c!
    over 16 rshift $0f and
    over $0f and 4 lshift or         mu-dst @ i 5 * + 2 + c!
    dup  4 rshift $ff and            mu-dst @ i 5 * + 3 + c!
    12 rshift $ff and                mu-dst @ i 5 * + 4 + c!
    drop
  loop ;

\ ---- Workspace for ML-DSA-65 Signing (k=6, l=5)

create md-amat  30 /md-poly * allot     \ A_hat[6][5]
create md-s1     5 /md-poly * allot     \ s1_hat[5]
create md-s2     6 /md-poly * allot     \ s2_hat[6]
create md-t0     6 /md-poly * allot     \ t0_hat[6]
create md-y      5 /md-poly * allot     \ y[5]
create md-yh     5 /md-poly * allot     \ y_hat[5]
create md-w      6 /md-poly * allot     \ w[6]
create md-z      5 /md-poly * allot     \ z[5]
create md-cs2    6 /md-poly * allot     \ cs2[6]
create md-ct0    6 /md-poly * allot     \ ct0[6]
create md-cp       /md-poly   allot     \ c and c_hat
create md-w1b  768 allot                \ packed w1 (6 * 128B)
create md-mu    64 allot
create md-rhopp 64 allot
create md-rnd   32 allot                \ 32 zero bytes (deterministic signing)
create md-ct    48 allot                \ c_tilde (48B)
create md-ctx    2 allot                \ Pure ML-DSA domain prefix: 0x00 0x00

: md-vec  ( base idx -- poly )  /md-poly * + ;
: md-a@   ( r s -- poly )  swap 5 * + /md-poly * md-amat + ;

variable mds-sk  variable mds-msg  variable mds-len  variable mds-sig
variable mds-kap variable mds-ok   variable mds-hcnt

: mldsa65-sign  ( sk4032 msg len sig3309 -- )
  mds-sig !  mds-len !  mds-msg !  mds-sk !
  \ 1. Unpack s1, s2, t0 and transform to NTT domain
  5 0 do
    mds-sk @ 128 + i 128 * +  md-s1 i md-vec  md-unpack-eta4
    md-s1 i md-vec md-ntt
  loop
  6 0 do
    mds-sk @ 768 + i 128 * +  md-s2 i md-vec  md-unpack-eta4
    md-s2 i md-vec md-ntt
  loop
  6 0 do
    mds-sk @ 1536 + i 416 * +  md-t0 i md-vec  md-unpack-t0
    md-t0 i md-vec md-ntt
  loop
  pause
  \ 2. ExpandA(rho)
  6 0 do
    5 0 do
      mds-sk @  i j  j i md-a@  md-rej-ntt
    loop
    pause
  loop
  \ 3. mu = SHAKE256(tr || 0x00 || 0x00 || msg, 64)
  0 md-ctx c!  0 md-ctx 1 + c!
  shake256-init
  mds-sk @ 64 + 64 keccak-absorb
  md-ctx 2 keccak-absorb
  mds-msg @ mds-len @ keccak-absorb
  shake256-final
  md-mu 64 keccak-squeeze
  \ 4. rho'' = SHAKE256(K || rnd || mu, 64)  (rnd = 0 for deterministic FIPS 204)
  md-rnd 32 0 fill
  shake256-init
  mds-sk @ 32 + 32 keccak-absorb
  md-rnd 32 keccak-absorb
  md-mu 64 keccak-absorb
  shake256-final
  md-rhopp 64 keccak-squeeze
  \ 5. Rejection sampling loop
  0 mds-kap !
  begin
    pause
    \ y = ExpandMask(rho'', kappa)
    5 0 do
      md-rhopp  mds-kap @ i +  md-y i md-vec  md-expand-mask-poly
      md-y i md-vec  md-yh i md-vec  md-poly-copy
      md-yh i md-vec md-ntt
    loop
    5 mds-kap +!
    \ w = InvNTT(A * y_hat)
    6 0 do
      md-w i md-vec md-poly-zero
      5 0 do
        j i md-a@  md-yh i md-vec  md-w j md-vec  md-pw-acc
      loop
      md-w i md-vec md-intt
      md-w i md-vec  md-w1b i 128 * +  md-pack-w1-poly
    loop
    \ c_tilde = SHAKE256(mu || w1Encode, 48)
    shake256-init
    md-mu 64 keccak-absorb
    md-w1b 768 keccak-absorb
    shake256-final
    md-ct 48 keccak-squeeze
    \ c = SampleInBall(c_tilde), c_hat = NTT(c)
    md-ct md-cp md-sample-in-ball
    md-cp md-ntt
    \ Check ||z||_inf < gamma1 - beta
    true mds-ok !
    5 0 do
      md-cp  md-s1 i md-vec  md-z i md-vec  md-pw-mul
      md-z i md-vec md-intt
      md-y i md-vec  md-z i md-vec  md-z i md-vec  md-poly-add
      256 0 do
        md-z j md-vec i md@ md-abs  md-g1 md-beta - < 0= if false mds-ok ! then
      loop
    loop
    \ Check ||LowBits(w - cs2)||_inf < gamma2 - beta
    mds-ok @ if
      6 0 do
        md-cp  md-s2 i md-vec  md-cs2 i md-vec  md-pw-mul
        md-cs2 i md-vec md-intt
        md-w i md-vec  md-cs2 i md-vec  md-cs2 i md-vec  md-poly-sub
        256 0 do
          md-cs2 j md-vec i md@ md-lowbits abs  md-g2 md-beta - < 0= if false mds-ok ! then
        loop
      loop
    then
    \ Check ||ct0||_inf < gamma2 and count hints <= omega
    mds-ok @ if
      mds-sig @ 3248 + 61 0 fill
      0 mds-hcnt !
      6 0 do
        md-cp  md-t0 i md-vec  md-ct0 i md-vec  md-pw-mul
        md-ct0 i md-vec md-intt
        256 0 do
          md-ct0 j md-vec i md@ md-abs  md-g2 < 0= if false mds-ok ! then
          md-q md-ct0 j md-vec i md@ - md-modq
          md-cs2 j md-vec i md@  md-ct0 j md-vec i md@  md-add
          md-makehint if
            mds-hcnt @ md-omega < if
              i  mds-sig @ 3248 + mds-hcnt @ + c!
              1 mds-hcnt +!
            else
              false mds-ok !
            then
          then
        loop
        mds-hcnt @  mds-sig @ 3248 + md-omega + i + c!
      loop
    then
    mds-ok @
  until
  \ 6. Pack c_tilde (48B) + z (3200B); hints (61B) already packed at +3248
  md-ct  mds-sig @  48 move
  5 0 do
    md-z i md-vec  mds-sig @ 48 + i 640 * +  md-pack-z-poly
  loop ;
