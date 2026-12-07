\ x25519.fs: GF(2^255 - 19) field arithmetic (5-limb radix 2^51) and
\ X25519 Diffie-Hellman (RFC 7748). Reused by ed25519.fs.

$7ffffffffffff constant fe-mask51     \ 2^51 - 1

\ 128-bit unsigned addition: ( lo1 hi1 lo2 hi2 -- lo hi )
: u128+  ( lo1 hi1 lo2 hi2 -- lo hi )
  rot + >r                            ( lo1 lo2 | R: hi1+hi2 )
  over +                              ( lo1 lo )
  dup rot u< if 1 else 0 then         ( lo carry )
  r> + ;

\ ---- Field element operations (each fe is 5 cells = 40 bytes)

: fe@  ( fe i -- x )  cells + @ ;
: fe!  ( x fe i -- )  cells + ! ;
: fe-zero  ( fe -- )  40 0 fill ;
: fe-one   ( fe -- )  dup fe-zero  1 swap ! ;
: fe-copy  ( src dst -- )  40 move ;

: fe-add  ( a b out -- )
  5 0 do
    2 pick i fe@  2 pick i fe@ +  over i fe!
  loop drop 2drop ;

\ Add 2*p = (2*(2^51-19), 2*(2^51-1), ...) so subtraction never underflows
$fffffffffffda constant fe-2p0
$ffffffffffffe constant fe-2pi

: fe-sub  ( a b out -- )
  2 pick 0 fe@ fe-2p0 +  2 pick 0 fe@ -  over 0 fe!
  5 1 do
    2 pick i fe@ fe-2pi +  2 pick i fe@ -  over i fe!
  loop drop 2drop ;

: fe-carry  ( a -- )
  2 0 do
    dup 0 fe@  dup fe-mask51 and 2 pick 0 fe!  51 rshift
    over 1 fe@ +  dup fe-mask51 and 2 pick 1 fe!  51 rshift
    over 2 fe@ +  dup fe-mask51 and 2 pick 2 fe!  51 rshift
    over 3 fe@ +  dup fe-mask51 and 2 pick 3 fe!  51 rshift
    over 4 fe@ +  dup fe-mask51 and 2 pick 4 fe!  51 rshift
    19 *  over 0 fe@ +  over 0 fe!
  loop drop ;

\ Constant-time conditional swap (bit is 0 or 1)
: fe-cswap  ( a b bit -- )
  negate                              ( a b mask: 0 or -1 )
  5 0 do
    2 pick i fe@  2 pick i fe@ xor  over and   ( a b mask d )
    3 pick i fe@ over xor  4 pick i fe!
    2 pick i fe@ xor       2 pick i fe!
  loop drop 2drop ;

\ Field multiplication ( a b out -- ) using 128-bit um* accumulation
variable fm-a  variable fm-b  variable fm-o
variable fa0  variable fa1  variable fa2  variable fa3  variable fa4
variable fb0  variable fb1  variable fb2  variable fb3  variable fb4
variable fb19_1  variable fb19_2  variable fb19_3  variable fb19_4
variable ft0l variable ft0h  variable ft1l variable ft1h
variable ft2l variable ft2h  variable ft3l variable ft3h
variable ft4l variable ft4h

: u128-sr51  ( lo hi -- q )  13 lshift swap 51 rshift or ;

: fe-mul  ( a b out -- )
  fm-o !  fm-b !  fm-a !
  fm-a @ 0 fe@ fa0 !  fm-a @ 1 fe@ fa1 !  fm-a @ 2 fe@ fa2 !  fm-a @ 3 fe@ fa3 !  fm-a @ 4 fe@ fa4 !
  fm-b @ 0 fe@ fb0 !  fm-b @ 1 fe@ fb1 !  fm-b @ 2 fe@ fb2 !  fm-b @ 3 fe@ fb3 !  fm-b @ 4 fe@ fb4 !
  fb1 @ 19 * fb19_1 !  fb2 @ 19 * fb19_2 !  fb3 @ 19 * fb19_3 !  fb4 @ 19 * fb19_4 !

  fa0 @ fb0 @ um*
  fa1 @ fb19_4 @ um* u128+
  fa2 @ fb19_3 @ um* u128+
  fa3 @ fb19_2 @ um* u128+
  fa4 @ fb19_1 @ um* u128+  ft0h ! ft0l !

  fa0 @ fb1 @ um*
  fa1 @ fb0 @ um* u128+
  fa2 @ fb19_4 @ um* u128+
  fa3 @ fb19_3 @ um* u128+
  fa4 @ fb19_2 @ um* u128+  ft1h ! ft1l !

  fa0 @ fb2 @ um*
  fa1 @ fb1 @ um* u128+
  fa2 @ fb0 @ um* u128+
  fa3 @ fb19_4 @ um* u128+
  fa4 @ fb19_3 @ um* u128+  ft2h ! ft2l !

  fa0 @ fb3 @ um*
  fa1 @ fb2 @ um* u128+
  fa2 @ fb1 @ um* u128+
  fa3 @ fb0 @ um* u128+
  fa4 @ fb19_4 @ um* u128+  ft3h ! ft3l !

  fa0 @ fb4 @ um*
  fa1 @ fb3 @ um* u128+
  fa2 @ fb2 @ um* u128+
  fa3 @ fb1 @ um* u128+
  fa4 @ fb0 @ um* u128+  ft4h ! ft4l !

  \ Carry propagation across 128-bit accumulators
  ft0l @ ft0h @ u128-sr51  0  ft1l @ ft1h @ u128+  ft1h ! ft1l !
  ft0l @ fe-mask51 and  fm-o @ 0 fe!

  ft1l @ ft1h @ u128-sr51  0  ft2l @ ft2h @ u128+  ft2h ! ft2l !
  ft1l @ fe-mask51 and  fm-o @ 1 fe!

  ft2l @ ft2h @ u128-sr51  0  ft3l @ ft3h @ u128+  ft3h ! ft3l !
  ft2l @ fe-mask51 and  fm-o @ 2 fe!

  ft3l @ ft3h @ u128-sr51  0  ft4l @ ft4h @ u128+  ft4h ! ft4l !
  ft3l @ fe-mask51 and  fm-o @ 3 fe!

  ft4l @ ft4h @ u128-sr51 19 *  fm-o @ 0 fe@ +
  dup fe-mask51 and fm-o @ 0 fe!
  51 rshift  fm-o @ 1 fe@ +  fm-o @ 1 fe!
  ft4l @ fe-mask51 and  fm-o @ 4 fe! ;

: fe-sq  ( a out -- )  over swap fe-mul ;

create fe-a24-val  121665 , 0 , 0 , 0 , 0 ,
: fe-mul-a24  ( a out -- )  fe-a24-val swap fe-mul ;

\ Field inversion: z^(2^255 - 21) via standard addition chain
create fi-t0 40 allot  create fi-t1 40 allot  create fi-t2 40 allot  create fi-t3 40 allot

: fe-sqn  ( a n -- )  0 do dup dup fe-sq loop drop ;

: fe-inv  ( z out -- )
  >r
  dup fi-t0 fe-sq                     \ t0 = z^2
  fi-t0 fi-t1 fe-sq  fi-t1 fi-t1 fe-sq \ t1 = z^8
  dup fi-t1 fi-t1 fe-mul              \ t1 = z^9
  fi-t0 fi-t1 fi-t0 fe-mul            \ t0 = z^11
  fi-t0 fi-t2 fe-sq                   \ t2 = z^22
  fi-t1 fi-t2 fi-t1 fe-mul            \ t1 = z^(2^5 - 1)
  fi-t1 fi-t2 fe-copy  fi-t2 5 fe-sqn  fi-t2 fi-t1 fi-t1 fe-mul   \ 2^10 - 1
  fi-t1 fi-t2 fe-copy  fi-t2 10 fe-sqn fi-t2 fi-t1 fi-t2 fe-mul   \ 2^20 - 1
  fi-t2 fi-t3 fe-copy  fi-t3 20 fe-sqn fi-t3 fi-t2 fi-t3 fe-mul   \ 2^40 - 1
  fi-t3 10 fe-sqn      fi-t3 fi-t1 fi-t1 fe-mul                   \ 2^50 - 1
  fi-t1 fi-t2 fe-copy  fi-t2 50 fe-sqn fi-t2 fi-t1 fi-t2 fe-mul   \ 2^100 - 1
  fi-t2 fi-t3 fe-copy  fi-t3 100 fe-sqn fi-t3 fi-t2 fi-t3 fe-mul  \ 2^200 - 1
  fi-t3 50 fe-sqn      fi-t3 fi-t1 fi-t1 fe-mul                   \ 2^250 - 1
  fi-t1 5 fe-sqn       fi-t1 fi-t0 r> fe-mul                      \ 2^255 - 21
  drop ;

\ Unpack 32 LE bytes into 5x51-bit limbs (masks bit 255)
: le64@  ( addr -- u64 )
  0  8 0 do  over i + c@  i 8 * lshift or  loop nip ;

: fe-frombytes  ( in32 fe -- )
  over 0 + le64@                fe-mask51 and  over 0 fe!
  over 6 + le64@   3 rshift     fe-mask51 and  over 1 fe!
  over 12 + le64@  6 rshift     fe-mask51 and  over 2 fe!
  over 19 + le64@  1 rshift     fe-mask51 and  over 3 fe!
  swap 24 + le64@ 12 rshift     fe-mask51 and  swap 4 fe! ;

\ Pack fe into 32 canonical LE bytes (reduced mod 2^255 - 19)
create fb-t 40 allot

: fe-tobytes  ( fe out32 -- )
  swap fb-t fe-copy
  fb-t fe-carry  fb-t fe-carry
  \ Test if fb-t >= p = 2^255 - 19 by adding 19 and checking carry out of limb 4
  fb-t 0 fe@ 19 +
  dup 51 rshift fb-t 1 fe@ +
  dup 51 rshift fb-t 2 fe@ +
  dup 51 rshift fb-t 3 fe@ +
  dup 51 rshift fb-t 4 fe@ +
  51 rshift                           ( h0' h1' h2' h3' q )
  dup 19 * fb-t 0 fe@ +  dup fe-mask51 and fb-t 0 fe!  51 rshift
  fb-t 1 fe@ +           dup fe-mask51 and fb-t 1 fe!  51 rshift
  fb-t 2 fe@ +           dup fe-mask51 and fb-t 2 fe!  51 rshift
  fb-t 3 fe@ +           dup fe-mask51 and fb-t 3 fe!  51 rshift
  fb-t 4 fe@ +           fe-mask51 and fb-t 4 fe!
  drop drop drop drop drop
  \ Pack 5x51 bits into 4x64-bit LE words
  fb-t 0 fe@  fb-t 1 fe@ 51 lshift or                 over 0 + le64!
  fb-t 1 fe@ 13 rshift  fb-t 2 fe@ 38 lshift or       over 8 + le64!
  fb-t 2 fe@ 26 rshift  fb-t 3 fe@ 25 lshift or       over 16 + le64!
  fb-t 3 fe@ 39 rshift  fb-t 4 fe@ 12 lshift or       swap 24 + le64! ;

\ ---- X25519 Montgomery Ladder (RFC 7748 §5)

create x-e  32 allot
create x-u  40 allot
create x-x2 40 allot  create x-z2 40 allot
create x-x3 40 allot  create x-z3 40 allot
create x-a  40 allot  create x-aa 40 allot
create x-b  40 allot  create x-bb 40 allot
create x-e2 40 allot  create x-c  40 allot
create x-d  40 allot  create x-da 40 allot
create x-cb 40 allot  create x-tmp 40 allot
variable x-swap

: x25519  ( k32 u32 out32 -- )
  >r
  x-u fe-frombytes
  x-e 32 move
  x-e c@ $f8 and x-e c!
  x-e 31 + c@ $7f and $40 or x-e 31 + c!
  x-x2 fe-one  x-z2 fe-zero
  x-u x-x3 fe-copy  x-z3 fe-one
  0 x-swap !
  255 0 do
    254 i -
    dup 3 rshift x-e + c@  swap 7 and rshift  1 and   ( kt )
    dup x-swap @ xor                                  ( kt sw )
    dup x-x2 x-x3 rot fe-cswap
        x-z2 x-z3 rot fe-cswap
    x-swap !
    x-x2 x-z2 x-a fe-add
    x-a  x-aa fe-sq
    x-x2 x-z2 x-b fe-sub
    x-b  x-bb fe-sq
    x-aa x-bb x-e2 fe-sub
    x-x3 x-z3 x-c fe-add
    x-x3 x-z3 x-d fe-sub
    x-d  x-a  x-da fe-mul
    x-c  x-b  x-cb fe-mul
    x-da x-cb x-tmp fe-add   x-tmp x-x3 fe-sq
    x-da x-cb x-tmp fe-sub   x-tmp x-tmp fe-sq  x-u x-tmp x-z3 fe-mul
    x-aa x-bb x-x2 fe-mul
    x-e2 x-tmp fe-mul-a24    x-aa x-tmp x-tmp fe-add  x-e2 x-tmp x-z2 fe-mul
    i 31 and 31 = if pause then
  loop
  x-x2 x-x3 x-swap @ fe-cswap
  x-z2 x-z3 x-swap @ fe-cswap
  x-z2 x-tmp fe-inv
  x-x2 x-tmp x-x2 fe-mul
  x-x2 r> fe-tobytes ;

create x25519-bp  9 c, 0 c, 0 c, 0 c, 0 c, 0 c, 0 c, 0 c,
                  0 c, 0 c, 0 c, 0 c, 0 c, 0 c, 0 c, 0 c,
                  0 c, 0 c, 0 c, 0 c, 0 c, 0 c, 0 c, 0 c,
                  0 c, 0 c, 0 c, 0 c, 0 c, 0 c, 0 c, 0 c,

: x25519-base  ( k32 pub32 -- )  >r x25519-bp r> x25519 ;
