\ chacha.fs: ChaCha20, Poly1305, AEAD_CHACHA20_POLY1305 (RFC 8439), and
\ HKDF-SHA-256 / TLS 1.3 HKDF-Expand-Label (RFC 5869, RFC 8446 §7.1).

: le32@  ( addr -- u32 )
  dup c@  over 1 + c@ 8 lshift or
  over 2 + c@ 16 lshift or  swap 3 + c@ 24 lshift or ;

: le32!  ( u32 addr -- )
  4 0 do  over i 8 * rshift $ff and  over i + c!  loop 2drop ;

: rol32  ( x n -- x' )  2dup lshift -rot 32 swap - rshift or m32 ;

\ ---- ChaCha20 (RFC 8439 §2.3–2.4)

create cc-init  16 cells allot
create cc-work  16 cells allot
create cc-blk   64 allot

: cc@  ( i -- x )  cells cc-work + @ ;
: cc!  ( x i -- )  cells cc-work + ! ;

\ Clean explicit quarter round on indices ( a b c d -- )
variable qr-a  variable qr-b  variable qr-c  variable qr-d

: cc-quarter  ( a b c d -- )
  qr-d ! qr-c ! qr-b ! qr-a !
  qr-a @ cc@  qr-b @ cc@ + m32  qr-a @ cc!
  qr-d @ cc@  qr-a @ cc@ xor  16 rol32  qr-d @ cc!
  qr-c @ cc@  qr-d @ cc@ + m32  qr-c @ cc!
  qr-b @ cc@  qr-c @ cc@ xor  12 rol32  qr-b @ cc!
  qr-a @ cc@  qr-b @ cc@ + m32  qr-a @ cc!
  qr-d @ cc@  qr-a @ cc@ xor   8 rol32  qr-d @ cc!
  qr-c @ cc@  qr-d @ cc@ + m32  qr-c @ cc!
  qr-b @ cc@  qr-c @ cc@ xor   7 rol32  qr-b @ cc! ;

: cc-setup  ( key32 nonce12 counter -- )
  $61707865 cc-init 0 cells + !
  $3320646e cc-init 1 cells + !
  $79622d32 cc-init 2 cells + !
  $6b206574 cc-init 3 cells + !
  m32 cc-init 12 cells + !
  3 0 do  dup i 4 * + le32@  cc-init i 13 + cells + !  loop drop
  8 0 do  dup i 4 * + le32@  cc-init i 4 + cells + !   loop drop ;

: cc-block  ( out64 -- )
  cc-init cc-work 16 cells move
  10 0 do
    0  4  8 12 cc-quarter   1  5  9 13 cc-quarter
    2  6 10 14 cc-quarter   3  7 11 15 cc-quarter
    0  5 10 15 cc-quarter   1  6 11 12 cc-quarter
    2  7  8 13 cc-quarter   3  4  9 14 cc-quarter
  loop
  16 0 do
    i cc@  cc-init i cells + @ + m32  over i 4 * + le32!
  loop drop ;

variable cc-ctr  variable cc-in  variable cc-out  variable cc-rem

: chacha20-xor  ( key32 nonce12 counter in out len -- )
  cc-rem !  cc-out !  cc-in !  cc-ctr !
  cc-ctr @ cc-setup
  begin cc-rem @ 0> while
    cc-blk cc-block
    cc-rem @ 64 min
    dup 0 do
      cc-in @ i + c@  cc-blk i + c@ xor  cc-out @ i + c!
    loop
    dup cc-in +!  dup cc-out +!  negate cc-rem +!
    cc-init 12 cells + @ 1 + m32  cc-init 12 cells + !
  repeat ;

\ ---- Poly1305 (RFC 8439 §2.5), 5-limb radix 2^26 (exact in 64-bit cells)

create p-r   5 cells allot
create p-s   5 cells allot    \ s[i] = 5 * r[i] for i = 1..4
create p-h   5 cells allot
create p-pad 4 cells allot
create p-blk 16 allot
variable p-pos

: pr@  ( i -- x )  cells p-r + @ ;
: ps@  ( i -- x )  cells p-s + @ ;
: ph@  ( i -- x )  cells p-h + @ ;
: ph!  ( x i -- )  cells p-h + ! ;

: poly-init  ( key32 -- )
  dup      le32@                 $3ffffff and  p-r 0 cells + !
  dup  3 + le32@  2 rshift       $3ffff03 and  p-r 1 cells + !
  dup  6 + le32@  4 rshift       $3ffc0ff and  p-r 2 cells + !
  dup  9 + le32@  6 rshift       $3f03fff and  p-r 3 cells + !
  dup 12 + le32@  8 rshift       $00fffff and  p-r 4 cells + !
  5 1 do  i pr@ 5 *  i cells p-s + !  loop
  4 0 do  dup 16 + i 4 * + le32@  i cells p-pad + !  loop drop
  p-h 5 cells 0 fill
  0 p-pos ! ;

variable pd0  variable pd1  variable pd2  variable pd3  variable pd4

: poly-mul-reduce  ( -- )
  0 ph@ 0 pr@ *  1 ph@ 4 ps@ * +  2 ph@ 3 ps@ * +  3 ph@ 2 ps@ * +  4 ph@ 1 ps@ * +  pd0 !
  0 ph@ 1 pr@ *  1 ph@ 0 pr@ * +  2 ph@ 4 ps@ * +  3 ph@ 3 ps@ * +  4 ph@ 2 ps@ * +  pd1 !
  0 ph@ 2 pr@ *  1 ph@ 1 pr@ * +  2 ph@ 0 pr@ * +  3 ph@ 4 ps@ * +  4 ph@ 3 ps@ * +  pd2 !
  0 ph@ 3 pr@ *  1 ph@ 2 pr@ * +  2 ph@ 1 pr@ * +  3 ph@ 0 pr@ * +  4 ph@ 4 ps@ * +  pd3 !
  0 ph@ 4 pr@ *  1 ph@ 3 pr@ * +  2 ph@ 2 pr@ * +  3 ph@ 1 pr@ * +  4 ph@ 0 pr@ * +  pd4 !
  pd0 @ 26 rshift pd1 +!   pd0 @ $3ffffff and 0 ph!
  pd1 @ 26 rshift pd2 +!   pd1 @ $3ffffff and 1 ph!
  pd2 @ 26 rshift pd3 +!   pd2 @ $3ffffff and 2 ph!
  pd3 @ 26 rshift pd4 +!   pd3 @ $3ffffff and 3 ph!
  pd4 @ 26 rshift 5 * 0 ph@ +  dup $3ffffff and 0 ph!
  26 rshift 1 ph@ + 1 ph!
  pd4 @ $3ffffff and 4 ph! ;

: poly-block16  ( addr hibit -- )
  >r
  dup      le32@           $3ffffff and  0 ph@ + 0 ph!
  dup  3 + le32@ 2 rshift  $3ffffff and  1 ph@ + 1 ph!
  dup  6 + le32@ 4 rshift  $3ffffff and  2 ph@ + 2 ph!
  dup  9 + le32@ 6 rshift  $3ffffff and  3 ph@ + 3 ph!
      12 + le32@ 8 rshift  r> or         4 ph@ + 4 ph!
  poly-mul-reduce ;

: poly-update  ( addr len -- )
  over + swap ?do
    i c@  p-blk p-pos @ + c!
    1 p-pos +!
    p-pos @ 16 = if  p-blk $1000000 poly-block16  0 p-pos !  then
  loop ;

create p-g 5 cells allot
: pg@  ( i -- x )  cells p-g + @ ;
: pg!  ( x i -- )  cells p-g + ! ;

: poly-final  ( tag16 -- )
  p-pos @ 0> if
    1 p-blk p-pos @ + c!
    p-blk p-pos @ 1 + +  15 p-pos @ -  0 fill
    p-blk 0 poly-block16
    0 p-pos !
  then
  \ Full carry propagation
  1 ph@ 26 rshift  2 ph@ + 2 ph!   1 ph@ $3ffffff and 1 ph!
  2 ph@ 26 rshift  3 ph@ + 3 ph!   2 ph@ $3ffffff and 2 ph!
  3 ph@ 26 rshift  4 ph@ + 4 ph!   3 ph@ $3ffffff and 3 ph!
  4 ph@ 26 rshift 5 * 0 ph@ + 0 ph!  4 ph@ $3ffffff and 4 ph!
  0 ph@ 26 rshift  1 ph@ + 1 ph!   0 ph@ $3ffffff and 0 ph!
  \ Compute g = h + 5 - 2^130
  0 ph@ 5 +           dup $3ffffff and 0 pg!  26 rshift
  1 ph@ +             dup $3ffffff and 1 pg!  26 rshift
  2 ph@ +             dup $3ffffff and 2 pg!  26 rshift
  3 ph@ +             dup $3ffffff and 3 pg!  26 rshift
  4 ph@ +  $4000000 - dup 4 pg!
  \ Select h if g < 0 (bit 63 set), else g (constant-time mask)
  63 rshift 1 -                                 ( mask: -1 if g>=0 else 0 )
  5 0 do
    i ph@ over invert and  i pg@ 2 pick and  or  i ph!
  loop drop
  \ Pack 5x26-bit limbs into 4x32-bit words and add pad mod 2^128
  0 ph@  1 ph@ 26 lshift or  m32               p-pad 0 cells + @ +
    dup m32 2 pick 0 + le32!  32 rshift
  1 ph@  6 rshift  2 ph@ 20 lshift or  m32  +  p-pad 1 cells + @ +
    dup m32 2 pick 4 + le32!  32 rshift
  2 ph@ 12 rshift  3 ph@ 14 lshift or  m32  +  p-pad 2 cells + @ +
    dup m32 2 pick 8 + le32!  32 rshift
  3 ph@ 18 rshift  4 ph@  8 lshift or  m32  +  p-pad 3 cells + @ +
    m32 swap 12 + le32! ;

: poly1305  ( key32 msg len tag16 -- )
  >r >r >r poly-init r> r> poly-update r> poly-final ;

\ ---- AEAD_CHACHA20_POLY1305 (RFC 8439 §2.8)

create aead-otk  64 allot
create aead-zero 16 allot
create aead-lens 16 allot
create aead-tag  16 allot

: aead-pad16  ( len -- )
  15 and ?dup if  16 swap -  aead-zero swap poly-update  then ;

: le64!  ( u64 addr -- )
  8 0 do  over i 8 * rshift $ff and  over i + c!  loop 2drop ;

\ Clean variable-backed AEAD (avoids stack juggling)
variable ae-key  variable ae-nonce
variable ae-aad  variable ae-aadlen
variable ae-in   variable ae-out  variable ae-len

: aead-compute-tag  ( ct len tag16 -- )
  >r
  ae-key @ ae-nonce @ 0 cc-setup  aead-otk cc-block
  aead-otk poly-init
  aead-zero 16 0 fill
  ae-aad @ ae-aadlen @ poly-update  ae-aadlen @ aead-pad16
  2dup poly-update  dup aead-pad16
  ae-aadlen @ aead-lens le64!
  dup aead-lens 8 + le64!
  2drop
  aead-lens 16 poly-update
  r> poly-final ;

: aead-encrypt  ( key nonce aad aadlen pt ct len tag16 -- )
  >r  ae-len !  ae-out !  ae-in !  ae-aadlen !  ae-aad !  ae-nonce !  ae-key !
  ae-key @ ae-nonce @ 1 ae-in @ ae-out @ ae-len @ chacha20-xor
  ae-out @ ae-len @ r> aead-compute-tag ;

: aead-decrypt  ( key nonce aad aadlen ct pt len tag16 -- ok? )
  >r  ae-len !  ae-out !  ae-in !  ae-aadlen !  ae-aad !  ae-nonce !  ae-key !
  ae-in @ ae-len @ aead-tag aead-compute-tag
  aead-tag r> 16 bytes-differ 0= if
    ae-key @ ae-nonce @ 1 ae-in @ ae-out @ ae-len @ chacha20-xor
    true
  else
    ae-out @ ae-len @ 0 fill
    false
  then ;

\ ---- HKDF-SHA-256 (RFC 5869) & TLS 1.3 HKDF-Expand-Label (RFC 8446 §7.1)

create hk-t    32 allot
create hk-buf  160 allot
create hk-zero 32 allot
variable hk-out  variable hk-rem  variable hk-ctr
variable hk-info variable hk-ilen

: hkdf-extract  ( salt slen ikm ilen prk32 -- )
  >r >r >r
  dup 0= if 2drop hk-zero 32 0 fill hk-zero 32 then
  hmac-key!
  r> r> r> hmac ;

: hkdf-expand  ( prk32 info ilen out outlen -- )
  hk-rem !  hk-out !  hk-ilen !  hk-info !
  32 hmac-key!
  1 hk-ctr !
  begin hk-rem @ 0> while
    inner-h resume
    hk-ctr @ 1 > if  hk-t 32 sha-update  then
    hk-info @ hk-ilen @ sha-update
    hk-ctr @ sha-byte
    hmac-mid sha-final
    outer-h resume  hmac-mid 32 sha-update  hk-t sha-final
    hk-rem @ 32 min
    hk-t hk-out @ 2 pick move
    dup hk-out +!  negate hk-rem +!
    1 hk-ctr +!
  repeat ;

\ TLS 1.3 HkdfLabel: uint16(outlen) || uint8(6+llen) || "tls13 " || label || uint8(clen) || ctx
create tls13-pfx  char t c, char l c, char s c, char 1 c, char 3 c, bl c,

variable hl-sec  variable hl-lbl  variable hl-llen
variable hl-ctx  variable hl-clen variable hl-out  variable hl-olen

: hkdf-expand-label  ( secret32 label llen ctx clen out outlen -- )
  hl-olen !  hl-out !  hl-clen !  hl-ctx !  hl-llen !  hl-lbl !  hl-sec !
  hl-olen @ 8 rshift $ff and  hk-buf 0 + c!
  hl-olen @          $ff and  hk-buf 1 + c!
  hl-llen @ 6 +               hk-buf 2 + c!
  tls13-pfx  hk-buf 3 +  6 move
  hl-lbl @   hk-buf 9 +  hl-llen @ move
  hl-clen @  hk-buf 9 + hl-llen @ + c!
  hl-ctx @   hk-buf 10 + hl-llen @ +  hl-clen @ move
  hl-sec @  hk-buf  10 hl-llen @ + hl-clen @ +  hl-out @  hl-olen @  hkdf-expand ;

: derive-secret  ( secret32 label llen hash32 out32 -- )
  >r >r  r> 32  r> 32  hkdf-expand-label ;
