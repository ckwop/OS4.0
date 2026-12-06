\ ec2-rng.fs: entropy HAL for EC2 / Graviton (TD-24).
\   entropy  ( addr u -- )  fill addr with u bytes of conditioned randomness
\   .rng     ( -- )         show active entropy source (rndr or jitter)
\
\ Uses ARMv8.5 FEAT_RNG (RNDR) when ID_AA64ISAR0_EL1.RNDR is present (Graviton3+),
\ and falls back to a counter-jitter loop on Graviton2 (Neoverse-N1) or if RNDR
\ temporarily reports Z=1 (DRBG reseeding). Every 32-byte output block is
\ conditioned through a private SHA-256 compression of
\   state (32 B) || monotonic counter (8 B) || 64-bit sample (8 B)
\ using the kernel's sha256-block and sha256-out primitives so it works at boot
\ before crypto.fs loads and never shares state with crypto.fs.

-272 message: no entropy source

create rng-k
  $428a2f98 , $71374491 , $b5c0fbcf , $e9b5dba5 , $3956c25b , $59f111f1 , $923f82a4 , $ab1c5ed5 ,
  $d807aa98 , $12835b01 , $243185be , $550c7dc3 , $72be5d74 , $80deb1fe , $9bdc06a7 , $c19bf174 ,
  $e49b69c1 , $efbe4786 , $0fc19dc6 , $240ca1cc , $2de92c6f , $4a7484aa , $5cb0a9dc , $76f988da ,
  $983e5152 , $a831c66d , $b00327c8 , $bf597fc7 , $c6e00bf3 , $d5a79147 , $06ca6351 , $14292967 ,
  $27b70a85 , $2e1b2138 , $4d2c6dfc , $53380d13 , $650a7354 , $766a0abb , $81c2c92e , $92722c85 ,
  $a2bfe8a1 , $a81a664b , $c24b8b70 , $c76c51a3 , $d192e819 , $d6990624 , $f40e3585 , $106aa070 ,
  $19a4c116 , $1e376c08 , $2748774c , $34b0bcb5 , $391c0cb3 , $4ed8aa4a , $5b9cca4f , $682e6ff3 ,
  $748f82ee , $78a5636f , $84c87814 , $8cc70208 , $90befffa , $a4506ceb , $bef9a3f7 , $c67178f2 ,

create rng-iv
  $6a09e667 , $bb67ae85 , $3c6ef372 , $a54ff53a , $510e527f , $9b05688c , $1f83d9ab , $5be0cd19 ,

create rng-h      8 cells allot
create rng-w      64 cells allot
create rng-blk    64 allot
create rng-state  32 allot
create rng-out    32 allot
variable rng-ctr

: rng-rotl  ( x n -- x' )  \ rotate 64-bit cell left by n (0 < n < 64)
  2dup lshift -rot 64 swap - rshift or ;

: rng-jitter  ( -- x )  \ collect 64 counter samples with brief spin between reads
  0  64 0 do
    16 0 do loop
    5 rng-rotl  counter xor
  loop ;

: rng-try-rndr  ( -- x flag )  \ up to 8 attempts at hardware RNDR
  rndr? 0= if  0 false exit  then
  8 0 do
    rndr@  rndr-ok? if  true unloop exit  then
    drop
  loop
  0 false ;

: rng-sample  ( -- x )  \ hardware RNDR when available and ready, else timer jitter
  rng-try-rndr if exit then
  drop rng-jitter ;

: rng-step  ( -- )  \ produce 32 conditioned bytes in rng-out and advance state
  1 rng-ctr +!
  rng-blk 64 0 fill
  rng-state rng-blk 32 cmove
  rng-ctr @ rng-blk 32 + !
  rng-sample rng-blk 40 + !
  $80 rng-blk 48 + c!
  $01 rng-blk 62 + c!                       \ 48 bytes = 384 bits = 0x0180
  $80 rng-blk 63 + c!
  rng-iv rng-h 8 cells cmove
  rng-blk rng-h rng-w rng-k sha256-block
  rng-h rng-out sha256-out
  rng-out rng-state 32 cmove ;

: entropy  ( addr u -- )  \ fill addr with u bytes of conditioned randomness
  begin dup 0> while
    rng-step
    dup 32 min >r
    rng-out 2 pick r@ cmove
    r> /string
  repeat 2drop ;

: .rng  ( -- )
  ." rng: " rndr? if ." rndr" else ." jitter" then cr ;
