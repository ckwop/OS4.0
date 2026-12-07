\ tls13.fs: RFC 8446 TLS 1.3 server record layer and handshake.
\ Multi-task safe: 8 pooled per-connection TLS session records (`user tls-ctx`)
\ with per-session keys, IVs, sequence numbers, and record buffers, plus
\ `tls-pool-lock`, `tls-hs-lock`, and `tls-aead-lock` semaphores.
\ Supports:
\   Key exchange: X25519MLKEM768 (0x11EC, post-quantum hybrid, preferred)
\                 X25519         (0x001D, classical fallback)
\   Cipher suite: TLS_CHACHA20_POLY1305_SHA256 (0x1303)
\   Server auth:  Ed25519        (0x0807) or ML-DSA-65 (0x0905)

\ ---- Server identity (certificate DER + signing key)

variable tls-sigalg             \ $0807 = Ed25519, $0905 = ML-DSA-65
variable tls-key-ptr            \ 32B seed (Ed25519) or 4032B sk (ML-DSA-65)
variable tls-cert-ptr           \ DER-encoded X.509 certificate
variable tls-cert-len

: tls-set-ed25519  ( seed32 cert-addr cert-len -- )
  tls-cert-len !  tls-cert-ptr !  tls-key-ptr !  $0807 tls-sigalg ! ;

: tls-set-mldsa65  ( sk4032 cert-addr cert-len -- )
  tls-cert-len !  tls-cert-ptr !  tls-key-ptr !  $0905 tls-sigalg ! ;

\ ---- Pooled Per-Connection TLS Session State (8 concurrent sessions)

16640 constant /tls-rec         \ max RFC 8446 ciphertext record payload
    8 constant #tls-sessions
33536 constant /tls-sess        \ 256B header + 16640B rxbuf + 16640B txbuf

\ Offsets within a session record
: t.used    ( s -- a )  ;
: t.conn    ( s -- a )    8 + ;
: t.r-enc   ( s -- a )   16 + ;
: t.w-enc   ( s -- a )   24 + ;
: t.rseq    ( s -- a )   32 + ;
: t.wseq    ( s -- a )   40 + ;
: t.rkey    ( s -- a )   48 + ; \ 32 bytes
: t.riv     ( s -- a )   80 + ; \ 12 bytes
: t.wkey    ( s -- a )   96 + ; \ 32 bytes
: t.wiv     ( s -- a )  128 + ; \ 12 bytes
: t.group   ( s -- a )  144 + ;
: t.app-off ( s -- a )  152 + ;
: t.app-len ( s -- a )  160 + ;
: t.hdr     ( s -- a )  168 + ; \ 5-byte record header
: t.tr-dst  ( s -- a )  176 + ;
: t.tr-rem  ( s -- a )  184 + ;
: t.tw-len  ( s -- a )  192 + ;
: t.tw-type ( s -- a )  200 + ;
: t.tr-type ( s -- a )  208 + ;
: t.tr-len  ( s -- a )  216 + ;
: t.ts-p    ( s -- a )  224 + ;
: t.ts-rem  ( s -- a )  232 + ;
: t.owner   ( s -- a )  240 + ; \ owning task (`up@`), 0 when free
: t.rxbuf   ( s -- a )  256 + ; \ 16640 bytes
: t.txbuf   ( s -- a )  16896 + ; \ 16640 bytes (5B header + up to 16635B)

create tls-pool  #tls-sessions /tls-sess * allot
tls-pool  #tls-sessions /tls-sess *  0 fill

semaphore tls-pool-lock
semaphore tls-hs-lock
semaphore tls-aead-lock

: tls-slot  ( i -- sess )  /tls-sess * tls-pool + ;

\ Find the current task's active TLS session (0 if none; uses zero user-area cells)
: tls-ctx  ( -- sess | 0 )
  #tls-sessions 0 do
    i tls-slot dup t.used @ if
      dup t.owner @ up@ = if  unloop exit  then
    then drop
  loop 0 ;

: tls-wipe  ( sess -- )
  dup t.rkey 32 0 fill
  dup t.riv  12 0 fill
  dup t.wkey 32 0 fill
  dup t.wiv  12 0 fill
  0 over t.rseq !   0 over t.wseq !
  0 over t.r-enc !  0 over t.w-enc !
  0 over t.app-off ! 0 over t.app-len !
  0 swap t.group ! ;

: (tls-alloc)  ( -- sess | 0 )
  #tls-sessions 0 do
    i tls-slot  dup t.used @ 0= if
      true over t.used !
      dup tls-wipe
      up@ over t.owner !
      unloop exit
    then drop
  loop 0 ;

: tls-alloc  ( -- sess | 0 )  ['] (tls-alloc) tls-pool-lock locked ;

: (tls-free)  ( sess -- )
  dup tls-wipe
  0 over t.conn !
  0 over t.owner !
  false swap t.used ! ;

: tls-free  ( sess -- )  ?dup if ['] (tls-free) tls-pool-lock locked then ;

\ Convenience accessors on current task's tls-ctx
: tls-conn    ( -- a )  tls-ctx t.conn ;
: tls-r-enc   ( -- a )  tls-ctx t.r-enc ;
: tls-w-enc   ( -- a )  tls-ctx t.w-enc ;
: tls-rseq    ( -- a )  tls-ctx t.rseq ;
: tls-wseq    ( -- a )  tls-ctx t.wseq ;
: tls-rkey    ( -- a )  tls-ctx t.rkey ;
: tls-riv     ( -- a )  tls-ctx t.riv ;
: tls-wkey    ( -- a )  tls-ctx t.wkey ;
: tls-wiv     ( -- a )  tls-ctx t.wiv ;
: tls-group   ( -- a )  tls-ctx t.group ;
: tls-app-off ( -- a )  tls-ctx t.app-off ;
: tls-app-len ( -- a )  tls-ctx t.app-len ;
: tls-hdr     ( -- a )  tls-ctx t.hdr ;
: tr-dst      ( -- a )  tls-ctx t.tr-dst ;
: tr-rem      ( -- a )  tls-ctx t.tr-rem ;
: tw-len      ( -- a )  tls-ctx t.tw-len ;
: tw-type     ( -- a )  tls-ctx t.tw-type ;
: tr-type     ( -- a )  tls-ctx t.tr-type ;
: tr-len      ( -- a )  tls-ctx t.tr-len ;
: ts-p        ( -- a )  tls-ctx t.ts-p ;
: ts-rem      ( -- a )  tls-ctx t.ts-rem ;
: tls-rxbuf   ( -- a )  tls-ctx t.rxbuf ;
: tls-txbuf   ( -- a )  tls-ctx t.txbuf ;

\ ---- Running SHA-256 transcript (isolated from HKDF/HMAC sha-* state)

create tls-tr-h    8 cells allot
create tls-tr-buf 64 allot
variable tls-tr-cnt

: tls-tr-save  ( -- )
  sha-h tls-tr-h 8 cells move
  sha-buf tls-tr-buf 64 move
  sha-count @ tls-tr-cnt ! ;

: tls-tr-load  ( -- )
  tls-tr-h sha-h 8 cells move
  tls-tr-buf sha-buf 64 move
  tls-tr-cnt @ sha-count ! ;

: tls-tr-init  ( -- )  sha-init  tls-tr-save ;

: tls-tr-update  ( addr len -- )
  tls-tr-load  sha-update  tls-tr-save ;

: tls-tr-hash  ( out32 -- )
  tls-tr-load  sha-final ;

\ ---- Helpers: big-endian 16/24-bit read/write

: be16@  ( addr -- u16 )  dup c@ 8 lshift  swap 1 + c@ or ;
: be16!  ( u16 addr -- )  over 8 rshift $ff and over c!  swap $ff and swap 1 + c! ;
: be24@  ( addr -- u24 )
  dup c@ 16 lshift  over 1 + c@ 8 lshift or  swap 2 + c@ or ;
: be24!  ( u24 addr -- )
  over 16 rshift $ff and over c!
  over  8 rshift $ff and over 1 + c!
  swap           $ff and swap 2 + c! ;

\ ---- TCP exact-byte reader (per-session fields in tls-ctx)

: tcp-read-exact  ( addr len conn -- ok? )
  cur-conn !  tr-rem !  tr-dst !
  io-start
  begin tr-rem @ 0> while
    cur-conn @ rx-unread ?dup if
      tr-rem @ min
      tr-dst @ over take
      dup consumed
      dup tr-dst +!  negate tr-rem +!
      io-start
    else
      cur-conn @ fin-received flag?  cur-conn @ c.state @ closed = or if
        false exit
      then
      ['] io-wait catch if  drop false exit  then
    then
  repeat
  true ;

\ ---- Shared non-pausing AEAD & handshake scratch buffers (protected by locks)

create tls-nonce 12 allot
create tls-ptbuf /tls-rec allot \ plaintext staging buffer (under tls-aead-lock)

\ Handshake secrets & buffers (protected by tls-hs-lock)
create tls-zeros   32 allot
create tls-ehash   32 allot     \ SHA-256("")
create tls-early   32 allot
create tls-deriv   32 allot
create tls-hs-sec  32 allot
create tls-m-sec   32 allot
create tls-chs-ts  32 allot
create tls-shs-ts  32 allot
create tls-cap-ts  32 allot
create tls-sap-ts  32 allot
create tls-chs-key 32 allot  create tls-chs-iv 12 allot
create tls-shs-key 32 allot  create tls-shs-iv 12 allot
create tls-cap-key 32 allot  create tls-cap-iv 12 allot
create tls-sap-key 32 allot  create tls-sap-iv 12 allot
create tls-sfin-k  32 allot
create tls-cfin-k  32 allot
create tls-cfin-ex 32 allot
create tls-th      32 allot

create tls-sid     32 allot
variable tls-sid-len
create tls-cshare 1216 allot    \ client key_share (1216B X25519MLKEM768 or 32B X25519)
create tls-sshare 1120 allot    \ server key_share (1120B X25519MLKEM768 or 32B X25519)
variable tls-sshare-len
create tls-ss       64 allot    \ shared secret (64B or 32B)
variable tls-ss-len
create tls-xsk      32 allot    \ ephemeral X25519 secret key (classical mode)

\ Construct AEAD nonce: iv[0..11] XOR (00000000 || be64(seq))
: tls-make-nonce  ( iv12 seq -- )
  over tls-nonce 12 move
  nip
  8 0 do
    dup 56 i 8 * - rshift $ff and
    tls-nonce 4 + i +  dup c@ rot xor swap c!
  loop drop ;

\ ---- Record Layer: Read & Write (per-session fields, lock only around AEAD)

: tls-write-plain  ( type addr len -- )
  tw-len !  swap tw-type !
  tw-type @ tls-txbuf c!
  $03 tls-txbuf 1 + c!  $03 tls-txbuf 2 + c!
  tw-len @ tls-txbuf 3 + be16!
  tls-txbuf 5 +  tw-len @ move
  tls-txbuf  tw-len @ 5 +  tls-conn @ send ;

: (tls-encrypt-rec)  ( addr -- )
  tls-ptbuf tw-len @ move
  tw-type @ tls-ptbuf tw-len @ + c!
  23 tls-txbuf c!
  $03 tls-txbuf 1 + c!  $03 tls-txbuf 2 + c!
  tw-len @ 17 +  tls-txbuf 3 + be16!
  tls-wiv tls-wseq @ tls-make-nonce
  1 tls-wseq +!
  tls-wkey tls-nonce tls-txbuf 5
  tls-ptbuf  tls-txbuf 5 +  tw-len @ 1 +
  tls-txbuf 5 + tw-len @ 1 + +  aead-encrypt ;

: tls-write-enc  ( inner-type addr len -- )
  tw-len !  swap tw-type !
  ['] (tls-encrypt-rec) tls-aead-lock locked
  tls-txbuf  tw-len @ 22 +  tls-conn @ send ;

: (tls-decrypt-rec)  ( -- type len ok? )
  tls-riv tls-rseq @ tls-make-nonce
  1 tls-rseq +!
  tls-rkey tls-nonce tls-hdr 5
  tls-rxbuf tls-ptbuf  tr-len @ 16 -
  tls-rxbuf tr-len @ 16 - +  aead-decrypt  0= if  0 0 false exit  then
  \ Strip trailing zero padding from TLSInnerPlaintext
  tr-len @ 16 -
  begin dup 0> while
    1 -  tls-ptbuf over + c@ ?dup if
      swap dup >r  tls-ptbuf tls-rxbuf rot move
      r> true exit
    then
  repeat
  drop 0 0 false ;

\ Read one TLS record; decrypts if tls-r-enc is true.
\ Returns ( inner-type len ok? ) with payload in this session's tls-rxbuf.
: tls-read-record  ( -- type len ok? )
  tls-hdr 5 tls-conn @ tcp-read-exact 0= if  0 0 false exit  then
  tls-hdr c@ tr-type !
  tls-hdr 3 + be16@ tr-len !
  tr-len @ /tls-rec > if  0 0 false exit  then
  tls-rxbuf tr-len @ tls-conn @ tcp-read-exact 0= if  0 0 false exit  then
  tls-r-enc @ 0= if
    tr-type @ tr-len @ true exit
  then
  \ Middlebox ChangeCipherSpec (20) may arrive unencrypted during handshake
  tr-type @ 20 = if
    20 tr-len @ true exit
  then
  tr-type @ 23 <> if  0 0 false exit  then
  tr-len @ 17 < if  0 0 false exit  then
  ['] (tls-decrypt-rec) tls-aead-lock locked ;

\ ---- ClientHello Parser

variable ch-p   variable ch-end
variable ch-cs-ok  variable ch-ver-ok  variable ch-sig-ok
variable ch-eend   variable ch-kend

: tls-parse-client-hello  ( addr len -- ok? )
  over + ch-end !  ch-p !
  false ch-cs-ok !  false ch-ver-ok !  false ch-sig-ok !
  0 tls-group !  0 tls-sid-len !
  \ Handshake header: type=1 (ClientHello), 3B len
  ch-p @ 4 + ch-end @ > if false exit then
  ch-p @ c@ 1 <> if false exit then
  4 ch-p +!
  \ legacy_version (2B) + random (32B)
  ch-p @ 34 + ch-end @ > if false exit then
  34 ch-p +!
  \ legacy_session_id
  ch-p @ 1 + ch-end @ > if false exit then
  ch-p @ c@ dup 32 > if drop false exit then
  dup tls-sid-len !  1 ch-p +!
  ch-p @ over + ch-end @ > if drop false exit then
  ch-p @ tls-sid 2 pick move  ch-p +!
  \ cipher_suites (require $1303 TLS_CHACHA20_POLY1305_SHA256)
  ch-p @ 2 + ch-end @ > if false exit then
  ch-p @ be16@  2 ch-p +!
  ch-p @ over + dup ch-end @ > if 2drop false exit then
  ch-eend ! drop
  begin ch-p @ ch-eend @ < while
    ch-p @ be16@ $1303 = if true ch-cs-ok ! then
    2 ch-p +!
  repeat
  \ legacy_compression_methods
  ch-p @ 1 + ch-end @ > if false exit then
  ch-p @ c@ 1 + ch-p +!
  ch-p @ 2 + ch-end @ > if false exit then
  \ extensions
  ch-p @ be16@  2 ch-p +!
  ch-p @ + dup ch-end @ > if drop false exit then
  ch-end !
  begin ch-p @ 4 + ch-end @ > 0= while
    ch-p @ be16@  ch-p @ 2 + be16@              ( etype elen )
    4 ch-p +!
    ch-p @ over + dup ch-end @ > if 2drop drop false exit then
    ch-eend !  drop                             ( etype )
    dup $002b = if                              \ supported_versions
      ch-p @ 1 + ch-eend @ > 0= if
        ch-p @ c@  1 ch-p +!
        ch-p @ + ch-eend @ min ch-kend !
        begin ch-p @ 2 + ch-kend @ > 0= while
          ch-p @ be16@ $0304 = if true ch-ver-ok ! then
          2 ch-p +!
        repeat
      then
    then
    dup $000d = if                              \ signature_algorithms
      ch-p @ 2 + ch-eend @ > 0= if
        ch-p @ be16@  2 ch-p +!
        ch-p @ + ch-eend @ min ch-kend !
        begin ch-p @ 2 + ch-kend @ > 0= while
          ch-p @ be16@ tls-sigalg @ = if true ch-sig-ok ! then
          2 ch-p +!
        repeat
      then
    then
    dup $0033 = if                              \ key_share
      ch-p @ 2 + ch-eend @ > 0= if
        ch-p @ be16@  2 ch-p +!
        ch-p @ + ch-eend @ min ch-kend !
        begin ch-p @ 4 + ch-kend @ > 0= while
          ch-p @ be16@  ch-p @ 2 + be16@        ( grp klen )
          4 ch-p +!
          ch-p @ over + ch-kend @ > if 2drop ch-kend @ ch-p ! else
            over $11ec = over 1216 = and if
              $11ec tls-group !
              ch-p @ tls-cshare 1216 move
            then
            over $001d = over 32 = and tls-group @ $11ec <> and if
              $001d tls-group !
              ch-p @ tls-cshare 32 move
            then
            ch-p +! drop
          then
        repeat
      then
    then
    drop  ch-eend @ ch-p !
  repeat
  ch-cs-ok @ ch-ver-ok @ and ch-sig-ok @ and tls-group @ 0<> and ;

\ ---- Handshake message builder buffer (protected by tls-hs-lock)

create tls-msg 8192 allot
variable tm-pos

: tm-reset  ( -- )  0 tm-pos ! ;
: tm-c,     ( c -- )  tls-msg tm-pos @ + c!  1 tm-pos +! ;
: tm-16,    ( u16 -- )  dup 8 rshift $ff and tm-c,  $ff and tm-c, ;
: tm-24,    ( u24 -- )  dup 16 rshift $ff and tm-c,  dup 8 rshift $ff and tm-c,  $ff and tm-c, ;
: tm-bytes, ( addr len -- )  dup >r  tls-msg tm-pos @ + swap move  r> tm-pos +! ;

\ Send built handshake message (updates transcript; plain or encrypted)
: tls-send-hs  ( -- )
  tls-msg tm-pos @ tls-tr-update
  tls-w-enc @ if
    22 tls-msg tm-pos @ tls-write-enc
  else
    22 tls-msg tm-pos @ tls-write-plain
  then ;

\ ---- TLS 1.3 Key Schedule Helpers

: tls-expand-key-iv  ( secret32 key32 iv12 -- )
  >r >r
  dup s" key" 0 0 r> 32 hkdf-expand-label
      s" iv"  0 0 r> 12 hkdf-expand-label ;

\ ---- Server Flight Builders

create tls-srand 32 allot
create tls-ccs    1 c,

: tls-send-server-hello  ( -- )
  tls-srand 32 tls-random-bytes
  tm-reset
  2 tm-c,  0 tm-24,                             \ Handshake: ServerHello, placeholder len
  $0303 tm-16,                                  \ legacy_version
  tls-srand 32 tm-bytes,                        \ random (32B)
  tls-sid-len @ tm-c,  tls-sid tls-sid-len @ tm-bytes,
  $1303 tm-16,                                  \ TLS_CHACHA20_POLY1305_SHA256
  0 tm-c,                                       \ legacy_compression_method
  14 tls-sshare-len @ + tm-16,
  $002b tm-16,  2 tm-16,  $0304 tm-16,          \ supported_versions = TLS 1.3
  $0033 tm-16,  tls-sshare-len @ 4 + tm-16,     \ key_share
  tls-group @ tm-16,  tls-sshare-len @ tm-16,
  tls-sshare tls-sshare-len @ tm-bytes,
  tm-pos @ 4 -  tls-msg 1 + be24!
  tls-send-hs
  \ Middlebox-compatibility ChangeCipherSpec (not in transcript)
  20 tls-ccs 1 tls-write-plain ;

: tls-send-encrypted-extensions  ( -- )
  tm-reset
  8 tm-c,  2 tm-24,  0 tm-16,
  tls-send-hs ;

: tls-send-certificate  ( -- )
  tm-reset
  11 tm-c,  0 tm-24,                            \ Handshake: Certificate
  0 tm-c,                                       \ certificate_request_context (empty)
  tls-cert-len @ 5 + tm-24,                     \ certificate_list length
  tls-cert-len @ tm-24,                         \ cert_data length
  tls-cert-ptr @ tls-cert-len @ tm-bytes,       \ DER cert
  0 tm-16,                                      \ entry extensions (empty)
  tm-pos @ 4 -  tls-msg 1 + be24!
  tls-send-hs ;

create tls-cv-in  130 allot                     \ 64*0x20 || "TLS 1.3, server CertificateVerify\0" || th32
create tls-sigbuf 3309 allot
variable tls-siglen

: tls-send-cert-verify  ( -- )
  tls-cv-in 64 32 fill
  s" TLS 1.3, server CertificateVerify" tls-cv-in 64 + swap move
  0 tls-cv-in 97 + c!
  tls-cv-in 98 + tls-tr-hash
  tls-sigalg @ $0807 = if
    tls-key-ptr @  tls-cv-in 130  tls-sigbuf  ed25519-sign
    64 tls-siglen !
  else
    tls-key-ptr @  tls-cv-in 130  tls-sigbuf  mldsa65-sign
    3309 tls-siglen !
  then
  tm-reset
  15 tm-c,  tls-siglen @ 4 + tm-24,             \ Handshake: CertificateVerify
  tls-sigalg @ tm-16,
  tls-siglen @ tm-16,
  tls-sigbuf tls-siglen @ tm-bytes,
  tls-send-hs ;

create tls-vdata 32 allot

: tls-send-finished  ( -- )
  tls-shs-ts s" finished" 0 0 tls-sfin-k 32 hkdf-expand-label
  tls-th tls-tr-hash
  tls-sfin-k 32 hmac-key!
  tls-th 32 tls-vdata hmac
  tm-reset
  20 tm-c,  32 tm-24,                           \ Handshake: Finished
  tls-vdata 32 tm-bytes,
  tls-send-hs ;

\ ---- Public TLS 1.3 Server API (multi-task safe)

10000 constant tls-hs-timeout   \ default handshake timeout (ms) when io-timeout = 0

: tls-active  ( -- n )          \ count currently allocated TLS session slots
  0  #tls-sessions 0 do  i tls-slot t.used @ if 1 + then  loop ;

: (tls-accept)  ( ch-len -- ok? )
  tls-zeros 32 0 fill
  0 0 tls-ehash sha256
  tls-tr-init

  \ 1. Hash & parse ClientHello (already read into this session's tls-rxbuf)
  dup tls-rxbuf swap tls-tr-update
  tls-rxbuf swap tls-parse-client-hello 0= if false exit then

  \ 2. Key Exchange: X25519MLKEM768 (0x11EC) or X25519 (0x001D)
  tls-group @ $11ec = if
    tls-cshare tls-sshare tls-ss x25519mlkem768-server 0= if false exit then
    1120 tls-sshare-len !  64 tls-ss-len !
  else
    tls-xsk 32 tls-random-bytes
    tls-xsk tls-sshare x25519-base
    tls-xsk tls-cshare tls-ss x25519
    tls-xsk 32 0 fill
    32 tls-sshare-len !  32 tls-ss-len !
  then

  \ 3. Send ServerHello + ChangeCipherSpec
  tls-send-server-hello

  \ 4. Derive Handshake Traffic Keys (RFC 8446 §7.1)
  tls-zeros 32 tls-zeros 32 tls-early hkdf-extract
  tls-early s" derived" tls-ehash tls-deriv derive-secret
  tls-deriv 32 tls-ss tls-ss-len @ tls-hs-sec hkdf-extract
  tls-th tls-tr-hash
  tls-hs-sec s" c hs traffic" tls-th tls-chs-ts derive-secret
  tls-hs-sec s" s hs traffic" tls-th tls-shs-ts derive-secret
  tls-chs-ts tls-chs-key tls-chs-iv tls-expand-key-iv
  tls-shs-ts tls-shs-key tls-shs-iv tls-expand-key-iv

  \ Activate handshake encryption keys in this session
  tls-chs-key tls-rkey 32 move  tls-chs-iv tls-riv 12 move
  tls-shs-key tls-wkey 32 move  tls-shs-iv tls-wiv 12 move
  0 tls-rseq !  0 tls-wseq !
  true tls-r-enc !  true tls-w-enc !

  \ 5. Send encrypted server flight: EE, Certificate, CertificateVerify, Finished
  tls-send-encrypted-extensions
  tls-send-certificate
  tls-send-cert-verify
  tls-send-finished

  \ 6. Derive Application Traffic Keys + expected Client Finished
  tls-th tls-tr-hash
  tls-hs-sec s" derived" tls-ehash tls-deriv derive-secret
  tls-deriv 32 tls-zeros 32 tls-m-sec hkdf-extract
  tls-m-sec s" c ap traffic" tls-th tls-cap-ts derive-secret
  tls-m-sec s" s ap traffic" tls-th tls-sap-ts derive-secret
  tls-cap-ts tls-cap-key tls-cap-iv tls-expand-key-iv
  tls-sap-ts tls-sap-key tls-sap-iv tls-expand-key-iv
  tls-chs-ts s" finished" 0 0 tls-cfin-k 32 hkdf-expand-label
  tls-cfin-k 32 hmac-key!
  tls-th 32 tls-cfin-ex hmac

  \ 7. Read Client Finished (skipping any middlebox ChangeCipherSpec)
  begin
    tls-read-record 0= if 2drop false exit then
    over 20 = while 2drop
  repeat
  swap 22 <> if drop false exit then
  36 <> if false exit then
  tls-rxbuf c@ 20 <> if false exit then
  tls-rxbuf 1 + be24@ 32 <> if false exit then
  tls-rxbuf 4 + tls-cfin-ex 32 bytes-differ if false exit then

  \ 8. Activate Application Traffic Keys; wipe handshake secrets
  tls-cap-key tls-rkey 32 move  tls-cap-iv tls-riv 12 move
  tls-sap-key tls-wkey 32 move  tls-sap-iv tls-wiv 12 move
  0 tls-rseq !  0 tls-wseq !
  tls-ss 64 0 fill  tls-hs-sec 32 0 fill
  true ;

: tls-run-hs  ( ch-len -- ok? )  ['] (tls-accept) tls-hs-lock locked ;

: tls-accept  ( conn -- ok? )
  tls-alloc dup 0= if  2drop false exit  then
  t.conn !
  io-timeout @ >r
  io-timeout @ 0= if tls-hs-timeout io-timeout ! then
  \ Read ClientHello into this session's rxbuf BEFORE taking tls-hs-lock
  tls-read-record 0= if
    2drop  r> io-timeout !  tls-ctx tls-free  false exit
  then
  swap 22 <> if
    drop  r> io-timeout !  tls-ctx tls-free  false exit
  then
  ['] tls-run-hs catch if  drop false  then
  r> io-timeout !
  dup 0= if  tls-ctx tls-free  then ;

\ Send application data (chunks at 16384 bytes)
: tls-send  ( addr len -- )
  ts-rem !  ts-p !
  begin ts-rem @ 0> while
    ts-rem @ 16384 min
    23 ts-p @ 2 pick tls-write-enc
    dup ts-p +!  negate ts-rem +!
  repeat ;

\ Receive up to max application-data bytes (0 = EOF/close_notify, -1 = error)
: tls-recv  ( buf max -- n )
  tls-app-len @ 0= if
    begin
      tls-read-record 0= if 2drop 2drop -1 exit then
      over 23 = if                              \ Application Data
        nip  tls-app-len !  0 tls-app-off !  true
      else
        over 21 = if                            \ Alert
          2drop 2drop 0 exit                    \ close_notify or fatal alert -> EOF
        else
          2drop false                           \ ignore post-handshake / CCS
        then
      then
    until
  then
  tls-app-len @ min
  tls-rxbuf tls-app-off @ +  rot  2 pick move
  dup tls-app-off +!  dup negate tls-app-len +! ;

create tls-cn  1 c, 0 c,                        \ Alert: warning(1), close_notify(0)

: tls-close  ( -- )
  tls-ctx 0= if exit then
  tls-w-enc @ if  21 tls-cn 2 ['] tls-write-enc catch if drop 2drop then  then
  tls-conn @ >r
  tls-ctx tls-free
  r> close-connection ;
