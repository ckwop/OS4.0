\ net/dhcp.fs: DHCPv4 client (RFC 2131, TD-18).
\ Discovers and renews my-ip, netmask and gateway over UDP ports 68/67.
\ Replies arrive through udp-in on port 68 (DHCP-IN); outgoing broadcasts
\ build their own IPv4/UDP header from 0.0.0.0 to 255.255.255.255 so they
\ work before an address is assigned.

68 constant dhcp-client-port
67 constant dhcp-server-port
240 constant /dhcp-fixed        \ fixed BOOTP header (236) + 4-byte magic cookie
$63825363 constant dhcp-magic

\ Message types (option 53)
1 constant dhcp-discover
2 constant dhcp-offer
3 constant dhcp-request
5 constant dhcp-ack
6 constant dhcp-nak

\ Client states
0 constant dhcp-idle
1 constant dhcp-selecting       \ sent DISCOVER, waiting for OFFER
2 constant dhcp-requesting      \ sent REQUEST, waiting for ACK
3 constant dhcp-bound           \ lease active

variable dhcp-state
variable dhcp-xid               \ current 32-bit transaction ID
variable dhcp-offer-ip          \ yiaddr from OFFER
variable dhcp-server-ip         \ option 54 (server identifier)
variable dhcp-lease             \ lease duration in seconds
variable dhcp-renew-at          \ counter value at which to renew (T1)
variable dhcp-timeout-ms   5000 dhcp-timeout-ms !

\ Scratch fields filled by DHCP-PARSE-OPTS from an incoming reply
variable dhcp-opt-type          \ option 53 (0 if absent)
variable dhcp-opt-mask          \ option 1  (0 if absent)
variable dhcp-opt-router        \ option 3  (0 if absent)
variable dhcp-opt-server        \ option 54 (0 if absent)
variable dhcp-opt-lease         \ option 51 (0 if absent)

300 reserve constant dhcp-buf   \ outgoing DHCP message (reserved: TD-33)

\ ---- Validation

: dhcp-ip-ok?  ( ip -- flag )   \ non-zero, unicast, not loopback
  dup 0<>  over $e0000000 u< and  swap 24 rshift 127 <> and ;
: dhcp-mac=?  ( addr -- flag )  \ 6 bytes at addr match our MAC
  dup n32@ net-mac n32@ =  swap 4 + n16@ net-mac 4 + n16@ = and ;
: dhcp-reply-ok?  ( data len -- flag )  \ BOOTREPLY matching our MAC, xid and magic
  /dhcp-fixed < if  drop false exit  then
  dup c@ 2 =  over 1+ c@ 1 = and  over 2 + c@ 6 = and
  over 4 + n32@ dhcp-xid @ = and
  over 236 + n32@ dhcp-magic = and
  swap 28 + dhcp-mac=? and ;

\ ---- Option parsing (bounded by len; hostile options cannot overrun or loop)

: dhcp-opt-one  ( addr olen code -- )  \ record one validated option
  dup 53 = if  drop 1 = if c@ dhcp-opt-type ! else drop then exit  then
  dup 1 =  if  drop 4 = if n32@ dhcp-opt-mask ! else drop then exit  then
  dup 3 =  if  drop 4 < 0= if n32@ dhcp-opt-router ! else drop then exit  then
  dup 54 = if  drop 4 = if n32@ dhcp-opt-server ! else drop then exit  then
  51 =     if  4 = if n32@ dhcp-opt-lease ! else drop then exit  then
  2drop ;

: dhcp-parse-opts  ( addr len -- )
  0 dhcp-opt-type !  0 dhcp-opt-mask !  0 dhcp-opt-router !
  0 dhcp-opt-server !  0 dhcp-opt-lease !
  begin dup 0> while
    over c@
    dup 0= if  drop 1 /string
    else dup 255 = if  drop 2drop exit
    else
      over 2 < if  0 dhcp-opt-type !  drop 2drop exit  then
      2 pick 1+ c@                                   ( addr len code olen )
      dup 2 + 3 pick > if  0 dhcp-opt-type !  2drop 2drop exit  then
      >r  2 pick 2 + r@ rot dhcp-opt-one
      r> 2 + /string
    then then
  repeat 2drop ;

\ ---- Building and sending broadcast requests (0.0.0.0:68 -> 255.255.255.255:67)

: dhcp-init-hdr  ( -- )
  dhcp-buf 300 0 fill
  1 dhcp-buf c!                              \ BOOTREQUEST
  1 dhcp-buf 1+ c!                           \ Ethernet
  6 dhcp-buf 2 + c!                          \ hlen 6
  dhcp-xid @ dhcp-buf 4 + n32!
  $8000 dhcp-buf 10 + n16!                   \ broadcast flag
  net-mac dhcp-buf 28 + 6 cmove
  dhcp-magic dhcp-buf 236 + n32! ;

: dhcp-opt1!  ( b code p -- p' )  tuck c! 1+  1 over c! 1+  tuck c! 1+ ;
: dhcp-opt4!  ( u code p -- p' )  tuck c! 1+  4 over c! 1+  tuck n32! 4 + ;
: dhcp-prl!   ( p -- p' )  55 over c! 1+  2 over c! 1+  1 over c! 1+  3 over c! 1+ ;
: dhcp-end!   ( p -- len )  255 over c! 1+  dhcp-buf - ;

: dhcp-build-discover  ( -- len )
  dhcp-init-hdr
  dhcp-buf /dhcp-fixed +
  dhcp-discover 53 rot dhcp-opt1!
  dhcp-prl!  dhcp-end! ;

: dhcp-build-request  ( -- len )
  dhcp-init-hdr
  dhcp-buf /dhcp-fixed +
  dhcp-request 53 rot dhcp-opt1!
  dhcp-offer-ip @ 50 rot dhcp-opt4!
  dhcp-server-ip @ ?dup if  54 rot dhcp-opt4!  then
  dhcp-prl!  dhcp-end! ;

: (dhcp-send)  ( len -- )
  dhcp-client-port tx-udp udp-sport + n16!
  dhcp-server-port tx-udp udp-dport + n16!
  >r  dhcp-buf tx-udp /udp + r@ cmove
  r> /udp +  dup tx-udp udp-length + n16!
  0 tx-udp udp-checksum + n16!
  0 broadcast-ip 2 pick proto-udp pseudo-sum  tx-udp 2 pick sum16 fold
  ?dup 0= if $ffff then  tx-udp udp-checksum + n16!
  /ip +
  $45 tx-ip ip-ver-ihl + c!  0 tx-ip 1+ c!
  dup tx-ip ip-length + n16!
  1 ip-next-id +!  ip-next-id @ tx-ip ip-ident + n16!
  0 tx-ip ip-fragment + n16!  64 tx-ip ip-ttl + c!
  proto-udp tx-ip ip-protocol + c!
  0 tx-ip ip-src + n32!  broadcast-ip tx-ip ip-dst + n32!
  0 tx-ip ip-checksum + n16!  tx-ip /ip checksum tx-ip ip-checksum + n16!
  >r  tx-frame broadcast-mac type-ipv4 r> eth-send ;

: dhcp-send  ( len -- )  ['] (dhcp-send) tx-lock locked ;

\ ---- Receiving replies and state transitions

: dhcp-apply  ( yiaddr -- )  \ install leased configuration and schedule T1 renewal
  my-ip !
  dhcp-opt-mask @ ?dup if  netmask !  then
  dhcp-opt-router @ ?dup if  gateway !  then
  dhcp-opt-lease @ ?dup 0= if  3600  then
  60 max  86400 min  dup dhcp-lease !
  1 rshift 1000 * deadline dhcp-renew-at !
  dhcp-bound dhcp-state ! ;

: dhcp-in  ( data len -- )
  dhcp-state @ dhcp-idle = if  2drop exit  then
  2dup dhcp-reply-ok? 0= if  2drop exit  then
  over 16 + n32@ >r
  /dhcp-fixed /string dhcp-parse-opts
  dhcp-opt-type @
  dup dhcp-offer =  dhcp-state @ dhcp-selecting = and if
    drop  r> dup dhcp-ip-ok? if
      dhcp-offer-ip !  dhcp-opt-server @ dhcp-server-ip !
      dhcp-requesting dhcp-state !
      dhcp-build-request dhcp-send
    else drop then exit
  then
  dup dhcp-ack =  dhcp-state @ dhcp-requesting = and if
    drop  r> dup dhcp-ip-ok? if  dhcp-apply  else drop  then exit
  then
  dhcp-nak =  dhcp-state @ dhcp-requesting = and if
    r> drop  dhcp-idle dhcp-state !  exit
  then
  r> drop ;

' dhcp-in dhcp-client-port udp-bind

\ ---- Public words

: dhcp-start-discover  ( -- )
  random $ffffffff and ?dup 0= if 1 then  dhcp-xid !
  0 dhcp-offer-ip !  0 dhcp-server-ip !
  dhcp-selecting dhcp-state !
  dhcp-build-discover dhcp-send ;

: dhcp  ( -- flag )  \ acquire a lease via DHCP; false on timeout (keeps current config)
  net-up? 0= if  false exit  then
  dhcp-start-discover
  dhcp-timeout-ms @ deadline
  begin
    dhcp-state @ dhcp-bound = if  drop true exit  then
    dhcp-state @ dhcp-idle = if  drop false exit  then
    dup expired? if  drop  dhcp-idle dhcp-state !  false exit  then
    20 ms
  again ;

: dhcp-timers  ( -- )  \ renew an active lease when T1 passes
  dhcp-state @ dhcp-bound <> if exit then
  dhcp-renew-at @ ?dup 0= if exit then
  expired? 0= if exit then
  dhcp-offer-ip @ 0= if  my-ip @ dhcp-offer-ip !  then
  dhcp-requesting dhcp-state !
  dhcp-build-request dhcp-send ;
