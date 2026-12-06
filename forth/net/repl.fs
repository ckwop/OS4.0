\ net/repl.fs: the network REPL. Telnet to port 4000 for the sandbox, or to
\ 4001 for the full Forth after the admin password. Until a password is set
\ (on the console, with SET-ADMIN-PASSWORD), port 4001 turns everyone away.
\ Each port allows a few sessions at once; each session runs in a pooled task
\ of its own, until BYE, the end of input, the client going away, or
\ SESSION-IDLE ms without input.

4000 constant sandbox-port
4001 constant admin-port
998 constant admin-record       \ blocks 998 and 999: the admin password's hash
variable session-idle  600000 session-idle !    \ ms
variable sessions-served        \ sessions that have ended
variable sessions-refused       \ connections turned away because the door was full

\ ---- The admin password

\ ADMIN-PW is shared by the admin sessions, and RECORD@ and HASH-PASSWORD pause
\ while they fill a buffer: so the record is read into PW-READ (under
\ RECORDS-LOCK) and copied whole, without a pause, and a new hash is made in
\ NEW-HASH. ADMIN-PW is only ever a whole stored record (defect 42).
create admin-pw  /password allot
create pw-read   /password allot
create new-hash  /password allot
: admin-password?  ( -- flag )  \ one is set: its hash is now in ADMIN-PW
  pw-read /password admin-record ['] record@ catch if  2drop drop false exit  then
  /password = dup if  pw-read admin-pw /password move  then ;
: read-secret  ( -- addr len )  \ a line typed without echo, in PAD
  true hidden !  pad 64 accept  false hidden !  pad swap  cr ;
: forget-secret  ( -- )  pad 64 0 fill ;

create new-pw 64 allot
variable new-pw-len
semaphore admin-pw-lock         \ one SET-ADMIN-PASSWORD at a time: NEW-PW is shared
: (set-admin-password)  ( -- )
  ." New admin password: " read-secret
  dup 0= if  2drop ." Not changed." cr exit  then
  dup new-pw-len !  new-pw swap move  forget-secret
  ." Again: " read-secret  new-pw new-pw-len @ compare  forget-secret
  if  new-pw 64 0 fill  ." They differ: not changed." cr exit  then
  new-pw new-pw-len @ new-hash hash-password  new-pw 64 0 fill
  new-hash /password admin-record record!
  ." Admin password set." cr ;
: set-admin-password  ( -- )  \ asks for it twice, without echo, and stores its hash
  ['] (set-admin-password) admin-pw-lock locked ;

: login?  ( -- flag )  \ three tries at the admin password, under the shared failed-login budget
  3 0 do
    login-allowed? 0= if
      ." Too many failed logins: try again later." cr  false unloop exit
    then
    ." Password: " read-secret admin-pw password?  forget-secret
    if true unloop exit then
    eof @ if false unloop exit then
    login-fail  ." Wrong password." cr
  loop false ;

\ ---- Sessions

: end-session  ( -- )  true eof ! ;               \ BYE in a session
: greet  ( addr u -- )  ." OS 4.0 " type ." . Type bye to leave." cr ;
: sandbox-session  ( -- )  sandbox-wordlist 1 set-order  s" sandbox" greet  repl ;
: admin-session  ( -- )
  admin-password? 0= if
    ." No admin password is set: set one on the console with set-admin-password." cr
    exit
  then
  login? 0= if  ." Goodbye." cr exit  then
  only  s" full Forth" greet  repl ;

\ ---- Doors: a port, the word that runs its sessions, how many it allows and
\ has. An app makes its own with PORT-DOOR and serves it with SERVE-DOOR.

0
1 cells field door.port
1 cells field door.run
1 cells field door.limit
1 cells field door.count
1 cells field door.next
constant /door
variable doors                  \ every door, newest first
: port-door  ( port run-xt limit "name" -- )
  create  here >r  rot , swap , , 0 ,  doors @ ,  r> doors ! ;
sandbox-port ' sandbox-session 16 port-door sandbox-door
admin-port ' admin-session 4 port-door admin-door
: door-of  ( conn -- door )  \ the door whose port it came in on
  c.lport @  doors @  begin  2dup door.port @ <>  while  door.next @  repeat  nip ;

\ A session runs its door's word with the connection as its terminal. However
\ it ends, even if the client is gone before the terminal is set up, the
\ door's place is given back, the connection closed and the task put back as
\ it was (proofs/OS4/Sessions.lean).
: farewell  ( n -- )  cr .error ;                  \ why the session ended, if it can be told
: (session)  ( conn run-xt -- )  swap telnet-terminal  execute ;
: tidy-session  ( i*x -- )  reset  only  false hidden !  1 sessions-served +! ;
: session  ( conn door -- )
  over >r  dup >r  'bye @ >r  door.run @
  0 eof !  ['] end-session 'bye !  0 state !  decimal
  session-idle @ io-timeout !
  ['] (session) catch ?dup if  ['] farewell catch if drop then  then
  console-terminal  0 io-timeout !  r> 'bye !
  -1 r> door.count +!  r> close-connection  tidy-session ;
: run-session  ( conn -- )  dup door-of session ;
: turn-away  ( conn -- )  \ the door is full: say so, and close
  5000 io-timeout !
  dup >r  s" Too many sessions: try again later." r@ ['] send-line catch if drop 2drop then
  r> close-connection  0 io-timeout !  1 sessions-refused +! ;

\ A connection gets a task of its own, or one to turn it away if the door is
\ full; with no task to be had, it is reset.
: away  ( conn -- )
  dup ['] turn-away ['] spawn catch if  2drop drop-connection  else  2drop  then ;
: admit  ( conn door -- )
  dup door.count @  over door.limit @ < 0= if  drop away exit  then
  1 over door.count +!
  over ['] run-session ['] spawn catch
  if  2drop  -1 swap door.count +!  drop-connection  else  drop 2drop  then ;

\ A pause after each connection: with several waiting, ACCEPT-CONNECTION
\ returns at once, and the listener must still yield (proofs/yields.txt).
: serve-door  ( door -- )  \ forever
  dup door.port @ listen
  begin  dup door.port @ accept-connection  over admit  pause  again ;
: sandbox-doors  ( -- )  sandbox-door serve-door ;
: admin-doors    ( -- )  admin-door serve-door ;

task sandbox-listener
task admin-listener
: start-admin  ( -- )  \ port 4001 alone, for an app that serves 4000 itself
  net-up? if  ['] admin-doors ['] restarting admin-listener start-with  then ;
: start-repl  ( -- )  \ the listeners are supervised: see RESTARTING
  net-up? if  ['] sandbox-doors ['] restarting sandbox-listener start-with  then
  start-admin ;
