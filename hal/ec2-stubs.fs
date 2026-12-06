\ ec2-stubs.fs: temporary Stage 3 HAL stubs for EC2=1 before ENA and
\ RNDR/jitter entropy (Stage 4) land.

create ec2-mac 6 allot
: net-up?    ( -- flag )          false ;
: net-mac    ( -- addr )          ec2-mac ;
: net-send   ( addr len -- )      2drop ;
: net-poll   ( addr -- len )      drop 0 ;

: entropy    ( addr u -- )        2drop -272 throw ;
