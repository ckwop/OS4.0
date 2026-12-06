\ ec2-stubs.fs: temporary Stage 2 HAL stubs for the EC2=1 kernel before
\ NVMe (Stage 3), ENA and RNDR/jitter entropy (Stage 4) land.

: #disks     ( -- n )             0 ;
: blk-count  ( disk -- u )        drop 0 ;
: blk-read   ( addr u disk -- )   drop 2drop -33 throw ;
: blk-write  ( addr u disk -- )   drop 2drop -34 throw ;
: blk-flush  ( disk -- )          drop ;

create ec2-mac 6 allot
: net-up?    ( -- flag )          false ;
: net-mac    ( -- addr )          ec2-mac ;
: net-send   ( addr len -- )      2drop ;
: net-poll   ( addr -- len )      drop 0 ;

: entropy    ( addr u -- )        2drop -272 throw ;
