#!/bin/sh
set -eu
v=verify_six_short_planar_two_final_basic.js
x=verify_six_short_planar_two_final_extension.js
{
 for p in 53 62 63;do node "$v" 2 "$p" 18,10 03 --stream;done
 node "$v" 2 44 14,14 03 --stream
 for p in 433 432 431 422 333 332 233;do node "$v" 2 "$p" 14,10,10 03 --stream;done
} >two-deletion-layouts.jsonl
node "$x" two-deletion-layouts.jsonl 8
v=verify_six_short_planar_two_final_early.js
{
 for p in 3333 3332 3331 333 3322 332 3311;do node "$v" 2 "$p" 10,10,10,10 03 --stream;done
} >two-deletion-layouts.jsonl
node "$x" two-deletion-layouts.jsonl 128
v=verify_six_short_planar_two_final_paired.js
{
 for p in 3321 3222;do node "$v" 2 "$p" 10,10,10,10 03 --stream;done
} >two-deletion-layouts.jsonl
node "$x" two-deletion-layouts.jsonl 0
v=verify_six_short_planar_two_final_exact.js
{
 for p in 3221 2222;do node "$v" 2 "$p" 10,10,10,10 03 --stream;done
} >two-deletion-layouts.jsonl
node "$x" two-deletion-layouts.jsonl 0
rm -f two-deletion-layouts.jsonl
