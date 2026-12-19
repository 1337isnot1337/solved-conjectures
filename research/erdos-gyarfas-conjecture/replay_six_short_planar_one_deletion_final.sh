#!/bin/sh
set -eu
x=verify_six_short_planar_one_final_extension.js
v=verify_six_short_planar_one_final_low.js
{
 for w in 633 632 631 622 533 532 433;do node "$v" 1 "$w" 18,10,10 0134 --stream;done
 for w in 443 442 433;do node "$v" 1 "$w" 14,14,10 0134 --stream;done
 for w in 4333 4332 4331 433 4322 4321 4222 3333 3332 3331 3322 2333 2332 1333;do node "$v" 1 "$w" 14,10,10,10 0134 --stream;done
} >one-final-layouts.jsonl
node "$x" one-final-layouts.jsonl 4
v=verify_six_short_planar_one_final_high.js
{
 for w in 33333 33332 33331 3333 33322 33321 3332 33311 3331 33222 33221 3322 33211 32222;do node "$v" 1 "$w" 10,10,10,10,10 0134 --stream;done
} >one-final-layouts.jsonl
node "$x" one-final-layouts.jsonl 20
v=verify_six_short_planar_one_final_exact.js
{
 for w in 32221 22222;do node "$v" 1 "$w" 10,10,10,10,10 0134 --stream;done
} >one-final-layouts.jsonl
node "$x" one-final-layouts.jsonl 0
rm -f one-final-layouts.jsonl
