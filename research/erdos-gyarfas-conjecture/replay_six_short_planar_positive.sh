#!/bin/sh
set -eu
v=verify_six_short_planar_positive_layout.js
x=verify_six_short_planar_positive_extension.js
{
 for p in 2 3 4; do node "$v" 2 "$p" 14 '' --stream; done
} > positive-layouts.jsonl
node "$x" positive-layouts.jsonl 479
{
 for p in 33 32 31 3 22 21 2 11; do QUOTIENT=1 node "$v" 2 "$p" 10,10 '' --stream; done
} > positive-layouts.jsonl
node "$x" positive-layouts.jsonl 8872
{
 for p in 33 42 43; do node "$v" 1 "$p" 14,10 03 --stream; done
} > positive-layouts.jsonl
node "$x" positive-layouts.jsonl 130
{
 for p in 332 333; do node verify_six_short_planar_positive_sync.js 1 "$p" 10,10,10 03 --stream; done
} > positive-layouts.jsonl
node "$x" positive-layouts.jsonl 16
rm -f positive-layouts.jsonl
