#!/bin/sh
set -eu
v=verify_six_short_planar_paired_coverage.js
{
 for p in 3 4 5 6;do node "$v" 3 "$p" 18 '' --stream;done
 for p in 12 13 21 22 23 31 32 33 41 42 43;do node "$v" 3 "$p" 14,10 '' --stream;done
 for p in 3 4;do node "$v" 3 "$p" 14 '' --stream;done
 node "$v" 3 3 10 '' --stream
} >paired-low.jsonl
node verify_six_short_planar_paired_coverage_extension.js paired-low.jsonl 3796
rm -f paired-low.jsonl
