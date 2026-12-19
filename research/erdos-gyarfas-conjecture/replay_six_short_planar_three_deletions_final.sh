#!/bin/sh
set -eu
for p in 333 332 331 33 322 321;do
 node verify_six_short_planar_paired_coverage.js 3 "$p" 10,10,10 '' --stream
done >three-upper.jsonl
node verify_six_short_planar_three_deletions_final_extension.js three-upper.jsonl 188
node verify_six_short_planar_three_deletions_222.js 3 222 10,10,10 '' --stream >three-222.jsonl
node verify_six_short_planar_three_deletions_final_extension.js three-222.jsonl 864
rm -f three-upper.jsonl three-222.jsonl
