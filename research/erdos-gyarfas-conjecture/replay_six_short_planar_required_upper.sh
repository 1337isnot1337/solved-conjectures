#!/bin/sh
set -eu
v=verify_six_short_planar_required_upper.js
x=verify_six_short_planar_required_upper_extension.js
for w in 3222 3321 3322 333 3331 3332 3333;do node "$v" 1 "$w" 10,10,10,10 013 --stream;done >required-one.jsonl
node "$x" required-one.jsonl 182
for w in 322 331 332 333;do node "$v" 2 "$w" 10,10,10 0 --stream;done >required-two.jsonl
node "$x" required-two.jsonl 0
rm -f required-one.jsonl required-two.jsonl
