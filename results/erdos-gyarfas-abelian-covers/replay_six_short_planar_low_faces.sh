#!/bin/sh
set -eu
v=verify_six_short_planar_low_faces_layout.js
e=verify_six_short_planar_low_faces_extension.js
for word in 433 432 431 422 421 333 332 331 322 233 232 133;do
  node "$v" 1 "$word" 14,10,10 013 --stream
done >one-low.jsonl
n=$(grep -c '^{"F":' one-low.jsonl)
node "$e" one-low.jsonl "$n"
for word in 43 42 41 33 32 31 23 22 21 13 12;do
  node "$v" 2 "$word" 14,10 0 --stream
done >two-low.jsonl
m=$(grep -c '^{"F":' two-low.jsonl)
node "$e" two-low.jsonl "$m"
rm -f one-low.jsonl two-low.jsonl
