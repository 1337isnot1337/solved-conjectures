#!/usr/bin/env bash
# Rebuilds and reruns all checks of Section 9 of PROOF.md. Two processes, about two minutes in total.
# usage: run.sh [work directory]
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd); work=${1:-$(mktemp -d)}; cd "$work"
for f in aj chk radial; do g++ -O3 -march=native -std=c++20 -w -o $f "$src/$f.cpp"; done
c() { local j=$1 k=$2 slack=$3 mode=$4; shift 4; for t in "$@"; do ./chk "$j" "$k" "$slack" "$mode" "$t" "part_$j$k"_; done; }
one() { python3 "$src/lower_bound.py"; for k in 3 4 6; do python3 "$src/slope2.py" $k; ./aj 2 $k; done
  ./radial 2 8; ./radial 3 5; ./radial 4 2; ./radial 5 1
  for a in "3 4" "3 5" "4 5" "3 6" "4 6" "5 6" "3 7" "3 8" "3 9" "3 10" "4 7"; do ./aj $a; done
  c 3 4 3 all 0 1 2; c 3 5 3 all 0 1 2; c 3 6 3 all 0 1 2; c 4 5 4 few 0 1 2 3; c 4 6 3 all 0 1 2 3; }
two() { c 5 6 4 all 0 3; c 5 6 4 few 1 2 4; }
one > one.txt & two > two.txt & wait %1; wait %2
for a in "3 4" "3 5" "4 5" "3 6" "4 6" "5 6"; do set -- $a; ./chk "$1" "$2" merge "part_$1$2"_; done > merge.txt
cat one.txt two.txt merge.txt | tee output.txt
