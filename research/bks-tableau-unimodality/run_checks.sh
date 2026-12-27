#!/usr/bin/env bash
# Certificates of LARGE-TILT.md and MEDIUM-AFT.md and the exact ranges of FINITE.md except n<=80, which is
#   for i in $(seq 0 15); do build/exact4 fall 1 80 $i 16 > logs/small80_$i.log; done
#   python3 check_exceptions.py all 1 80 logs/small80_*.log
# Needs g++ with OpenMP on x86-64 and MPFR. Stops at the first failure.
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
mkdir -p build logs
say() { printf '%s %s\n' "$(date -u +%H:%M:%S)" "$*"; }
trap 'say "STOPPED WITH A FAILURE"' ERR
sha256sum *.cpp *.h *.py run_checks.sh | tee logs/sources.sha256
g++ --version | head -1
IVL="g++ -std=c++17 -O2 -march=native -frounding-math -ffp-contract=off"
for p in ivl_test check_kernels tilt tilt0 medium_aft; do $IVL -o build/$p $p.cpp -lmpfr -lgmp; done
EXACT="g++ -std=c++17 -O3 -march=native -fopenmp"
$EXACT -o build/two_copies two_copies.cpp
$EXACT -DW=4 -o build/exact4 exact_signs.cpp
$EXACT -DW=6 -o build/exact6 exact_signs.cpp

say interval arithmetic
build/ivl_test | tee logs/ivl_test.log
say kernels
build/check_kernels | tee logs/kernels.log
say first 177 comparisons
python3 check_transfer.py | tee logs/transfer.log
for defect in 1 0; do
  say two copies, defect $defect
  build/two_copies 24 81 $defect | tee logs/two_copies_$defect.log
done
grep -q "no nonrectangular shape" logs/two_copies_1.log
# With defect 0 only shapes with at most four cells outside two lines may remain.
awk '/shapes with/ { if ($4 + 0 > 4) bad = 1 } END { exit bad }' logs/two_copies_0.log
say medium aft
build/medium_aft 5 6 600 0 | tee logs/medium_aft_5.log
build/medium_aft 7 26 300 0 | tee logs/medium_aft_7.log
say all tilts up to 0.0014
build/tilt0 .0014 .01 .15 400 1 | tee logs/tilt0.log
say larger tilts
python3 cells.py | xargs -P "$OMP_NUM_THREADS" -L 1 build/tilt > logs/tilt.log
python3 cells.py --check logs/tilt.log
say exact ranges
build/exact4 faft 5 6 81 599 > logs/aft_5.log
python3 check_exceptions.py aft 5 6 81 599 logs/aft_5.log
build/exact4 faft 7 26 81 299 > logs/aft_7.log
python3 check_exceptions.py aft 7 26 81 299 logs/aft_7.log
build/exact6 fthin 81 339 > logs/thin.log
python3 check_exceptions.py thin 81 339 logs/thin.log
say "all checks passed"
