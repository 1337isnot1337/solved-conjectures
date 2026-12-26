#!/usr/bin/env bash
# From lean/ run lake env bash ../research/grekos-exact-order/verify_density.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
export LEAN_NUM_THREADS=1

cp "$here/GrekosDensity.lean" .
lean -j1 -DwarningAsError=true -o GrekosDensity.olean GrekosDensity.lean
echo 'import GrekosDensity' > Audit.lean
awk '/^theorem / { print "#print axioms GrekosDensity." $2 }' GrekosDensity.lean >> Audit.lean
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 9
lean -j1 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 9
leanchecker -v GrekosDensity
