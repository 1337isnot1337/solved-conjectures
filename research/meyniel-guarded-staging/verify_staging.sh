#!/usr/bin/env bash
# Run with lake env from lean/. This research proof uses one module from main.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
revision=3936c8bb676af3bcd0d8f643068239ce7bf85915
source_file=lean/Conjectures/MeynielGuardedTerritory.lean
if ! git -C "$here" cat-file -e "$revision:$source_file" 2>/dev/null; then
    echo "Fetch commit $revision from 1337isnot1337/solved-conjectures first." >&2
    exit 1
fi

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/Conjectures"
git -C "$here" show "$revision:$source_file" > "$work/Conjectures/MeynielGuardedTerritory.lean"
cp "$here/MeynielTriangular.lean" "$work/"
cd "$work"
export LEAN_PATH="$PWD:$LEAN_PATH"

lean -j2 -DwarningAsError=true -o Conjectures/MeynielGuardedTerritory.olean Conjectures/MeynielGuardedTerritory.lean
lean -j2 -DwarningAsError=true -o MeynielTriangular.olean MeynielTriangular.lean

names=(
    le_triBudget
    tri_le_sqrt
    tri_mono
    tri_drop
    greedy_tri
    capture_triangular
    triRate_nonneg
    triRate_eq
    triRate_le_sqrt
    tri_support
    round_prices
    capture_affine
    capture_triangular_fractional
    tri_discrete_line
    capture_discrete
    capture_discrete_uniform
    discrete_le_rate
    eight_stages
    tri_total
    capture_triangular_uniform
    sharp_stage_budget
)
echo 'import MeynielTriangular' > Audit.lean
for name in "${names[@]}"; do
    echo "#print axioms MeynielGuardedTerritory.$name" >> Audit.lean
done
lean -j2 -DwarningAsError=true Audit.lean | tee audit.txt
for name in "${names[@]}"; do
    grep -Fxq "'MeynielGuardedTerritory.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.txt
done
leanchecker -v Conjectures.MeynielGuardedTerritory MeynielTriangular
