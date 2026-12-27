#!/usr/bin/env bash
# From lean/ run lake env bash ../research/shifted-lonely-runner/replay_local.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
export LEAN_NUM_THREADS=1

mkdir Conjectures
cp "$here"/../../lean/Conjectures/{Loneliness,ShiftedLonelyRunnerCertificate}.lean Conjectures/
cp "$here"/ShiftedLonelyRunnerLocal.lean .
python3 "$here"/check_local_covers.py --lean-dir .

modules=(Conjectures.Loneliness Conjectures.ShiftedLonelyRunnerCertificate
         ShiftedLonelyRunnerLocal Cover{79..84})
for m in "${modules[@]}"; do
    file=${m//.//}
    lean -j1 -s48000 -M2200 -DwarningAsError=true -o "$file.olean" "$file.lean"
    echo "import $m" >> Audit.lean
done
cat >> Audit.lean <<'EOF'
open ShiftedLonelyRunner.LocalProfile ShiftedLonelyRunner.LocalCovers
#print axioms formula_of_checks
#print axioms sharp_of_escape
#print axioms Formula.base
#print axioms Formula.local_min
#print axioms Formula.unchanged_iff
EOF
for n in {79..84}; do
    echo "#print axioms verified$n" >> Audit.lean
    echo "#print axioms formula$n" >> Audit.lean
    echo "#print axioms sharp$n" >> Audit.lean
done
lean -j1 -DwarningAsError=true Audit.lean | tee audit.txt
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' audit.txt)" -eq 23
leanchecker -v "${modules[@]}"
