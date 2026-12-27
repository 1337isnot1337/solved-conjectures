#!/usr/bin/env bash
# Run with lake env from lean/. Build only the research proof modules.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
export LEAN_NUM_THREADS=1

modules=(WildExtensions WildGrowth WildCount WildCuts WildAvoid WildPair WildCompletion WildTraps WildPivot42
         WildProfile WildRegroup42 WildRegroup43 WildRegroup44 WildRegroup46 WildStructure WildStructureCount WildRegroup Wild43)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -s64000 -j1 -M4300 -DwarningAsError=true -o "$module.olean" "$module.lean"
    echo "import $module" >> Audit.lean
done

# Each module uses one namespace and top-level theorem declarations.
for module in "${modules[@]}"; do
    awk -v m="$module" '/^theorem / { print "#print axioms " m "." $2 }' "$module.lean" >> Audit.lean
done
lean -j1 -DwarningAsError=true Audit.lean | tee audit.txt
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 150
test "$(grep -Ec "does not depend on any axioms$|depends on axioms: \\[propext(, Classical.choice, Quot.sound|, Quot.sound)?\\]$" audit.txt)" -eq 150
leanchecker -v "${modules[@]}"
