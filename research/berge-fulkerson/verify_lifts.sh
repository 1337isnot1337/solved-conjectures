#!/usr/bin/env bash
# Run with lake env from lean/. This research proof uses one module from main.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
revision=3936c8bb676af3bcd0d8f643068239ce7bf85915
source_file=lean/Conjectures/BergeFulkersonForest.lean
if ! git -C "$here" cat-file -e "$revision:$source_file" 2>/dev/null; then
    echo "Fetch commit $revision from 1337isnot1337/solved-conjectures first." >&2
    exit 1
fi

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/Conjectures"
git -C "$here" show "$revision:$source_file" > "$work/Conjectures/BergeFulkersonForest.lean"
cp "$here/BergeLifts.lean" "$work/"
cd "$work"
export LEAN_PATH="$PWD:$LEAN_PATH"

lean -j2 -DwarningAsError=true -o Conjectures/BergeFulkersonForest.olean Conjectures/BergeFulkersonForest.lean
lean -j2 -DwarningAsError=true -o BergeLifts.olean BergeLifts.lean

names=(
    mem_labels
    assign_projects
    assign_injective
    range_assign
    count_assignments
    assign_matching
    count_lifts
    cover_iff_six
)
echo 'import BergeLifts' > Audit.lean
for name in "${names[@]}"; do
    echo "#print axioms BergeFulkersonForest.$name" >> Audit.lean
done
lean -j2 -DwarningAsError=true Audit.lean | tee audit.txt
for name in "${names[@]}"; do
    grep -Fxq "'BergeFulkersonForest.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.txt
done
leanchecker -v Conjectures.BergeFulkersonForest BergeLifts
