#!/usr/bin/env bash
# Run with lake env from lean/. This research proof uses one module from main.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
revision=3936c8bb676af3bcd0d8f643068239ce7bf85915
source_file=lean/Conjectures/RotaFlagBlockTilings.lean
if ! git -C "$here" cat-file -e "$revision:$source_file" 2>/dev/null; then
    echo "Fetch commit $revision from 1337isnot1337/solved-conjectures first." >&2
    exit 1
fi

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/Conjectures"
git -C "$here" show "$revision:$source_file" > "$work/Conjectures/RotaFlagBlockTilings.lean"
cp "$here/RotaAdapted.lean" "$work/"
cd "$work"
export LEAN_PATH="$PWD:$LEAN_PATH"

lean -j2 -DwarningAsError=true -o Conjectures/RotaFlagBlockTilings.olean Conjectures/RotaFlagBlockTilings.lean
lean -j2 -DwarningAsError=true -o RotaAdapted.olean RotaAdapted.lean

names=(
    adapted_quotient
    index_adapted_layer
    adapted_flag_transfer
)
echo 'import RotaAdapted' > Audit.lean
for name in "${names[@]}"; do
    echo "#print axioms RotaFlagBlockTilings.$name" >> Audit.lean
done
lean -j2 -DwarningAsError=true Audit.lean | tee audit.txt
for name in "${names[@]}"; do
    grep -Fxq "'RotaFlagBlockTilings.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.txt
done
leanchecker -v Conjectures.RotaFlagBlockTilings RotaAdapted
