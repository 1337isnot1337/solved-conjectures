#!/usr/bin/env bash
# Run under lake env from lean/. Keep the research tree and its build untouched.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
revision=771568fb6027580e55cb890dc08eb4b76682cced
source_file=lean/Conjectures/EFXAdditiveGoods.lean
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/Conjectures"
if ! git -C "$here" cat-file -e "$revision:$source_file" 2>/dev/null; then
    echo "Fetch commit $revision from 1337isnot1337/solved-conjectures first." >&2
    exit 1
fi
git -C "$here" show "$revision:$source_file" > "$work/Conjectures/EFXAdditiveGoods.lean"
cp "$here/ThreeTypeFloor.lean" "$work/"
cd "$work"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j2 -DwarningAsError=true -o Conjectures/EFXAdditiveGoods.olean Conjectures/EFXAdditiveGoods.lean
lean -j2 -DwarningAsError=true -o ThreeTypeFloor.olean ThreeTypeFloor.lean
leanchecker -v Conjectures.EFXAdditiveGoods ThreeTypeFloor
