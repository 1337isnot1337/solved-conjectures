#!/usr/bin/env bash
# Run under lake env from lean/. Keep the research tree and its build untouched.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
revision=771568fb6027580e55cb890dc08eb4b76682cced
source_file=integrations/prove2me/Definitions/Def_Prove2MeTriangleFreeCut.lean
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/Definitions"
if ! git -C "$here" cat-file -e "$revision:$source_file" 2>/dev/null; then
    echo "Fetch commit $revision from 1337isnot1337/solved-conjectures first." >&2
    exit 1
fi
git -C "$here" show "$revision:$source_file" |
    sed '1s/^import Mathlib$/import Mathlib.Combinatorics.SimpleGraph.Basic\nimport Mathlib.Data.Fintype.Prod/' > "$work/Definitions/Def_Prove2MeTriangleFreeCut.lean"
cp "$here/PentagonCut.lean" "$here/PentagonEquality.lean" "$work/"
cd "$work"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j2 -DwarningAsError=true -o Definitions/Def_Prove2MeTriangleFreeCut.olean Definitions/Def_Prove2MeTriangleFreeCut.lean
lean -j2 -DwarningAsError=true -o PentagonCut.olean PentagonCut.lean
lean -j2 -DwarningAsError=true -o PentagonEquality.olean PentagonEquality.lean
leanchecker -v Definitions.Def_Prove2MeTriangleFreeCut PentagonCut PentagonEquality
