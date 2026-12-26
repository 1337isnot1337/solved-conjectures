#!/usr/bin/env bash
# Optional executable cross-check. Run with lake env from lean/.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
export LEAN_NUM_THREADS=1
cp "$here"/WildPair{,Replay}.lean .

c++ -std=c++17 -O3 "$here/exchanges.cpp" -o exchanges
./exchanges --tables > pairs.bin
lean -j1 -M3400 -DwarningAsError=true -o WildPair.olean -c WildPair.c WildPair.lean
lean -j1 -M3400 -DwarningAsError=true -c WildPairReplay.c WildPairReplay.lean
leanc -O3 WildPair.c WildPairReplay.c -o replay
./replay pairs.bin
