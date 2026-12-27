#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_rooted.sh
# The start count assumes the local transfer inequality for productive cores.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
export LEAN_NUM_THREADS=1

base=(WildFourDefs WildFourMass WildFourBase WildFourLink WildFourBlocks
      WildFourDeficit WildFourRainbow WildStructureCount)
modules=(WildRootDefs WildRootBasic WildRootLocal WildRootMoments WildRootOmissions
         WildRootPairs WildRootLinks WildRootCentreCount WildRootCentreFaces
         WildRootCentrePair WildRootCentres WildRootCycle WildRootLeaves WildRootCharge
         WildRootOutside WildRootFull WildRootSubcubic WildRootSums WildRootCount
         WildRootFees WildRootSurplus WildRootStarts)
lean --version | grep -F 'version 4.35.0,'
for module in "${base[@]}" "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M2100 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildRootStarts
open Finset WildFour WildFour.Factorization.Rooted

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) (z : V) (nv : Fintype.card V = 16)

include nv in
example : 71 ≤ ((F.rainbowFives univ).filter fun W => z ∈ W).card :=
  rainbow_through F z nv

example {W : Finset V} (rain : W ∈ F.rainbowFives univ) :
    (∑ x ∈ univ \ W, (F.doubles (insert x W)).card) = 30 :=
  extension_total F rain

include nv in
example : 3 * ((F.rainbowFives univ).filter fun W => z ∈ W).card ≤
    ∑ U ∈ (univ : Finset V).powersetCard 6, surplus F z U :=
  surplus_total F z nv

omit [Fintype V] in
example {T : Finset V} (nc : Fintype.card C = 15) (size : T.card = 7)
    (root : z ∈ T) (nt : F.NoTriple T) :
    (∑ x ∈ T.erase z, fee F z T x) ≤ 14 := fee_cap F z nc size root nt

include nv in
example (transfer : ∀ U : Finset V, U.card = 6 → z ∈ U → F.NoTriple U →
    (F.doubles U).card ≤ 2 → surplus F z U ≤
      ∑ x ∈ univ \ U, if insert x U ∈ qualifying F z then fee F z (insert x U) x else 0) :
    16 ≤ (starts F z).card := starts_of_transfer F z nv transfer

#print GoodSplit
#print qualifying
#print starts
#print surplus
#print Nested
#print fee
LEAN

# Each new module uses the same namespace for its top-level theorems.
for module in "${modules[@]}"; do
    awk '/^theorem / {print "#print axioms WildFour.Factorization.Rooted." $2}' \
        "$module.lean" >> Audit.lean
done
expected=48
test "$(grep -c '^#print axioms ' Audit.lean)" -eq "$expected"
lean -j1 -M2100 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical\.choice, )?Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq "$expected"
leanchecker -v "${base[@]}" "${modules[@]}"
