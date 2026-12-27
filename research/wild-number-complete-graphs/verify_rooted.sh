#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_rooted.sh
# This includes the correspondence between factorization extensions and the mask tables.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
export LEAN_NUM_THREADS=1

base=(WildFourDefs WildFourMass WildFourBase WildFourLink WildFourBlocks
      WildFourDeficit WildFourRainbow WildStructureCount WildExtensions)
modules=(WildRootDefs WildRootBasic WildRootLocal WildRootMoments WildRootOmissions
         WildRootPairs WildRootLinks WildRootCentreCount WildRootCentreFaces
         WildRootCentrePair WildRootCentres WildRootCycle WildRootLeaves WildRootCharge
         WildRootOutside WildRootFull WildRootSubcubic WildRootSums WildRootCount
         WildRootFees WildRootSurplus WildRootStarts
         WildTransferDefs WildTransferStride WildTransferColumns WildTransferTally
         WildTransferLocal WildTransferOrbit WildTransferBits WildTransferAction
         WildTransferOld WildTransferAssign WildTransferSplit WildTransferCapacity
         WildTransferFee WildTransferRows WildTransferBounds WildTransfer)
lean --version | grep -F 'version 4.35.0,'
for module in "${base[@]}" "${modules[@]}"; do
    cp "$here/$module.lean" .
    options=(-M2100)
    if [[ $module == WildExtensions ]]; then
        # Match the limits for the kernel mask evaluations in verify_extensions.sh.
        options=(-s64000 -M4300)
    fi
    lean -j1 "${options[@]}" -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildTransfer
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

include nv

example (U : Finset V) (size : U.card = 6) (root : z ∈ U)
    (nt : F.NoTriple U) (few : (F.doubles U).card ≤ 2) :
    surplus F z U ≤
      ∑ x ∈ univ \ U, if insert x U ∈ qualifying F z then fee F z (insert x U) x else 0 :=
  productive_transfer F z nv U size root nt few

example : 16 ≤ (starts F z).card := sixteen_starts F z nv

example :
    ∃ S : Finset (Finset V), 16 ≤ S.card ∧ ∀ U ∈ S, U.card = 6 ∧ z ∉ U ∧
      F.NoTriple (insert z U) ∧
      ∃ A B : Finset V, A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧ U = A ∪ B ∧
        (F.doubles (insert z A)).card = 0 ∧ (F.doubles (insert z B)).card = 0 ∧
        36 + ((F.doubles (insert z U)).filter fun c => z ∈ F.ends (insert z U) c).card +
          3 * ((F.doubles (insert z U)).filter fun c =>
            ((F.ends (insert z U) c) ∩ A).card = 2 ∧
            ((F.ends (insert z U) c) ∩ B).card = 2).card ≤ 46 :=
  sixteen_splits F z nv

#print GoodSplit
#print qualifying
#print starts
#print surplus
#print Nested
#print fee
LEAN

# Each module has a single namespace and top-level theorem declarations.
for module in "${modules[@]}"; do
    awk '
        /^namespace WildFour\./ {ns=$2}
        /^theorem / {print "#print axioms " ns "." $2}
    ' \
        "$module.lean" >> Audit.lean
done
expected=97
test "$(grep -c '^#print axioms ' Audit.lean)" -eq "$expected"
lean -j1 -M2100 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical\.choice, )?Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq "$expected"
leanchecker -v "${base[@]}" "${modules[@]}"
