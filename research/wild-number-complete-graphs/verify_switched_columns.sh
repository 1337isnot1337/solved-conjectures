#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_switched_columns.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(WildFourDefs WildExchangeBudget WildExchangePositions WildTwoExchanges WildExchangeCuts
         WildCircle WildCircleAffine WildColumnLayout WildColumnAffine WildColumnFlip
         WildColumnDistinct WildColumnTable WildColumnChoose WildColumnForward WildColumnBackward
         WildColumnPlain WildColumnExample WildComplete WildThreeDefs WildThreePartition
         WildColourCuts WildThreeLower WildExchangeLift WildExchangeSharp WildRepairLabels
         WildRepairIncidence WildRepairBounds WildRepairSquares WildRepairWitness WildRepairSupply
         WildRepairDistance WildColumnWins)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -DElab.async=false -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildColumnWins
open Finset WildFour WildExchange
variable {V C : Type*} [Fintype C]

open Cyclic Pairs

open scoped Classical in
example (F : Factorization Point C) (nc : Fintype.card C = 33) (ok : covered F) :
    (∃ Z : Finset Line, 1188 ≤ (Z.image Double.together).card ∧
      ∀ P ∈ Z, P none = none ∧ bad F P = ∅ ∧
        ∃ L : Finset Line, 100 ≤ (L.image Double.together).card ∧
          ∀ Q ∈ L, Double.square F P Q) ∧
    (∃ L : Finset Line, 100 ≤ (L.image Double.together).card ∧
      ∀ Q ∈ L, Q none = none ∧ bad F Q ≠ ∅ ∧ ¬ Double.immediate F Q ∧
        ∃ u v, Double.separated u v ∧ bad F (change (change Q u) v) = ∅ ∧
          change (change Q u) v = change (change Q v) u) ∧
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (some x) (some y)) 22 :=
  Pairs.finish F nc ok

example : HasWildNumber Sample.palette.colour 22 ∧
    HasWildNumber (fun x y => Sample.palette.colour (some x) (some y)) 22 :=
  (Pairs.finish Sample.palette (by simp [Port,Block]) sample_covered).2.2
LEAN

for module in "${modules[@]}"; do
    awk '
        /^namespace / { depth++; ns[depth]=ns[depth-1] $2 "." }
        /^end( |$)/ { depth-- }
        /^(theorem|lemma) / { print "#print axioms " ns[depth] $2 }
    ' "$module.lean" >> Audit.lean
done
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 159
lean -DElab.async=false -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
axiom='(propext|Classical\.choice|Quot\.sound)'
allowed="does not depend on any axioms$|depends on axioms: \[$axiom(, $axiom)*\]$"
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
leanchecker -v "${modules[@]}"
