#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_three_exceptions.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(WildFourDefs WildThreeDefs WildTeamsCost WildThirdCost WildThirdPlacement
         WildThirdData WildThirdPlans WildThirdExcess WildTeamsProfiles WildTeamsExcess
         WildExchangeBudget WildExchangePositions WildTwoExchanges WildExchangeMass WildExchangeChoices
         WildExchangeScore WildTeamsFees WildThirdRegular WildThirdFees WildThirdChoice
         WildExchangeCuts WildCircle WildCircleAffine WildCircleData WildComplete
         WildThreePartition WildColourCuts WildThreeLower WildExchangeLift WildExchangeSharp
         WildCircleWin WildCircleMix WildCircleMoves WildCirclePaths WildExchangeForce
         WildTeamsSwaps WildTeamsAverage WildTeamsRepairs WildTeamsThirtyOne WildTeamsOrbits
         WildThirdAverage WildThirdTotal WildThirdEntries WildThirdJoint WildRepairLabels
         WildRepairIncidence WildRepairBounds WildRepairSquares WildRepairWitness WildRepairSupply
         WildRepairDistance WildThirdThirty)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -DElab.async=false -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildThirdThirty
open Finset WildFour WildExchange
variable {V C : Type*} [Fintype C]

open WildExchange.Cyclic WildExchange.Teams WildExchange.Teams.Third

example : winsBound .joint = 16000000000000 ∧ winsBound .split = 16000000000000 ∧
    winsBound .five = 58000000000000 := by decide

variable {S : Type*} (F : Factorization Point C)
    {mode : Mode} (H : Fin (choices mode) → Finset S)
    (key : (Point → Point → Prop) → Fin (choices mode) × S)

open scoped Classical in
example (w : Schedule mode)
    (A : ∀ i, Fillings F (H i) key i mode (w.plan i))
    (nc : Fintype.card C = 33) :
    (∃ Z : Finset Line, winsBound mode ≤ (Z.image together).card ∧
      ∀ P ∈ Z, P none = none ∧ bad F P = ∅ ∧
        ∃ L : Finset Line, 100 ≤ (L.image Double.together).card ∧
          ∀ Q ∈ L, Double.square F P Q) ∧
    (∃ L : Finset Line, 100 ≤ (L.image Double.together).card ∧
      ∀ Q ∈ L, Q none = none ∧ bad F Q ≠ ∅ ∧ ¬ Double.immediate F Q ∧
        ∃ s t, Double.separated s t ∧ bad F (change (change Q s) t) = ∅ ∧
          change (change Q s) t = change (change Q t) s) ∧
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (some x) (some y)) 22 := thirty F H key w A nc
LEAN

for module in "${modules[@]}"; do
    awk '
        /^namespace / { depth++; ns[depth]=ns[depth-1] $2 "." }
        /^end( |$)/ { depth-- }
        /^(theorem|lemma) / { print "#print axioms " ns[depth] $2 }
    ' "$module.lean" >> Audit.lean
done
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 207
lean -DElab.async=false -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
axiom='(propext|Classical\.choice|Quot\.sound)'
allowed="does not depend on any axioms$|depends on axioms: \[$axiom(, $axiom)*\]$"
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
leanchecker -v "${modules[@]}"
