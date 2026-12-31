#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_cycle_moves.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(WildFourDefs WildExchangeBudget WildExchangePositions WildTwoExchanges WildExchangeCuts
         WildCircle WildCircleAffine WildColumnLayout WildColumnExample WildComplete
         WildThreeDefs WildThreePartition WildColourCuts WildThreeLower WildExchangeLift
         WildExchangeSharp WildRepairLabels WildRepairIncidence WildRepairBounds WildRepairSquares
         WildRepairWitness WildCycleMoves WildCycleBuild WildCycleObstruction WildCyclePlans
         WildCycleTight WildCyclePairs WildCycleGap WildCycleExclude)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -DElab.async=false -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildCycleExclude
open Finset WildFour WildExchange
variable {V C : Type*} [Fintype C]

open Cyclic Cycles

example (F : Factorization Point C) (h : Fits F) (n : Fintype.card C = 33) :
    7 ≤ (bad F initial).card ∧
    2 ≤ (bad F (change initial s)).card ∧
    5 ≤ (bad F (change initial t)).card ∧
    ¬ Double.immediate F initial ∧ Double.separated s t ∧
    bad F (change (change initial s) t) = ∅ ∧
    change (change initial s) t = change (change initial t) s ∧
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (some x) (some y)) 22 := by
  obtain ⟨a,b,c⟩ := failures F h
  exact ⟨a,b,c,no_single F h,apart,wins F h,orders,sharp F h n⟩

example : Function.Injective Build.mate ∧ Fintype.card Build.Plan = 2^75 * 6^5 ∧
    ∀ g : Build.Plan, Fits (Build.palette g) :=
  ⟨Build.distinct,Build.number,Build.fits⟩

example (e : Point ≃ Point) : ¬ ∀ c : Port, ∃ r j t,
    (fun x => e.symm ((Build.palette Build.both).mate c (e x))) = Pairs.partner r j t :=
  Obstruction.excluded e
LEAN

for module in "${modules[@]}"; do
    awk '
        /^namespace / { depth++; ns[depth]=ns[depth-1] $2 "." }
        /^end( |$)/ { depth-- }
        /^(theorem|lemma) / { print "#print axioms " ns[depth] $2 }
    ' "$module.lean" >> Audit.lean
done
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 143
lean -DElab.async=false -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
axiom='(propext|Classical\.choice|Quot\.sound)'
allowed="does not depend on any axioms$|depends on axioms: \[$axiom(, $axiom)*\]$"
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
leanchecker -v "${modules[@]}"
