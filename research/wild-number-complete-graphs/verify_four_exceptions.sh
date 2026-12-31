#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_four_exceptions.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(WildFourDefs WildThreeDefs WildTeamsCost WildFourthComponents WildFourthStore
         WildFourthCheck0 WildFourthCheck1 WildFourthCheck2 WildFourthCheck3 WildFourthCheck4
         WildFourthCheck5 WildFourthCheck6 WildFourthCheck7 WildFourthVerified WildFourthSeed
         WildFourthMarks WildThirdCost WildThirdPlacement WildFourthPair WildExchangeBudget
         WildExchangePositions WildTwoExchanges WildExchangeCuts WildCircle WildCircleAffine
         WildCircleData WildComplete WildThreePartition WildColourCuts WildThreeLower
         WildExchangeLift WildExchangeSharp WildCircleWin WildCircleMix WildCircleMoves
         WildCirclePaths WildExchangeForce WildTeamsSwaps WildTeamsProfiles WildTeamsExcess
         WildExchangeMass WildExchangeChoices WildExchangeScore WildTeamsFees WildTeamsAverage
         WildTeamsRepairs WildTeamsThirtyOne WildTeamsOrbits WildFourthMass WildFourthGrid
         WildFourthPrices WildFourthCaps WildFourthTwo WildRepairLabels WildRepairIncidence
         WildRepairBounds WildRepairSquares WildRepairWitness WildRepairSupply WildRepairDistance
         WildFourthRepair WildFourthFinish)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -DElab.async=false -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildFourthFinish
open Finset WildFour WildExchange
variable {V C : Type*} [Fintype C]

open Cyclic Teams Teams.Fourth

example (k : ℕ) : Fourth.fast k = Fourth.evaluate k := Fourth.fast_eq k

example (F : Factorization Point C) (nc : Fintype.card C = 33)
    (p : PairPlan) (v : p.Usable) (U V : Finset Seeds.Pair)
    (D : Finset (Seeds.Pair × Seeds.Pair))
    (x : U.card ≤ 33-2*(p.c.val+1)) (y : V.card ≤ 33-2*(p.d.val+1))
    (h : Seeds.Sparse V) (f : D.card ≤ 660)
    (data : ∀ G ⊆ Seeds.pool U V \ D, G.card = Fourth.count p.big →
      ∃ a : Fourth.Data F G, ∀ i, Nonempty (Distribution G (exactFees (p.task i)) (a.score 0 i))) :
    Fourth.Conclusion F 23926119 :=
  two_teams nc p v U V D x y h f data

example (F : Factorization Point C) (nc : Fintype.card C = 33)
    (G : Finset V) (a : Fourth.Data F G) (t : Sheet) (u : ∀ i, Grid.Use G (a.score t i))
    (c : 120000 + G.card*debit t + (∑ i, Grid.bound (u i).table G.card) ≤
      G.card * (unitCost + 33*shift)) :
    Fourth.Conclusion F 120000 :=
  three_teams nc a t u c

example : Fourth.minimum 23926119 = 10338026591681 ∧ Fourth.minimum 120000 = 51849745920 :=
  ⟨large_block,small_block⟩
LEAN

for module in "${modules[@]}"; do
    awk '
        /^namespace / { depth++; ns[depth]=ns[depth-1] $2 "." }
        /^end( |$)/ { depth-- }
        /^(theorem|lemma) / { print "#print axioms " ns[depth] $2 }
    ' "$module.lean" >> Audit.lean
done
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 222
lean -DElab.async=false -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
axiom='(propext|Classical\.choice|Quot\.sound)'
allowed="does not depend on any axioms$|depends on axioms: \[$axiom(, $axiom)*\]$"
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
# Replay the large numerical modules in separate processes.
shared=()
batch=()
for module in "${modules[@]}"; do
    case $module in
        WildFourthCheck*|WildFourthCaps) batch+=("$module") ;;
        *) shared+=("$module") ;;
    esac
done
leanchecker -v "${shared[@]}"
for module in "${batch[@]}"; do
    leanchecker -v "$module"
done
