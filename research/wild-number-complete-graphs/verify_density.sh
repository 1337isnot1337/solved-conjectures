#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_density.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(WildFourDefs WildExchangeBudget WildExchangePositions WildTwoExchanges WildRepairLabels
         WildRepairIncidence WildRepairBounds WildRepairSquares WildRepairWitness WildRepairSupply
         WildRepairDistance WildDensityCount WildDensityShape WildDensityStates WildDensitySlots
         WildDensityArrows WildDensityPressure WildDensityStart WildDensityPlant WildDensityExit
         WildDensityNames WildDensityRoot WildDensityPairs WildDensityFinish WildExchangeCuts
         WildCircle WildCircleAffine WildColumnLayout WildDensityShifts WildDensitySelect
         WildSectorFlags WildSectorShape WildSectorInvolution WildDensityFamily)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -DElab.async=false -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildDensityFinish
import WildDensityFamily
open Finset WildFour WildExchange
variable {V C : Type*} [Fintype C]

open WildExchange.Double WildExchange.Double.Density
open scoped Classical

example (F : Factorization V C) (P : Layout V) (Z : Finset (Layout V))
    (w : ∀ Q ∈ Z, Q none = P none ∧ bad F Q = ∅) :
    ∃ L : Finset (Layout V), partitionCount Z ≤ 440 * partitionCount L ∧
      ∀ Q ∈ L, distance_two F P Q ∧ guarded F Q univ := many_starts F P Z w

variable [Fintype V]

example (F : Factorization V C) (P : Layout V) :
    partitionCount (winning F P) ≤ 440 * partitionCount (distant F P) :=
  partitions F P

example (F : Factorization V C) (P : Layout V) {j : ℕ} (lo : 1 ≤ j) (up : j ≤ 3)
    (cap : ∀ U : Finset V, P none ∈ U → U.card = 4 → (F.doubles U).card ≤ j) :
    9 * partitionCount (winning F P) ≤
      j*j*(56+128*j) * partitionCount (distant F P) :=
  bounded F P lo up cap

example (a b : ℕ) (wins : 51849745920 ≤ a) (transfer : a ≤ 440*b) : 117840332 ≤ b := by omega

example (a b : ℕ) (wins : 10338026591681 ≤ a) (transfer : a ≤ 440*b) : 23495514982 ≤ b := by omega

example (a b : ℕ) (wins : 120982740480000 ≤ a) (transfer : a ≤ 440*b) : 274960773819 ≤ b := by omega

example (a b : ℕ) (wins : 16000000000000 ≤ a) (transfer : a ≤ 440*b) : 36363636364 ≤ b := by omega

example (a b : ℕ) (wins : 58000000000000 ≤ a) (transfer : a ≤ 440*b) : 131818181819 ≤ b := by omega

example (F : Factorization V C) (P : Layout V)
    (test : ∀ c d, F.mate c (F.mate d (P none)) = F.mate d (F.mate c (P none)) → c = d) :
    9 * partitionCount (winning F P) ≤ 184 * partitionCount (distant F P) :=
  without_squares F P test

example (a b : ℕ) (wins : 120982740480000 ≤ a) (h : 9*a ≤ 184*b) : 5917634045218 ≤ b :=
  by omega

open WildExchange.Double.Density.Shifts Cyclic

example (F : Factorization Point C) (h : Shifts.allowed F) :
    9 * partitionCount (winning F (Equiv.refl Point)) ≤
      184 * partitionCount (distant F (Equiv.refl Point)) :=
  without_squares F _ (Shifts.square_free F h)

example : Fintype.card Shifts.Plan = 41616 ∧ Function.Injective Shifts.mate ∧
    ∀ s, Shifts.allowed (Shifts.palette s) :=
  ⟨Shifts.count,Shifts.distinct,Shifts.admitted⟩

example {p q : Shifts.Plan} (r : Equiv.Perm Port)
    (e : ∀ c, (Shifts.palette p).mate c = (Shifts.palette q).mate (r c)) : p = q :=
  Shifts.recover_plan r e
LEAN

for module in "${modules[@]}"; do
    awk '
        /^namespace / { depth++; ns[depth]=ns[depth-1] $2 "." }
        /^end( |$)/ { depth-- }
        /^(theorem|lemma) / { print "#print axioms " ns[depth] $2 }
    ' "$module.lean" >> Audit.lean
done
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 192
lean -DElab.async=false -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
axiom='(propext|Classical\.choice|Quot\.sound)'
allowed="does not depend on any axioms$|depends on axioms: \[$axiom(, $axiom)*\]$"
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
leanchecker -v "${modules[@]}"
