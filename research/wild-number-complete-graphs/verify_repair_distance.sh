#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_repair_distance.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(WildFourDefs WildExchangeBudget WildExchangePositions WildTwoExchanges
         WildRepairLabels WildRepairIncidence WildRepairBounds
         WildRepairSquares WildRepairWitness WildRepairSupply WildRepairDistance)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -DElab.async=false -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildRepairDistance
open Finset WildFour WildExchange
variable {V C : Type*} [Fintype C]

open scoped Classical in
open WildExchange.Double in
example (G : Factorization V C) (P : Layout V) (ok : bad G P = ∅) :
    ∃ L : Finset (Layout V), 100 ≤ (L.image together).card ∧
      ∀ Q ∈ L, square G P Q := one_hundred G P ok

open scoped Classical in
open WildExchange.Double in
example (G : Factorization V C) (P : Layout V) (ok : bad G P = ∅) :
    ∃ L : Finset (Layout V), 100 ≤ (L.image together).card ∧
      ∀ Q ∈ L, (Q none = P none ∧ bad G Q ≠ ∅ ∧
        (¬ ∃ s, bad G (change Q s) = ∅) ∧
        ∃ s t : Move, separated s t ∧
          bad G (change (change Q s) t) = ∅ ∧
          change (change Q s) t = change (change Q t) s) ∧
        guarded G Q univ := at_distance_two G P ok
LEAN

for module in "${modules[@]}"; do
    awk '
        /^namespace / { depth++; ns[depth]=ns[depth-1] $2 "." }
        /^end( |$)/ { depth-- }
        /^(theorem|lemma) / { print "#print axioms " ns[depth] $2 }
    ' "$module.lean" >> Audit.lean
done
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 100
lean -DElab.async=false -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
axiom='(propext|Classical\.choice|Quot\.sound)'
allowed="does not depend on any axioms$|depends on axioms: \[$axiom(, $axiom)*\]$"
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
leanchecker -v "${modules[@]}"
