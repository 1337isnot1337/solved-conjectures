#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_six_cycles.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(WildFourDefs WildExchangeBudget WildExchangePositions WildTwoExchanges
         WildComplete WildThreeDefs WildThreePartition WildColourCuts WildThreeLower
         WildExchangeLift WildExchangeSharp WildExchangeCuts
         WildPrismLayout WildPrismChecks WildPrismRepairs
         WildSixLayout WildSixChecks WildSixRepairs)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -DElab.async=false -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildSixRepairs
open Finset WildFour WildExchange
variable {V C : Type*} [Fintype C]

open Prisms (Vertex names)
open SixCycles

example (F : Factorization Vertex C) (h : ∀ c, allowed (F.mate c)) (m : Move) :
    bad F (change start m) ≠ ∅ := no_shortcut F h m

example (F : Factorization Vertex C) (h : ∀ c, allowed (F.mate c)) :
    bad F (change (change start s) t) = ∅ ∧
      change (change start s) t = change (change start t) s :=
  ⟨success F h,orders.1⟩

example (F : Factorization Vertex C) (h : ∀ c, allowed (F.mate c)) (n : Fintype.card C = 33) :
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (names (some x)) (names (some y))) 22 := sharp F h n
LEAN

for module in "${modules[@]}"; do
    awk '
        /^namespace / { depth++; ns[depth]=ns[depth-1] $2 "." }
        /^end( |$)/ { depth-- }
        /^(theorem|lemma) / { print "#print axioms " ns[depth] $2 }
    ' "$module.lean" >> Audit.lean
done
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 71
lean -DElab.async=false -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
axiom='(propext|Classical\.choice|Quot\.sound)'
allowed="does not depend on any axioms$|depends on axioms: \[$axiom(, $axiom)*\]$"
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
leanchecker -v "${modules[@]}"
