#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_sectors.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(WildFourDefs WildExchangeBudget WildExchangePositions WildTwoExchanges WildExchangeCuts
         WildCircle WildCircleAffine WildColumnLayout WildSectorFlags WildSectorShape
         WildSectorBits WildSectorList WildSectorData5 WildSectorData10 WildSectorData15
         WildSectorData20 WildSectorData25 WildSectorData30 WildSectorSearch WildSectorBasis
         WildSectorOrigins WildColumnAffine WildColumnFlip WildSectorChange WildSectorCatalogue
         WildSectorCover9 WildSectorCover19 WildSectorCover29 WildSectorCover39 WildSectorCover45
         WildSectorCover50 WildSectorRows WildSectorReindex WildSectorInvolution WildSectorFamily
         WildSectorRecover WildSectorRequired WildRepairLabels WildRepairIncidence WildRepairBounds
         WildRepairSquares WildRepairWitness WildRepairSupply WildRepairDistance WildComplete
         WildThreeDefs WildThreePartition WildColourCuts WildThreeLower WildExchangeLift
         WildExchangeSharp WildSectorFinish)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -DElab.async=false -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildSectorFinish
open Finset WildFour WildExchange
variable {V C : Type*} [Fintype C]

open Cyclic Sectors Sectors.Rows

example (F : Factorization Point C) (n : Fintype.card C = 33)
    (v : Block → Pairs.Vector3) (ok : ∀ p, ∃ i f, F.mate p = column (v i) f) :
    Conclusion F :=
  eleven F n v ok

example (b c : Row) (h : Compatible b c) (g : Plan) :
    Conclusion (palette h g) :=
  every_plan h g

example (b c : Row) :
    Function.Injective (Sectors.Rows.mate b c) ∧ Fintype.card Plan = 6^55 :=
  ⟨Sectors.Rows.distinct, Sectors.Rows.count⟩

example : Fintype.card Active = (6^5-1)^11 := active_count

example (b c u v : Row) (g : Active) (k : Plan)
    (h : ∀ p, ∃ q, Sectors.Rows.mate b c (active g) p = Sectors.Rows.mate u v k q) :
    b = u ∧ c = v :=
  recover_rows g k h
LEAN

for module in "${modules[@]}"; do
    awk '
        /^namespace / { depth++; ns[depth]=ns[depth-1] $2 "." }
        /^end( |$)/ { depth-- }
        /^(theorem|lemma) / { print "#print axioms " ns[depth] $2 }
    ' "$module.lean" >> Audit.lean
done
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 255
lean -DElab.async=false -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
axiom='(propext|Classical\.choice|Quot\.sound)'
allowed="does not depend on any axioms$|depends on axioms: \[$axiom(, $axiom)*\]$"
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
leanchecker -v "${modules[@]}"
