#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_root_hexagons.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(WildFourDefs WildFourLink WildFourBlocks WildFourDeficit WildFourRainbow WildFourMass
         WildRootDefs WildRootBasic WildSupport WildSupportSquares WildTightGraph WildTightSquares
         WildTightSets WildTightHex WildTightBraid WildTightLocal WildTightInteraction
         WildTightImage WildTightPartition WildTightParity WildTightCore WildTightTriple
         WildTightTen WildTightFinish WildFourBase WildFiveCollision WildNearLoad WildNearCentral
         WildNearCutoffs WildNearReserve WildNearTriangle WildNearGraph WildRootBook
         WildRootHexagons WildRootHexagonExample)
for m in "${modules[@]}"; do
    cp "$here/$m.lean" .
    echo "Checking $m"
    lean -DElab.async=false -j1 -M5000 -DwarningAsError=true -o "$m.olean" "$m.lean"
done

cat > Check.lean <<'LEAN'
import WildRootHexagonExample

open Finset WildFour WildFour.Factorization.Rooted.Design
open WildFour.Factorization.Rooted.Design.Tight.Near

example {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (F : Factorization V C) (nv : Fintype.card V = 34) (z : V) :
    (((univ : Finset C).powersetCard 2).filter
      (fun P => (pieces F P).card = 7 ∧ P ∉ squares F z)).card ≤ 272 :=
  exceptional_bound F nv z

example {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (F : Factorization V C) (nv : Fintype.card V = 34) (z : V)
    (h : 471 ≤ (blocks F z).card) :
    (Tight.edges (tight F) univ).card ≤ 357 ∧ allSquares F ≤ 3525 := by
  have := support_tradeoff F nv z
  omega

#print axioms WildFour.RootBook.bound
#print axioms WildFour.Factorization.Rooted.Design.Tight.Near.square_roots
#print axioms WildFour.Factorization.Rooted.Design.Tight.Near.special_edge
#print axioms WildFour.Factorization.Rooted.Design.Tight.Near.exceptional_book
#print axioms WildFour.Factorization.Rooted.Design.Tight.Near.common_bound
#print axioms WildFour.Factorization.Rooted.Design.Tight.Near.exceptional_bound
#print axioms WildFour.Factorization.Rooted.Design.Tight.Near.support_tradeoff
#print axioms WildFour.RootHexagonExample.sharp
#print axioms WildFour.RootHexagonExample.full_support
LEAN
lean -DElab.async=false -j1 -M5000 -DwarningAsError=true Check.lean | tee check.txt
# The printer can wrap a long declaration's axiom list across lines.
awk '/^ / { line = line $0; next } { if (NR>1) print line; line = $0 } END { print line }' check.txt > audit-lines.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, Classical\.choice)?(, Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit-lines.txt)" -eq 9
test "$(grep -c '^#print axioms ' Check.lean)" -eq 9
diff -u <(sed -n 's/^#print axioms //p' Check.lean) <(cut -d "'" -f2 audit-lines.txt)
leanchecker -v "${modules[@]}"
