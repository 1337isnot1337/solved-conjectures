#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_support.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(WildFourDefs WildFourMass WildFourBase WildFourLink WildFourBlocks
         WildFourDeficit WildFourRainbow WildRootDefs WildRootBasic WildSupport
         WildSupportSquares WildSupportMoments WildSupportDegree WildSupportFlags WildSupportSteiner
         WildTightGraph WildTightSquares WildTightSets WildTightTen WildTightHex
         WildTightBraid WildTightLocal WildTightInteraction WildTightImage WildTightPartition
         WildTightParity WildTightCore WildTightTriple WildTightFinish WildFiveCollision
         WildRedrawEdges WildRedrawLoss WildRedrawMixed WildRedrawSquares WildRedrawFaces
         WildRedrawClasses WildRedrawCross WildRedrawTen WildRedrawSelect WildExchangeBudget
         WildExchangePositions WildTwoExchanges WildRepairLabels WildRepairIncidence WildRepairBounds
         WildRepairSquares WildRepairWitness WildRepairSupply WildRepairDistance WildDensityCount
         WildDensityShape WildDensityStates WildDensitySlots WildDensityArrows WildDensityPressure
         WildDensityStart WildDensityPlant WildDensityExit WildDensityNames WildDensityRoot
         WildDensityPairs WildDensityFinish WildComplete WildThreeDefs WildThreePartition
         WildColourCuts WildThreeLower WildExchangeLift WildExchangeSharp WildSupportCount
         WildSupportApply WildSupportRedraw
         WildNearLoad WildNearCutoffs WildNearTurn WildNearReserve WildNearArrival
         WildNearPressure WildNearCentral WildNearDense WildNearTriangle WildNearJoint
         WildNearGraph WildNearCommon WildNearNested WildNearBalanced WildNearCentres
         WildNearOrbit WildNearFour WildNearBound WildNearApply
         WildExchangeCuts WildNearPalette WildNearLabels WildNearWitness)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -DElab.async=false -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildSupportRedraw
import WildSupportDegree
import WildSupportFlags
import WildNearApply
import WildNearWitness

open Finset WildFour WildExchange WildExchange.Double WildExchange.Double.Density
open WildFour.Factorization.Rooted WildFour.Factorization.Rooted.Design
open WildFour.Factorization.Rooted.Design.Redraw WildExchange.Double.Density.Support
open scoped Classical

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (F : Factorization V C) (P : Layout V) (z : V) (nv : Fintype.card V = 34)

example : partitionCount (atRoot P) = 599606337852121600000 := partition_count P

include nv in
example : 64 * (∑ x ∈ pool z, WildFour.Factorization.Rooted.Design.degree F z x ^ 2) ≤
    496 * (3 * (blocks F z).card + 6 * hist F z 1) + 9 * (blocks F z).card ^ 2 :=
  incidence_bound F z nv

include nv in
example : (∑ x, (squares F x).card) = 4 * allSquares F ∧ allSquares F ≤ 3696 :=
  ⟨square_sum F, all_bound F nv⟩

include nv in
example :
    (Tight.edges (tight F) univ).card ≤ 363 ∧ allSquares F ≤ 3531 :=
  Tight.square_bound F nv

example (h : Estimate F P) (small : (blocks F (P none)).card ≤ 304) :
    2818059375894617 ≤ partitionCount (winning F P) ∧ 6404680399761 ≤ partitionCount (distant F P) :=
  direct F P h small

example (h : Estimate F P)
    (small : (blocks F (P none)).card ≤ 309) :
    3752753589226061 ≤ partitionCount (winning F P) ∧ 8528985430060 ≤ partitionCount (distant F P) :=
  small_support F P h small

example (h : Estimate F P)
    (small : (blocks F (P none)).card = 176) :
    584660839444749934 ≤ partitionCount (winning F P) ∧ 1328774635101705 ≤ partitionCount (distant F P) :=
  steiner F P h small

example (h : Estimate F P)
    (G : Factorization V C) (old : (blocks G (P none)).card = 176)
    (S : Finset C) (few : S.card ≤ 8) (keep : ∀ c ∉ S, F.mate c = G.mate c) :
    39742848532455510 ≤ partitionCount (winning F P) ∧ 90324655755581 ≤ partitionCount (distant F P) :=
  eight_changes F P h G old S few keep

include P in
example (large : 2610 ≤ allSquares F)
    (h : ∀ L : Layout V, Estimate F L) :
    ∃ L : Layout V, 965268323113315 ≤ wins F L ∧ 2193791643440 ≤ starts F L :=
  free_root F P large h

example (G : Factorization V C) (S : Finset C)
    (h : Estimate G P) (a : FromSteiner F G (P none) S)
    (r : S.card = 9) (few : nonroot F (P none) S ≤ 1060) :
    69883679501417 ≤ wins G P ∧ 158826544322 ≤ starts G P :=
  nine_changes F P G S h a r few

example (G : Factorization V C) (S : Finset C)
    (h : Estimate G P) (a : FromSteiner F G (P none) S)
    (r : S.card = 10) (few : 2 * nonroot F (P none) S + Redraw.cross F (P none) S ≤ 443) :
    58964354579321 ≤ wins G P ∧ 134009896772 ≤ starts G P :=
  ten_changes F P G S h a r few

example (G : Factorization V C) (S : Finset C)
    (h : Estimate G P) (a : FromSteiner F G (P none) S)
    (r : S.card = 10) (noneFirst : nonroot F (P none) ∅ = 0) :
    31984886561804522 ≤ wins G P ∧ 72692924004102 ≤ starts G P :=
  ten_without_ordinary F P G S h a r noneFirst

include nv in
example (few : nonroot F (P none) ∅ ≤ 2029) :
    ∃ S : Finset C, S.card = 9 ∧ ∀ G : Factorization V C, Estimate G P →
      FromSteiner F G (P none) S → 69883679501417 ≤ wins G P ∧ 158826544322 ≤ starts G P :=
  choose_nine F P nv few

include nv in
example (few : nonroot F (P none) ∅ ≤ 321) :
    ∃ S : Finset C, S.card = 10 ∧ ∀ G : Factorization V C, Estimate G P →
      FromSteiner F G (P none) S → 58964354579321 ≤ wins G P ∧ 134009896772 ≤ starts G P :=
  choose_ten F P nv few

example {U : Type*} [Fintype U] [DecidableEq U]
    (e : Option U ≃ V) (nu : Fintype.card U = 33) (root : P none = e none)
    (w : 0 < partitionCount (winning F P)) :
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (e (some x)) (e (some y))) 22 ∧
    ∃ Q, distance_two F P Q ∧ guarded F Q univ :=
  at_both_orders F P e nu root w
include nv in
example : (Tight.edges (tight F) univ).card ≤ 358 ∧ allSquares F ≤ 3526 :=
  ⟨Tight.Near.tight_bound F nv,Tight.Near.squares_bound F nv⟩

include nv in
example : Tight.Free (tight F) univ 8 := Tight.Near.no_eight F nv

example (h : Estimate F P) (small : (blocks F (P none)).card ≤ 310) :
    75124955464023 ≤ partitionCount (winning F P) ∧ 170738535146 ≤ partitionCount (distant F P) :=
  support310 F P h small

example (h : Estimate F P) (small : (blocks F (P none)).card ≤ 309) :
    4442854924302548 ≤ partitionCount (winning F P) ∧ 10097397555234 ≤ partitionCount (distant F P) :=
  support309 F P h small

example (h : Estimate F P) (small : (blocks F (P none)).card ≤ 310)
    {U : Type*} [Fintype U] [DecidableEq U] (e : Option U ≃ V) (nu : Fintype.card U = 33)
    (root : P none = e none) :
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (e (some x)) (e (some y))) 22 ∧
    ∃ Q, distance_two F P Q ∧ guarded F Q univ :=
  sharp310 F P h small e nu root
example : (blocks Boundary.palette 33).card = 310 ∧ hist Boundary.palette 33 2 = 0 ∧
    hist Boundary.palette 33 1 = 201 ∧ hist Boundary.palette 33 3 = 109 :=
  Boundary.support

example :
    HasWildNumber Boundary.palette.colour 22 ∧
    HasWildNumber (fun x y : Port =>
      Boundary.palette.colour (Boundary.finish (some x)) (Boundary.finish (some y))) 22 :=
  Boundary.sharp

example : distance_two Boundary.palette Boundary.finish Boundary.start ∧
    distance_two Boundary.palette Boundary.finish Boundary.four :=
  ⟨Boundary.two,Boundary.four_two⟩
LEAN

for module in "${modules[@]}"; do
    awk '
        /^namespace / { depth++; ns[depth]=ns[depth-1] $2 "." }
        /^end [A-Z][[:alnum:]_.]*$/ && ns[depth] == ns[depth-1] $2 "." { depth-- }
        /^(theorem|lemma) / { print "#print axioms " ns[depth] $2 }
    ' "$module.lean" >> Audit.lean
done
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 464
lean -DElab.async=false -j1 -M5000 -DwarningAsError=true Audit.lean |
    awk '/,$/ {printf "%s", $0; next} {print}' | tee audit.txt
axiom='(propext|Classical\.choice|Quot\.sound)'
allowed="does not depend on any axioms$|depends on axioms: \[$axiom(, $axiom)*\]$"
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
leanchecker -v "${modules[@]}"
