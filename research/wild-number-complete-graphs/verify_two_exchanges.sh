#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_two_exchanges.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(WildFourDefs WildExchangeBudget WildExchangePositions WildExchangeCore WildExchangeMass WildExchangeChoices WildTwoExchanges WildExchangeScore
         WildExchangeGreedy WildExchangeMatching WildExchangeSupports WildExchangePoints WildExchangeProduct WildExchangeCycles WildComplete WildThreeDefs WildThreePartition WildColourCuts WildThreeLower WildExchangeLift
         WildExchangeCuts WildExchangeExample WildExchangeSharp WildExchangeTickets
         WildCircle WildCircleAffine WildCircleData WildCircleWin WildCircleMix WildCircleDistinct
         WildCircleMoves WildCircleCount WildCirclePaths WildExchangeForce WildCircleRepairs
         WildTeamsCost WildTeamsProfiles WildTeamsExcess WildTeamsFees WildTeamsAverage
         WildTeamsSwaps WildTeamsRepairs WildTeamsThirtyOne WildTeamsOrbits WildTeamsTotal
         WildSwitchWalks WildSwitchPrice WildSwitchData WildSwitchSquare WildSwitchCheck WildSwitchWin)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -DElab.async=false -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildExchangeScore
import WildExchangeCore
import WildExchangeExample
import WildExchangeGreedy
import WildExchangeMatching
import WildExchangeSupports
import WildExchangePoints
import WildExchangeCycles
import WildExchangeLift
import WildCircleDistinct
import WildCircleRepairs
import WildTeamsTotal
import WildSwitchSquare
import WildSwitchWin
open Finset WildFour WildExchange
variable {V C : Type*} [Fintype C] [DecidableEq C]
variable {F : Factorization V C} {L : Layout V} {c : C} {X : Finset Block}

example (h : Centre F 36 L c X) :
    9 ≤ (cheap (repairs F L c X) (after F L)).card ∧
    ∀ u ∈ cheap (repairs F L c X) (after F L), ∃ e : C, ∃ T : Finset Move,
      15 ≤ T.card ∧ ∀ v ∈ T, Separate u v ∧
        (Path F (change L u) u v e c 1 ∨ Path F (change L u) u v e c 2) := by
  exact h.2.2.2

example (h : Centre F 36 L c X) {s : Move}
    (hs : s ∈ cheap (repairs F L c X) (after F L)) :
    ∃ t ∈ repairs F L c X, (after F L t).card ≤ 2 ∧
      Disjoint (after F L s) (after F L t) ∧
      ∃ U ⊆ repairs F L c X, 18 ≤ U.card ∧
        ∀ v ∈ U, (after F L v).card ≤ 2 ∧ Disjoint (after F L s) (after F L v) ∧
          Disjoint (after F L t) (after F L v) := by
  obtain ⟨t, ht, low, dis, U, sub, many, _, more⟩ := three_repairs F L c X h hs
  exact ⟨t, ht, low, dis, U, sub, many, more⟩

open WildExchange.Example in
example : bad palette start = {12} ∧ (∀ s, (after palette start s).Nonempty) ∧
    (cheap (repairs palette start 12 {0, 1}) (after palette start)).card = 13 ∧
    ∀ s ∈ cheap (repairs palette start 12 {0, 1}) (after palette start),
      after palette start s = {3} ∧ ∃ t, Separate s t ∧ t.1.1 < t.2.1 ∧
        bad palette (change (change start s) t) = ∅ :=
  ⟨initial, no_single, thirteen.2⟩

open WildExchange.Example in
example :
    let A := cheap (repairs palette start 12 {0, 1}) (after palette start)
    (∑ s ∈ A, (continuations s).card) = 512 ∧
      ∀ s ∈ A, 11 ≤ (continuations s).card :=
  paths_count

example {U : Finset V} [DecidableEq V] {A : V → Finset V}
    (label : V → C) (m : ℕ) (start : U.Nonempty)
    (distinct : ∀ v ∈ U, ∀ w ∈ near A U v, label w ≠ label v)
    (more : ∀ v ∈ U, ∀ D : Finset C, D.card ≤ m → ∃ w ∈ near A U v, label w ∉ D) :
    ∃ f : ℕ → V, ∃ p > 0, ∀ n : ℕ, f (n+p) = f n ∧ f n ∈ U ∧ f (n+1) ∈ A (f n) ∧
      ∀ k, 0 < k → k ≤ m+1 → label (f (n+k)) ≠ label (f n) :=
  periodic label m start distinct more

example {s t : Move} {d : C} (start : bad F L = {c})
    (hs : s ∈ repairs F L c X) (ht : t ∈ repairs F L c X) (ne : s ≠ t)
    (U W : Finset (Option Block)) (hu : U.Nonempty) (proper : U ≠ univ)
    (closed : ∀ x ∈ support (change L s) U, F.mate d x ∈ support (change L s) U) :
    support (change L s) U ≠ support (change L t) W :=
  break_support start hs ht ne U hu proper closed W

example (D Q : C → ℕ) (σ u b q : ℕ) {s : Move} (R : Finset Move) (fail : Move → Finset C)
    (caps : ∀ d, (hit R fail d).card ≤ D d)
    (small : score R D Q σ u 2 b + 72 * q < σ)
    (correction : 6 * u ≤ R.card + b + q)
    (pos : ∀ t ∈ R, 0 < (fail t).card)
    (hs : s ∈ cheap R fail) :
    ∃ S ⊆ R, s ∈ S ∧ S.card = 4 ∧ (∀ t ∈ S, (fail t).card ≤ 2) ∧
      (S : Set Move).PairwiseDisjoint fail :=
  greedy_of_score D Q σ u b q 3 caps small (by omega) pos hs

example {d : C} (start : bad F L = {c}) (lo : 2 ≤ X.card) (hi : X.card ≤ 9)
    (pos : ∀ u ∈ repairs F L c X, 0 < (after F L u).card)
    (budget : Budget (repairs F L c X) (after F L) 7 100)
    (pair : Paired (repairs F L c X) (after F L) 51)
    (fixed : ∀ s ∈ cheap (repairs F L c X) (after F L), after F L s = {d}) :
    ∃ T ⊆ repairs F L c X, 78 ≤ T.card ∧ ∀ t ∈ T,
      ∃ s ∈ cheap (repairs F L c X) (after F L), ∃ v ∈ repairs F L c X,
        apart s t ∧ apart v t ∧ apart v s ∧ Disjoint (after F L t) (after F L v) ∧
        Path F (change L s) s t d c 2 ∧ Path F (change L s) s v d c 2 :=
  six_points start lo hi pos budget pair fixed

example (D Q : C → ℕ) (σ u : ℕ) (R : Finset Move) (fail : Move → Finset C)
    (caps : ∀ d, (hit R fail d).card ≤ D d)
    (small : packedScore R D Q σ u 3 < σ)
    (pos : ∀ t ∈ R, 0 < (fail t).card) :
    ∃ S ⊆ R, S.card = 4 ∧ (∀ t ∈ S, (fail t).card ≤ 2) ∧
      (S : Set Move).PairwiseDisjoint fail :=
  packed_of_score D Q σ u 3 caps small pos

example (D Q : C → ℕ) (σ u : ℕ) (R : Finset Move) (fail : Move → Finset C)
    (caps : ∀ d, (hit R fail d).card ≤ D d)
    (small : packedScore R D Q σ u 4 < σ)
    (pos : ∀ t ∈ R, 0 < (fail t).card) :
    ∃ S ⊆ R, S.card = 5 ∧ (∀ t ∈ S, (fail t).card ≤ 2) ∧
      (S : Set Move).PairwiseDisjoint fail :=
  packed_of_score D Q σ u 4 caps small pos

example (D Q : C → ℕ) (σ u : ℕ) (R : Finset Move) (fail : Move → Finset C)
    (caps : ∀ d, (hit R fail d).card ≤ D d)
    (small : packedScore R D Q σ u 5 < σ)
    (pos : ∀ t ∈ R, 0 < (fail t).card) :
    ∃ S ⊆ R, S.card = 6 ∧ (∀ t ∈ S, (fail t).card ≤ 2) ∧
      (S : Set Move).PairwiseDisjoint fail :=
  packed_of_score D Q σ u 5 caps small pos

example [DecidableEq V] {G : SimpleGraph V} {A : V → Finset V} {S : Finset V}
    (adj : ∀ u v, v ∈ A u ↔ G.Adj u v)
    (size : S.card ≤ 599606337852121600000)
    (bounded : ∀ v ∈ S, (near A S v).card ≤ 270) (j : V → ℕ)
    (cap : ∀ v ∈ S, j v ≤ 32)
    (surplus : 10^6 * (6*S.card) + 1*64068*599606337852121600000 ≤
      10^6 * (1*(degrees A S + 4 * ∑ v ∈ S, (j v - 1)))) :
    471*599606337852121600000 ≤ 10^6 * (S.filter fun v => 1 < j v).card ∨
      ∃ F : Finset (Finset V), F.card = 10^14 ∧
        (∀ T ∈ F, T ⊆ S ∧ Short G 62 T) ∧ (F : Set (Finset V)).PairwiseDisjoint id :=
  isolate_or_pack adj size bounded j cap (a := 6) (b := 1) (g := 64068) (by decide) surplus

example [DecidableEq V] {G : SimpleGraph V} {A : V → Finset V} {S : Finset V}
    (adj : ∀ u v, v ∈ A u ↔ G.Adj u v)
    (size : S.card ≤ 599606337852121600000)
    (bounded : ∀ v ∈ S, (near A S v).card ≤ 270) (j : V → ℕ)
    (cap : ∀ v ∈ S, j v ≤ 32)
    (surplus : 10^6 * (8*S.card) + 3*45687*599606337852121600000 ≤
      10^6 * (3*(degrees A S + 4 * ∑ v ∈ S, (j v - 2)))) :
    239*599606337852121600000 ≤ 10^6 * (S.filter fun v => 2 < j v).card ∨
      ∃ F : Finset (Finset V), F.card = 10^14 ∧
        (∀ T ∈ F, T ⊆ S ∧ Short G 188 T) ∧ (F : Set (Finset V)).PairwiseDisjoint id :=
  isolate_or_pack adj size bounded j cap (a := 8) (b := 3) (g := 45687) (by decide) surplus

variable [DecidableEq V] [Fintype V]

example (col : V → V → C) (nv : Fintype.card V = 33)
    (nc : Fintype.card C = 33) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w) :
    ∃ G : Factorization (Option V) C, (∀ x y, G.colour (some x) (some y) = col x y) ∧
    ∀ P : Layout (Option V), P none = none →
      let E := (spokes P).image eraseNone
      E.card = 22 ∧ (∀ e ∈ E, e.card = 2) ∧
      (∀ d, crosses col E d ↔ d ∉ bad G P) ∧ (bad G P = ∅ → HasWildNumber col 22) :=
  order33 col nv nc sym inj

example (col : V → V → C) (nv : Fintype.card V = 34)
    (nc : Fintype.card C = 33) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w) :
    ∃ G : Factorization V C, G.colour = col ∧ ∀ P : Layout V,
      (spokes P).card = 22 ∧ (∀ e ∈ spokes P, e.card = 2 ∧ P none ∉ e) ∧
      (∀ d, crosses col (spokes P) d ↔ d ∉ bad G P) ∧
      (bad G P = ∅ → HasWildNumber col 22) := order34 col nv nc sym inj

example (D Q : C → ℕ) (σ u : ℕ) (R : Finset Move) (fail : Move → Finset C)
    (lo : 15 ≤ u)
    (caps : ∀ d, (hit R fail d).card ≤ D d)
    (small : matchingScore R D Q σ u < σ)
    (pos : ∀ t ∈ R, 0 < (fail t).card) :
    (∃ S ⊆ R, 5 ≤ S.card ∧ (∀ t ∈ S, (fail t).card ≤ 2) ∧
      (S : Set Move).PairwiseDisjoint fail) ∨
    (42 ≤ (cheap R fail).card ∧ (∀ d, 27 ≤ (keep R fail d 1).card) ∧
      (∀ d e, 12 ≤ ((cheap R fail).filter fun t => d ∉ fail t ∧ e ∉ fail t).card) ∧
      ∃ U : Finset C, 3 ≤ U.card ∧ ∀ d ∈ U, 8 ≤ (hit (cheap R fail) fail d).card) :=
  five_or_many D Q σ u lo caps small pos

example {S B : Finset Move} (lo : 2 ≤ X.card) (hi : X.card ≤ 9)
    (sub : S ⊆ cross X) (subB : B ⊆ cross X) (dis : Disjoint S B)
    (large : 8 ≤ S.card) (many : 27 ≤ B.card) (total : 42 ≤ S.card+B.card) :
    45 ≤ ∑ s ∈ S, (B.filter (Separate s)).card :=
  point_pairs lo hi sub subB dis large many total

open WildExchange.Cyclic in
example (G : Factorization Point C) (nc : Fintype.card C = 33)
    (h : ∀ d, usesTwo (G.mate d)) :
    132 ≤ (good G).card ∧ HasWildNumber G.colour 22 ∧
      HasWildNumber (fun x y => G.colour (some x) (some y)) 22 :=
  cyclic_two G nc h

open WildExchange.Cyclic in
example {g h : Action}
    (same : ∀ x y, name (base.trans (relabel g)) x = name (base.trans (relabel g)) y ↔
        name (base.trans (relabel h)) x = name (base.trans (relabel h)) y) : g = h :=
  distinct same

open WildExchange.Cyclic in
example (G : Factorization Point C) (nc : Fintype.card C = 33)
    (h : fits G) :
    ∃ (P : Line) (u s t : Move), P none = none ∧ bad G P ≠ ∅ ∧
      simple u ∧ simple s ∧ simple t ∧ Separate u s ∧ Separate u t ∧
      let Q := change (change P u) s
      let R := change (change P u) t
      bad G Q = ∅ ∧ bad G R = ∅ ∧ ∃ x y, name Q x = name Q y ∧ name R x ≠ name R y :=
  Cyclic.repairs G nc h

open WildExchange.Bundle in
example (G : Factorization Vertex C) (nc : Fintype.card C = 33)
    (h : twoFrom WildExchange.Example.palette G) :
    (∃ U : Finset (Fin 196), 5 ≤ U.card ∧ ∀ i ∈ U, bad G (layout i) = ∅) ∧
    HasWildNumber G.colour 22 ∧
      HasWildNumber (fun x y : Fin 33 => G.colour x.castSucc y.castSucc) 22 :=
  ⟨successful G h nc,switched G h nc⟩

open WildExchange.Bundle in
example :
    let (s,t) := moves 33
    twoFrom WildExchange.Example.palette changed ∧
    bad changed centre = {28} ∧
    bad changed (change centre s) = {14} ∧
    bad changed (change centre t) = {1} ∧
    bad changed (change (change centre s) t) = ∅ ∧
    change (change centre s) t = change (change centre t) s :=
  ⟨changed_uses,square⟩

open WildExchange.Cyclic WildExchange.Teams in
example {S : Type*} (G : Factorization Point C) (nc : Fintype.card C = 33)
    (U : Finset S) (L : S → Finset Line) (h : Allocation G U L)
    (closed : ∀ s ∈ U, stable (L s))
    (root : ∀ s ∈ U, ∀ P ∈ L s, P none = none)
    (loc : ∀ s ∈ U, ∀ P ∈ L s, position G P) :
    Three G ∧ HasWildNumber G.colour 22 ∧
      HasWildNumber (fun x y => G.colour (some x) (some y)) 22 :=
  Teams.repairs G U L h nc closed root loc

open scoped Classical in
open WildExchange.Cyclic WildExchange.Teams in
example {I S : Type*} (G : Factorization Point C)
    (U : Finset I) (W : I → Finset S) (L : I → S → Finset Line)
    {T : Point → ℕ} {a : Point}
    (many : 8 ≤ U.card) (A : ∀ i ∈ U, Allocation G (W i) (L i))
    (ordered : ∀ i ∈ U, ∀ s ∈ W i, ∀ P ∈ L i s, Ordered T a P)
    (key : Line → I × S)
    (keys : ∀ i ∈ U, ∀ s ∈ W i, ∀ P ∈ L i s, key P = (i,s)) :
    ∃ Z : Finset Line, (∀ P ∈ Z, P none = none ∧ bad G P = ∅) ∧
      120982740480000 ≤ (Z.image Teams.together).card :=
  distinct_wins G U W L many A ordered key keys
LEAN

for module in "${modules[@]}"; do
    awk '
        /^namespace / { depth++; ns[depth]=ns[depth-1] $2 "." }
        /^end( |$)/ { depth-- }
        /^(theorem|lemma) / { print "#print axioms " ns[depth] $2 }
    ' "$module.lean" >> Audit.lean
done
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 168
lean -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, Classical\.choice)?(, Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
leanchecker -v "${modules[@]}"
