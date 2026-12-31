#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_two_exchanges.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(WildFourDefs WildExchangeBudget WildExchangePositions WildExchangeCore WildExchangeMass WildExchangeChoices WildTwoExchanges WildExchangeScore WildExchangeCuts WildExchangeExample)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildExchangeScore
import WildExchangeCore
import WildExchangeExample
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
LEAN

for module in "${modules[@]}"; do
    awk '
        /^namespace / { depth++; ns[depth]=ns[depth-1] $2 "." }
        /^end( |$)/ { depth-- }
        /^(theorem|lemma) / { print "#print axioms " ns[depth] $2 }
    ' "$module.lean" >> Audit.lean
done
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 45
lean -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, Classical\.choice)?(, Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
leanchecker -v "${modules[@]}"
