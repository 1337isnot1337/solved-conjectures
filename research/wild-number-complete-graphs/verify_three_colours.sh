#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_three_colours.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(WildFourDefs WildExchangeBudget WildExchangePositions WildExchangeMass
         WildExchangeChoices WildTwoExchanges WildExchangeScore WildExchangeThree)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -DElab.async=false -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildExchangeThree
open Finset WildFour WildExchange
variable {V C : Type*} [Fintype C] [DecidableEq C] (F : Factorization V C) {q : ℕ}

example (L : Layout V) (c : C) (X : Finset Block)
    (Q : C → ℕ) (σ u : ℕ) (lo : 20 ≤ u)
    (start : bad F L = {c}) (pos : ∀ s ∈ repairs F L c X, 0 < (after F L s).card)
    (pass : score (repairs F L c X) (damage F L c X) Q σ u 1 0 < σ - 72 * (u + q)) :
    ThreeCentre F q L c X :=
  three_of_score F L c X Q σ u lo start pos pass

example (ppm : ℕ) (E W : Finset (Layout V)) (root : V)
    (c : Layout V → C) (X : Layout V → Finset Block)
    (Q : Layout V → C → ℕ) (σ u : Layout V → ℕ) (N scale : ℕ)
    (lo : ∀ L ∈ E, 20 ≤ u L)
    (fixed : ∀ L ∈ E, L none = root)
    (start : ∀ L ∈ E, bad F L = {c L})
    (wins : ∀ P : Layout V, P none = root → bad F P = ∅ → P ∈ W)
    (pos : 0 < scale)
    (divide : ∀ L ∈ E, scale / (σ L - 72 * (u L + q)) * (σ L - 72 * (u L + q)) = scale)
    (mass : ppm * N * scale + 1000000 * ∑ L ∈ E,
      (scale / (σ L - 72 * (u L + q)) *
       score (repairs F L (c L) (X L)) (damage F L (c L) (X L)) (Q L) (σ L) (u L) 1 0) ≤
        1000000 * scale * (2 * W.card + E.card)) :
    ∃ T ⊆ E, ppm * N ≤ 1000000 * (497 * W.card + T.card) ∧
      ∀ L ∈ T, ThreeCentre F q L (c L) (X L) :=
  three_of_mass F ppm E W root c X Q σ u N scale lo fixed start wins pos divide mass

example (ppm : ℕ) (E : Finset (Layout V)) (root : V)
    (c : Layout V → C) (X : Layout V → Finset Block)
    (Q : Layout V → C → ℕ) (σ u : Layout V → ℕ) (N scale : ℕ)
    (lo : ∀ L ∈ E, 20 ≤ u L) (threshold : ∀ L ∈ E, 4968 ≤ σ L - 72 * u L)
    (fixed : ∀ L ∈ E, L none = root)
    (start : ∀ L ∈ E, bad F L = {c L})
    (noWin : ∀ P : Layout V, P none = root → bad F P ≠ ∅)
    (pos : 0 < scale)
    (divide : ∀ L ∈ E, scale / (σ L - 72 * u L) * (σ L - 72 * u L) = scale)
    (mass : ppm * N * scale + 1000000 * ∑ L ∈ E,
      (scale / (σ L - 72 * u L) *
       score (repairs F L (c L) (X L)) (damage F L (c L) (X L)) (Q L) (σ L) (u L) 1 0) ≤
        1000000 * scale * E.card) :
    1656 * ppm * N ≤ 1000000 * ∑ L ∈ E, (pathPairs F L (c L) (X L)).card :=
  paths_of_mass F ppm E root c X Q σ u N scale lo threshold fixed start noWin pos divide mass

example : 1656 * 1318 = (2182608 : ℕ) := by decide
LEAN

for module in "${modules[@]}"; do
    awk '
        /^namespace / { depth++; ns[depth]=ns[depth-1] $2 "." }
        /^end( |$)/ { depth-- }
        /^(theorem|lemma) / { print "#print axioms " ns[depth] $2 }
    ' "$module.lean" >> Audit.lean
done
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 41
lean -DElab.async=false -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
axiom='(propext|Classical\.choice|Quot\.sound)'
allowed="does not depend on any axioms$|depends on axioms: \[$axiom(, $axiom)*\]$"
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
leanchecker -v "${modules[@]}"
