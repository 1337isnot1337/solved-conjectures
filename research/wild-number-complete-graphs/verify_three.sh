#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_three.sh
# Compile in isolation. The C++ search is a separate calculation.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
export LEAN_NUM_THREADS=1

modules=(WildThreeDefs WildThreeMass WildThreeBase WildThreeStars
         WildThreeIncidence WildThreeCore WildThreeLink WildThreeBlocks WildThreeDeficit
         WildThreeRainbow WildThreeFrames WildThreeStages WildThreeQuotas
         WildThreeReduction WildThreeWitness)

for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M2200 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

# Check the principal statements independently of the proofs.
cat > Audit.lean <<'LEAN'
import WildThreeWitness
open Finset WildThree WildThree.Factorization

-- Expand the counting predicate in this check. There is no six-set or search hypothesis.
open scoped Classical in
example {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C]
    (F : Factorization V C) {E : Finset V} (hv : Fintype.card V = 16) (he : E.card = 2) :
    28 ≤ (((univ \ E).powersetCard 5).filter
      (fun W => ∀ e, (F.ends W e).card = 0 ∨ (F.ends W e).card = 2)).card :=
  F.rainbow_pair_count hv he

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]
    (F : Factorization V C) {E U : Finset V} (hv : Fintype.card V = 16)
    (hc : Fintype.card C = 15) (he : E.card = 2) (J : Judge C)

example : ∃ W : Finset V, Disjoint E W ∧ W.card = 5 ∧
    ∀ d, (F.ends W d).card = 0 ∨ (F.ends W d).card = 2 :=
  F.rainbow_pair hv he

example (h : F.Local E J) : ∃ T, Disjoint E T ∧ F.Core T :=
  F.core_pair hv hc he h.six (F.rainbow_pair hv he)

example {p : V} {n : ℕ} {forced : Bool} (b : F.Base p U n) (hn : n = 6 ∨ n = 7)
    (count : (E \ U).card = if forced then 1 else 2) (i : Fin 3) :
    target forced n i ≤ ∑ x ∈ F.selected E U forced n, F.weight forced n (F.star E U x) i :=
  F.selected_quota hv hc b hn count i

example {α : Type*} [LinearOrder α] (P : Search α) (ordered : P.Ordered)
    {s : Finset α} (good : P.Feasible s) : P.Success 0 ∅ :=
  P.complete_of_feasible ordered good

example (h : F.Local E J) : ∃ U forced n, F.Presentation E J U forced n ∧
    ∀ P : Search (Star U C), F.Covers E J forced n P →
      ∀ _ : LinearOrder (Star U C), P.Ordered → P.Success 0 ∅ :=
  F.branch hv hc he J h

example (excluded : F.Excluded E J) :
    (∃ T : Finset V, T.card = 6 ∧ (F.missing T).card < 2) ∨
    (∃ f : Fin 7 ↪ V, ¬ J (fun i j => F.paint (f i) (f j)) (fun i => decide (f i ∈ E))) :=
  F.local_obstruction hv hc he J excluded
LEAN

# Each module places all its public theorems in a single namespace.
for module in "${modules[@]}"; do
    case "$module" in
        WildThreeBlocks|WildThreeDeficit) ns=WildThree ;;
        WildThreeStages) ns=WildThree.Search ;;
        *) ns=WildThree.Factorization ;;
    esac
    awk -v ns="$ns" '/^theorem / { print "#print axioms " ns "." $2 }' "$module.lean" >> Audit.lean
done
lean -j1 -M2200 -DwarningAsError=true Audit.lean | tee audit.txt
# Check the axiom lists for all 57 public theorems.
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 57
test "$(grep -Ec "does not depend on any axioms$|depends on axioms: \\[propext(, Classical.choice, Quot.sound|, Quot.sound)?\\]$" audit.txt)" -eq 57
leanchecker -v "${modules[@]}"
