#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_four.sh
# The C++ enumeration and its local scoring procedure are separate checks.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
export LEAN_NUM_THREADS=1

modules=(WildFourDefs WildFourMass WildFourBase WildFourStars WildFourIncidence
         WildFourAnchor WildFourSaturation WildFourLink WildFourBlocks WildFourDeficit
         WildFourRainbow WildFourTen WildFourFamily WildFourFrames WildFourStages WildFourCapacity
         WildFourQuotas WildFourReduction WildFourWitness)
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M2200 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

# Check the principal statements independently of the proofs.
cat > Audit.lean <<'LEAN'
import WildFourWitness
import WildFourTen
open Finset WildFour WildFour.Factorization
open scoped Classical

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]
    (F : Factorization V C) {E W U : Finset V} (hv : Fintype.card V = 16)
    (hc : Fintype.card C = 15) (J : Judge C)

example (pair : E.card = 2) : 28 ≤ (F.rainbowFives (univ \ E)).card :=
  F.rainbow_pair_count hv pair

example (pair : E.card = 2) : ∃ B : Finset V, Disjoint E B ∧ B.card = 5 ∧
    ∀ d, (F.ends B d).card = 0 ∨ (F.ends B d).card = 2 :=
  F.rainbow_pair hv pair

variable (he : E.card = 3)

example : 11 ≤ (F.rainbowFives (univ \ E)).card :=
  F.rainbow_triple_count hv he

example : ∃ B : Finset V, Disjoint E B ∧ B.card = 5 ∧
    ∀ d, (F.ends B d).card = 0 ∨ (F.ends B d).card = 2 :=
  F.rainbow_triple hv he

example (h : F.Local E J) (hW : Disjoint E W) (h5 : W.card = 5)
    (simple : ∀ d, (F.ends W d).card = 0 ∨ (F.ends W d).card = 2) :
    (∃ T, Disjoint E T ∧ F.Core T) ∨ F.Saturated E W :=
  F.core_or_saturation hv hc he h.six hW h5 simple

example {p : V} (f : Family) (b : F.Base p U f.n)
    (count : (E ∩ U).card = f.flags) (i : Fin 3) :
    f.target i ≤ ∑ x ∈ F.selected E U f.forced f.n, F.weight f.forced f.n (F.star E U x) i :=
  F.selected_quota hv hc he f b count i

example (h7 : U.card = 7) (joins : Star U C → Star U C → C → Prop)
    {D : Finset V} (out : ∀ x ∈ D, x ∉ U)
    (real : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → joins (F.star E U x) (F.star E U y) (F.colour x y)) :
    ∀ t ⊆ D.image (F.star E U), F.Capacity joins t :=
  F.capacity hv h7 E joins out real

example (f : Family) (h : F.Local E J) (ex : F.Extra E W f) (sub : W ⊆ U)
    {D : Finset V} (out : ∀ x ∈ D, x ∉ U)
    (real : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      F.Join E W J f (F.star E U x) (F.star E U y) (F.colour x y)) :
    ∀ t ⊆ D.image (F.star E U), F.Triangles E W J f t :=
  F.triangles he J h ex sub out real

example {α : Type*} [LinearOrder α] (P : Search α) (ordered : P.Ordered)
    {s : Finset α} (good : P.Feasible s) : P.Success 0 ∅ :=
  P.complete_of_feasible ordered good

example (h : F.Local E J) : ∃ W U a f, F.Presentation E W U a J f ∧
    ∀ P : Search (Star U C), F.Covers E W a J f P →
      ∀ _ : LinearOrder (Star U C), P.Ordered → P.Success 0 ∅ :=
  F.branch hv hc he J h

example (excluded : F.Excluded E J) :
    (∃ T : Finset V, T.card = 6 ∧ ¬ E ⊆ T ∧ (F.missing T).card < 2) ∨
    (∃ g : Fin 7 ↪ V, ¬ J (fun i j => F.paint (g i) (g j)) (fun i => decide (g i ∈ E))) :=
  F.local_obstruction hv hc he J excluded

example : ∃ (F : Factorization (Fin 16) (Fin 15)) (U : Finset (Fin 16)),
    U.card = 10 ∧ (∀ W ⊆ U, W.card = 5 → ∃ c, (W.filter (fun x => F.mate c x ∈ W)).card = 4) ∧
    F.rainbowFives U = ∅ := ten_witness
LEAN

# Each module places all its public theorems in a single namespace.
for module in "${modules[@]}"; do
    case "$module" in
        WildFourBlocks|WildFourDeficit) ns=WildFour ;;
        WildFourFamily) ns=WildFour.Family ;;
        WildFourStages) ns=WildFour.Search ;;
        *) ns=WildFour.Factorization ;;
    esac
    awk -v ns="$ns" '/^theorem / { print "#print axioms " ns "." $2 }' "$module.lean" >> Audit.lean
done
lean -j1 -M2200 -DwarningAsError=true Audit.lean | tee audit.txt
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 76
test "$(grep -Ec "does not depend on any axioms$|depends on axioms: \\[propext(, Classical.choice, Quot.sound|, Quot.sound)?\\]$" audit.txt)" -eq 76
leanchecker -v "${modules[@]}"
