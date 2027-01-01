#!/usr/bin/env bash
# From lean/ run lake env bash ../research/three-space-chromatic/sparse/verify.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(SparseColourCost SparseThinning SparseSelection SparseCycleSum SparseNeighbourhood
         SparseWitness SparseMonochrome SparseSampling SparseTrees SparseTransfer SparseInfinite)
for m in "${modules[@]}"; do
    cp "$here/$m.lean" .
    echo "Checking $m"
    lean -DElab.async=false -j1 -M5000 -DwarningAsError=true -o "$m.olean" "$m.lean"
done

cat > Check.lean <<'LEAN'
import SparseTransfer
import SparseCycleSum
import SparseInfinite

open SparseColour Finset

variable {V R : Type*} [Fintype V] [DecidableEq V]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : SimpleGraph V) (A : Finset V) {k t : ℕ} {c : R}

-- Arbitrary deleted vertices and edges. An edge can be listed either way.
example (ht : 0 < t) (lo : c*A.card ≤ price R G k t A)
    (D : Finset V) (E : Finset (V × V)) (h : (D.card : R) + E.card/(t : R) < c*A.card)
    (f : V → Fin k) :
    ∃ x ∈ A \ D, ∃ y ∈ A \ D, G.Adj x y ∧ f x = f y ∧ (x,y) ∉ E ∧ (y,x) ∉ E :=
  survives G t ht lo D E h f

-- One colour simultaneously supplies every tree in the range.
example {g d : ℕ} (ht : 0 < t) (lo : c*A.card ≤ price R G k t A)
    (h : ShortForests G A g) (u : V → Option (Fin k))
    (b : ((holes u A).card : R) + d*A.card / (t : R) < c*A.card) :
    ∃ i : Fin k, ∀ (T : SimpleGraph ℕ) (m : ℕ), 1 ≤ m → m < g → TreeOrder T m d →
      ∃ f : ℕ → V, (∀ j < m, f j ∈ A) ∧ Set.InjOn f (range m) ∧
        (∀ x < m, ∀ y < m, G.Adj (f x) (f y) ↔ T.Adj x y) ∧ ∀ j < m, u (f j) = some i := by
  obtain ⟨i,hits⟩ := forced_trees G ht h lo u b
  refine ⟨i,?_⟩
  intro T m pm sm tree
  obtain ⟨f,⟨mem,inj,adj⟩,col⟩ := hits T m pm sm tree
  exact ⟨f,mem,inj,adj,col⟩

-- The index of the child with label a at vertex i is Nat.pair i a + 1.
-- This check is over an arbitrary host, including infinite ones.
open Cardinal in
example {W : Type} (H : SimpleGraph W) {κ : Cardinal.{0}} (unc : ℵ₀ < κ)
    (h : ∀ x : W, ∃ S : Set W, κ ≤ #S ∧ (∀ y ∈ S, H.Adj x y) ∧
       ∀ w : W, w ≠ x → {y ∈ S | H.Adj w y}.Countable) (root : W) :
    ∃ f : ℕ → W, f 0 = root ∧ Function.Injective f ∧ ∀ i j,
     H.Adj (f i) (f j) ↔ (∃ a, j = Nat.pair i a + 1) ∨ (∃ a, i = Nat.pair j a + 1) :=
  countable_tree H unc h root

#print axioms SparseColour.charge_thin
#print axioms SparseColour.cost_thin
#print axioms SparseColour.repair
#print axioms SparseColour.price_one
#print axioms SparseColour.total_thin
#print axioms SparseColour.total_erase
#print axioms SparseColour.sampled
#print axioms SparseColour.cycle_sum
#print axioms SparseColour.small_arcs
#print axioms SparseColour.separated
#print axioms SparseColour.select
#print axioms SparseColour.witness
#print axioms SparseColour.minimum_cut
#print axioms SparseColour.survives
#print axioms SparseColour.dense_degree
#print axioms SparseColour.forced_core
#print axioms SparseColour.forced_trees
#print axioms SparseColour.finite_transfer
#print axioms SparseColour.extend_at
#print axioms SparseColour.rooted_induced
#print axioms SparseColour.countable_tree
LEAN
lean -DElab.async=false -j1 -M5000 -DwarningAsError=true Check.lean | tee check.txt
# The printer can wrap a long declaration's axiom list across lines.
awk '/^ / { line = line $0; next } { if (NR>1) print line; line = $0 } END { print line }' check.txt > audit-lines.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, Classical\.choice)?(, Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit-lines.txt)" -eq 21
test "$(grep -c '^#print axioms ' Check.lean)" -eq 21
diff -u <(sed -n 's/^#print axioms //p' Check.lean) <(cut -d "'" -f2 audit-lines.txt)
leanchecker -v "${modules[@]}"
