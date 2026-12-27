import Mathlib

namespace Prove2MeErdosMoserBilevelSubgraphs

def HasBilevelSize {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (r : ℕ) (P : Fin r × Bool → Finset V),
    (∀ i j : Fin r × Bool, i ≠ j → Disjoint (P i) (P j)) ∧
    (∀ i : Fin r, ∀ u ∈ P (i, false), ∀ v ∈ P (i, true), G.Adj u v) ∧
    (∑ i : Fin r, (P (i, false)).card * (P (i, true)).card) = k

noncomputable def leadingTerm (m : ℕ) : ℝ :=
  Real.exp 1 / (2 * Real.sqrt 2) * Real.sqrt m * Real.log m

noncomputable def deficitScale (m : ℕ) : ℝ :=
  Real.sqrt m * Real.log (Real.log m)

end Prove2MeErdosMoserBilevelSubgraphs
