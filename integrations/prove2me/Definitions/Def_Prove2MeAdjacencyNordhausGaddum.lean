import Mathlib

namespace Prove2MeAdjacencyNordhausGaddum

noncomputable def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j => if G.Adj i j then 1 else 0

theorem adjacencyHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (adjacency G).IsHermitian := by
  classical
  ext i j
  have h : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
  simp [Matrix.conjTranspose_apply, adjacency, h]

noncomputable def secondLargest {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) : ℝ :=
  (adjacencyHermitian G).eigenvalues₀ ⟨1, by simpa using (show 1 < n by omega)⟩

noncomputable def target (n : ℕ) : ℝ := -1 + Real.sqrt ((n : ℝ)^2 / 2 - n + 1)

def BalancedPathBlowup {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  4 ∣ n ∧ ∃ labels : Fin n → Fin 4, (∀ a, Nat.card {i // labels i = a} = n / 4) ∧
    ∀ i j, G.Adj i j ↔
      Nat.dist (labels i).val (labels j).val = 1 ∨
      (i ≠ j ∧ labels i = labels j ∧ (labels i = 0 ∨ labels i = 3))

end Prove2MeAdjacencyNordhausGaddum
