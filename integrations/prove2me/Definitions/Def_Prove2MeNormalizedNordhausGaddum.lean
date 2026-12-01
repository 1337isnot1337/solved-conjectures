import Mathlib

namespace Prove2MeNormalizedNordhausGaddum

noncomputable def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j => if G.Adj i j then 1 else 0

noncomputable def degree {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℝ :=
  ∑ j : Fin n, adjacency G i j

noncomputable def normalizedLaplacian {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (Real.sqrt (degree G i))⁻¹ *
    (Matrix.diagonal (degree G) i j - adjacency G i j) * (Real.sqrt (degree G j))⁻¹

theorem normalizedHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (normalizedLaplacian G).IsHermitian := by
  classical
  ext i j
  have h : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
  by_cases hEq : i = j
  · subst j
    simp [Matrix.conjTranspose_apply]
  · have hNe : j ≠ i := Ne.symm hEq
    simp [Matrix.conjTranspose_apply, normalizedLaplacian,
      hEq, hNe]
    have adj : adjacency G j i = adjacency G i j := by simp [adjacency, h]
    rw [adj]
    ring

noncomputable def connectivity {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) : ℝ :=
  (normalizedHermitian G).eigenvalues₀ ⟨n - 2, by simpa using (show n - 2 < n by omega)⟩

end Prove2MeNormalizedNordhausGaddum
