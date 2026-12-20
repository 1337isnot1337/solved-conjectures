import Conjectures.NormalizedNordhausGaddum.Parallel

/-!
# Invariance of `λ₂` under relabelling the vertices
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V W : Type*} [Fintype V] [Fintype W]

lemma dg_comap (e : V ≃ W) (G : SimpleGraph V) (w : W) :
    dg (G.comap e.symm) w = dg G (e.symm w) := by
  rw [← sum_rowv, ← sum_rowv]
  have : ∀ w', rowv (G.comap e.symm) w w' = rowv G (e.symm w) (e.symm w') := by
    intro w'; simp [rowv, SimpleGraph.comap_adj]
  simp_rw [this]
  exact Equiv.sum_comp e.symm (fun v => rowv G (e.symm w) v)

lemma normLap_apply (G : SimpleGraph V) (i j : V) :
    normLap G i j = (√(dg G i))⁻¹ * ((if i = j then dg G i else 0) -
      (if G.Adj i j then 1 else 0)) * (√(dg G j))⁻¹ := by
  simp only [normLap, invSqrtDeg, Matrix.diagonal_mul, Matrix.mul_diagonal, dg,
    SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]

lemma normLap_comap (e : V ≃ W) (G : SimpleGraph V) :
    normLap (G.comap e.symm) = reindex e e (normLap G) := by
  ext w w'
  simp only [reindex_apply, submatrix_apply, normLap_apply, dg_comap, SimpleGraph.comap_adj,
    e.symm.injective.eq_iff]

lemma ofFn_getD {m : ℕ} (f : Fin m → ℝ) (k : ℕ) (hk : k < m) :
    (List.ofFn f).getD k 0 = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem lambda2_comap (e : V ≃ W) (G : SimpleGraph V) :
    lambda2 (G.comap e.symm) = lambda2 G := by
  have hc : Fintype.card W = Fintype.card V := (Fintype.card_congr e).symm
  have hcp : (normLap (G.comap e.symm)).charpoly = (normLap G).charpoly := by
    rw [normLap_comap, charpoly_reindex]
  have hL : List.ofFn (normLap_isHermitian (G.comap e.symm)).eigenvalues₀ =
      List.ofFn (normLap_isHermitian G).eigenvalues₀ := by
    rw [← (normLap_isHermitian (G.comap e.symm)).sort_roots_charpoly_eq_eigenvalues₀,
      ← (normLap_isHermitian G).sort_roots_charpoly_eq_eigenvalues₀, hcp]
  by_cases h : 2 ≤ Fintype.card V
  · have h' : 2 ≤ Fintype.card W := by omega
    rw [lambda2_eq _ h', lambda2_eq _ h]
    unfold lam2
    rw [← ofFn_getD (normLap_isHermitian (G.comap e.symm)).eigenvalues₀ (Fintype.card W - 2)
      (by omega), ← ofFn_getD (normLap_isHermitian G).eigenvalues₀ (Fintype.card V - 2)
      (by omega), hL, hc]
  · have h' : ¬ 2 ≤ Fintype.card W := by omega
    simp [lambda2, h, h']

omit [Fintype V] [Fintype W] in
lemma compl_comap (e : V ≃ W) (G : SimpleGraph V) :
    (G.comap e.symm)ᶜ = Gᶜ.comap e.symm := by
  ext u v
  simp [SimpleGraph.compl_adj, SimpleGraph.comap_adj, e.symm.injective.eq_iff]

end NormalizedNordhausGaddum
