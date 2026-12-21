import Conjectures.MooreJointBasic

/-! Trace, rank and characteristic polynomial of a matrix diagonal
in the given orthonormal eigenbasis. -/

namespace MooreGap.Joint
open Finset Matrix Spectrum Polynomial
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {A B : Matrix V V ℝ} {f : V → ℝ}

theorem conjugate (h : A.IsHermitian)
    (ev : ∀ i, B *ᵥ column h i = f i • column h i) :
    ∃ U : Matrix V V ℝ, B = U * diagonal f * star U ∧
      diagonal f = star U * B * U ∧ star U * U = 1 := by
  let U : Matrix V V ℝ := h.eigenvectorUnitary
  have calcU : B * U = U * diagonal f := by
    ext v i
    rw [mul_diagonal,mul_comm (U v i)]
    exact congrFun (ev i) v
  have uu : U * star U = 1 := Unitary.coe_mul_star_self _
  have u : star U * U = 1 := Unitary.coe_star_mul_self _
  exact ⟨U,by rw [← calcU,Matrix.mul_assoc,uu,Matrix.mul_one],
    by rw [Matrix.mul_assoc,calcU,← Matrix.mul_assoc,u,Matrix.one_mul],u⟩

theorem trace (h : A.IsHermitian)
    (ev : ∀ i, B *ᵥ column h i = f i • column h i) : Matrix.trace B = ∑ i, f i := by
  obtain ⟨U,eq,_,u⟩ := conjugate h ev
  rw [eq,trace_mul_comm,← Matrix.mul_assoc,u,Matrix.one_mul,trace_diagonal]

theorem rank (h : A.IsHermitian)
    (ev : ∀ i, B *ᵥ column h i = f i • column h i) :
    B.rank = (univ.filter fun i => f i ≠ 0).card := by
  obtain ⟨U,eq,eq',_⟩ := conjugate h ev
  have r : B.rank = (diagonal f).rank := by
    apply le_antisymm
    · rw [eq]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    · rw [eq']
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  rw [r,rank_diagonal,Fintype.card_subtype]

theorem charpoly (h : A.IsHermitian)
    (ev : ∀ i, B *ᵥ column h i = f i • column h i)
    (integ : ∀ i j, ∃ n : ℤ, B i j = (n:ℝ)) :
    ∃ p : ℤ[X], p.Monic ∧ (p.map (Int.castRingHom ℝ)).Splits ∧
      (p.map (Int.castRingHom ℝ)).roots = univ.val.map f := by
  choose g eq using integ
  let D : Matrix V V ℤ := Matrix.of g
  have lift : D.charpoly.map (Int.castRingHom ℝ) = B.charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
    ext i j
    exact (eq i j).symm
  obtain ⟨U,he,_,u⟩ := conjugate h ev
  have roots : B.charpoly.roots = univ.val.map f := by
    rw [he,charpoly_mul_comm,← Matrix.mul_assoc,u,Matrix.one_mul,charpoly_diagonal]
    simpa [Function.comp_def] using roots_multiset_prod_X_sub_C (univ.val.map f)
  refine ⟨D.charpoly,D.charpoly_monic,?_,by rw [lift,roots]⟩
  rw [lift,splits_iff_card_roots,roots,Multiset.card_map,← Finset.card_def,
    card_univ,Matrix.charpoly_natDegree_eq_dim]

end
end MooreGap.Joint
