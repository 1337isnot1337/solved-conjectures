import Conjectures.MooreJointTerms

/-! A simple principal eigenvalue fixes its eigenvector direction. -/

namespace MooreGap.Joint
open Finset Matrix Spectrum EvenWalk Bi
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}

theorem align (h : A.IsHermitian) {w : V → ℝ} {b q : ℝ}
    (ew : A *ᵥ w = b • w) (eq : B *ᵥ w = q • w) {i : V}
    (hi : w ⬝ᵥ column h i ≠ 0) (simple : ∀ j, j ≠ i → h.eigenvalues j ≠ b) :
    B *ᵥ column h i = q • column h i := by
  let U : Matrix V V ℝ := h.eigenvectorUnitary
  let a := w ⬝ᵥ column h i
  have aux : star U *ᵥ w = a • (star U *ᵥ column h i) := by
    rw [show star U *ᵥ column h i = Pi.single i 1 from h.star_eigenvectorUnitary_mulVec i]
    funext j
    have e : (star U *ᵥ w) j = w ⬝ᵥ column h j := by
      simp only [Matrix.star_eq_conjTranspose,mulVec_apply_eq_sum,conjTranspose_apply,star_trivial]
      exact dotProduct_comm _ _
    by_cases ne : j = i
    · subst j
      simp [e,a]
    · have z : w ⬝ᵥ column h j = 0 := by
        by_contra nz
        exact simple j ne (equal h ew (eigen h j) nz)
      simp [e,z,ne]
  have iden : U * star U = 1 := Unitary.coe_mul_star_self _
  have wc := congrArg (fun x => U *ᵥ x) aux
  simp only [mulVec_smul,mulVec_mulVec,iden,one_mulVec] at wc
  rw [wc,mulVec_smul,smul_comm q] at eq
  funext v
  exact mul_left_cancel₀ hi (congrFun eq v)

end
end MooreGap.Joint
