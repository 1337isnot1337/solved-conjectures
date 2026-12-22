import Conjectures.MooreSpectrumMatrix

/-! Removing two orthogonal directions from a real symmetric spectrum
does not require either of their eigenvalues to be simple. -/

namespace MooreGap.Bi
open Finset Matrix Spectrum
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

theorem pick (h : A.IsHermitian) {w : V → ℝ} (ne : w ≠ 0) :
    ∃ i, (w ⬝ᵥ column h i) ≠ 0 := by
  by_contra! zero
  let U : Matrix V V ℝ := h.eigenvectorUnitary
  have kill : star U *ᵥ w = 0 := by
    funext i
    simp only [Matrix.star_eq_conjTranspose,mulVec_apply_eq_sum,conjTranspose_apply,star_trivial]
    exact (dotProduct_comm _ _).trans (zero i)
  have iden : U * star U = 1 := Unitary.coe_mul_star_self _
  have bad := congrArg (fun x => U *ᵥ x) kill
  simp only [mulVec_mulVec,iden,one_mulVec,mulVec_zero] at bad
  exact ne bad

omit [DecidableEq V] in
theorem equal (h : A.IsHermitian) {w x : V → ℝ} {b a : ℝ}
    (ew : A *ᵥ w = b • w) (ex : A *ᵥ x = a • x) (ne : w ⬝ᵥ x ≠ 0) : a = b := by
  have tr := Matrix.isHermitian_iff_isSymm.mp h
  have eq := dotProduct_transpose_mulVec A w x
  rw [tr,ex,ew,dotProduct_smul,dotProduct_smul,dotProduct_comm x w] at eq
  exact mul_right_cancel₀ ne eq

theorem adjust (h : A.IsHermitian) {w : V → ℝ} {b : ℝ}
    (ew : A *ᵥ w = b • w) {i j : V} (hi : w ⬝ᵥ column h i ≠ 0) (ne : j ≠ i) :
    ∃ x : V → ℝ, A *ᵥ x = h.eigenvalues j • x ∧ w ⬝ᵥ x = 0 ∧ x ≠ 0 := by
  let a := w ⬝ᵥ column h i
  let c := w ⬝ᵥ column h j
  refine ⟨a • column h j - c • column h i,?_,?_,?_⟩
  · rw [mulVec_sub,mulVec_smul,mulVec_smul,eigen,eigen,smul_sub,smul_comm a]
    by_cases zero : c = 0
    · rw [zero,zero_smul,zero_smul,smul_zero]
    rw [equal h ew (eigen h i) hi,equal h ew (eigen h j) zero,smul_comm c]
  · rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm a c)
  · intro eq
    have lift (t : V) :
        star (h.eigenvectorUnitary : Matrix V V ℝ) *ᵥ column h t = Pi.single t 1 :=
      h.star_eigenvectorUnitary_mulVec t
    have bad := congrArg (fun x => star (h.eigenvectorUnitary : Matrix V V ℝ) *ᵥ x) eq
    simp only [mulVec_sub,mulVec_smul,lift,mulVec_zero] at bad
    exact hi (by simpa [Pi.single_apply,ne,a] using congrFun bad j)

end
end MooreGap.Bi
