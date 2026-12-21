import Conjectures.MooreSpectrumBasic
import Mathlib.Analysis.Matrix.Spectrum

/-! Choose a principal index by testing the eigenbasis against the constant
vector. The eigenvalue d may occur more than once. -/

namespace MooreGap.Spectrum
open Finset Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

def column (h : A.IsHermitian) (i : V) : V → ℝ := fun v => h.eigenvectorBasis i v

def mass (h : A.IsHermitian) (i : V) : ℝ := ∑ v, column h i v

theorem eigen (h : A.IsHermitian) (i : V) :
    A *ᵥ column h i = h.eigenvalues i • column h i := h.mulVec_eigenvectorBasis i

theorem anchor [Nonempty V] (h : A.IsHermitian) : ∃ i, mass h i ≠ 0 := by
  by_contra! zero
  let U : Matrix V V ℝ := h.eigenvectorUnitary
  have kill : star U *ᵥ (1 : V → ℝ) = 0 := by
    funext i
    simp only [Matrix.star_eq_conjTranspose,mulVec_apply_eq_sum,conjTranspose_apply,
      star_trivial,Pi.one_apply,mul_one]
    exact zero i
  have iden : U * star U = 1 := Unitary.coe_mul_star_self _
  have bad := congrArg (fun x => U *ᵥ x) kill
  simp only [mulVec_mulVec,iden,one_mulVec,mulVec_zero] at bad
  exact one_ne_zero bad

theorem mass_eigen (h : A.IsHermitian) {d : ℝ} (rows : ∀ u, ∑ v, A u v = d)
    (i : V) (hi : mass h i ≠ 0) : h.eigenvalues i = d := by
  have tr := (Matrix.isHermitian_iff_isSymm.mp h)
  have cols (v : V) : ∑ u, A u v = d := by
    calc
      _ = ∑ u, Aᵀ u v := by rw [tr]
      _ = _ := rows v
  apply mul_right_cancel₀ hi
  calc
    _ = ∑ u, (A *ᵥ column h i) u := by
      rw [eigen,mass,mul_sum]
      rfl
    _ = _ := by
      simp only [mulVec_apply_eq_sum]
      rw [sum_comm]
      simp only [← sum_mul,cols,← mul_sum,mass]

end
end MooreGap.Spectrum
