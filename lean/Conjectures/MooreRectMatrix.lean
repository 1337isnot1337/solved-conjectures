import Conjectures.MooreRectBasic
import Conjectures.MooreJointMatrix

/-! Align the signs of a walk polynomial with a real orthogonal matrix. -/

namespace MooreGap.Rect
open Matrix Finset Spectrum
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem signs {A : Matrix V V ℝ} (h : A.IsHermitian) (z : ℝ) :
    ∃ B : Matrix V V ℝ, star B * B = 1 ∧
      Matrix.trace (B * (Walk.P z A 3 + Walk.P z A 2)) =
        ∑ i, |Roots.F z 3 (h.eigenvalues i)| := by
  let f (i : V) := Roots.F z 3 (h.eigenvalues i)
  let s (i : V) : ℝ := if 0 ≤ f i then 1 else -1
  let U : Matrix V V ℝ := h.eigenvectorUnitary
  let D := diagonal s
  have unit : star U * U = 1 := Unitary.coe_star_mul_self _
  have unit' : U * star U = 1 := Unitary.coe_mul_star_self _
  have sd : star D = D := by
    ext i j
    by_cases e : i = j
    · subst j
      simp
    · simp [D,e,Ne.symm e]
  have dd : D * D = 1 := by
    rw [show D = diagonal s from rfl,diagonal_mul_diagonal,diagonal_eq_one]
    funext i
    change s i * s i = 1
    unfold s
    split <;> norm_num
  let B := U * D * star U
  have ev (i : V) : B *ᵥ column h i = s i • column h i := by
    have eig : star U *ᵥ column h i = Pi.single i 1 := h.star_eigenvectorUnitary_mulVec i
    have act : U *ᵥ Pi.single i 1 = column h i := h.eigenvectorUnitary_mulVec i
    rw [show B = U * D * star U from rfl,← mulVec_mulVec,eig,← mulVec_mulVec,
      show D = diagonal s from rfl,diagonal_mulVec_single]
    have scale : Pi.single i (s i * 1) = s i • (Pi.single i 1 : V → ℝ) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    rw [scale,mulVec_smul,act]
  refine ⟨B,?_,Joint.trace h ?_⟩
  · unfold B
    simp only [star_mul,star_star,sd,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ _ U,unit,Matrix.mul_one,Matrix.mul_assoc U D D,dd,
      Matrix.mul_one,unit']
  · intro i
    have mul : (Walk.P z A 3 + Walk.P z A 2) *ᵥ column h i = f i • column h i :=
      mul_ball (eigen h i) z 3
    rw [← mulVec_mulVec,mul,mulVec_smul,ev,smul_smul]
    change (f i * s i) • column h i = |f i| • column h i
    unfold s
    split
    next pos => rw [abs_of_nonneg pos,mul_one]
    next neg => rw [abs_of_neg (lt_of_not_ge neg),mul_neg_one]

end
end MooreGap.Rect
