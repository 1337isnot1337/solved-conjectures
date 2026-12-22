import Conjectures.MooreSpectrumMatrix

/-! Polynomial detector for the complement of a kernel. -/

namespace MooreGap.Kernel
open Matrix Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def H (C : Matrix V V ℝ) (M : ℝ) (L : ℕ) :=
  1 - (1 - (M^2)⁻¹ • (C*C)) ^ L

def weight (M : ℝ) (L : ℕ) (x : ℝ) := 1 - (1 - x^2/M^2)^L

theorem weight_zero (M : ℝ) (L : ℕ) : weight M L 0 = 0 := by simp [weight]

theorem weight_bounds {M x : ℝ} (hm : 1 ≤ M) (L : ℕ) (hx : |x| ≤ M) :
    0 ≤ weight M L x ∧ weight M L x ≤ 1 := by
  have pos : 0 < M := by linarith
  have hi : 0 ≤ 1 - x^2/M^2 := sub_nonneg.mpr
    ((div_le_one (pow_pos pos _)).mpr (sq_le_sq.mpr (hx.trans (le_abs_self _))))
  have lo : 1 - x^2/M^2 ≤ 1 := sub_le_self _ (by positivity)
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hi lo),sub_le_self _ (pow_nonneg hi _)⟩

theorem power {C : Matrix V V ℝ} {v : V → ℝ} {x : ℝ}
    (ev : C *ᵥ v = x • v) (L : ℕ) : (C^L) *ᵥ v = x^L • v := by
  induction L with
  | zero => rw [pow_zero,pow_zero,one_mulVec,one_smul]
  | succ L ih =>
    rw [pow_succ,← mulVec_mulVec,ev,mulVec_smul,ih,smul_smul,pow_succ']

theorem mul_H {C : Matrix V V ℝ} {v : V → ℝ} {x : ℝ}
    (ev : C *ᵥ v = x • v) (M : ℝ) (L : ℕ) :
    H C M L *ᵥ v = weight M L x • v := by
  have step : (1 - (M^2)⁻¹ • (C*C)) *ᵥ v = (1 - x^2/M^2) • v := by
    rw [sub_mulVec,one_mulVec,smul_mulVec,← sq,power ev,smul_smul,← div_eq_inv_mul,
      sub_smul,one_smul]
  rw [H,weight,sub_mulVec,one_mulVec,power step,sub_smul,one_smul]

end
end MooreGap.Kernel
