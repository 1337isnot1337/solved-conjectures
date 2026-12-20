import Conjectures.FourierEnergyBasic

/-! Scalar estimates for sampling. The parameter u stands for jρ,
and one cutoff works simultaneously for all j ≥ 2. -/

namespace FourierDim.Energy
open Real
noncomputable section

def probability (s u : ℝ) := s^(-0.5-u)

variable {s u : ℝ}

theorem admissible (one : 1 ≤ s) (hu : 0.0005 ≤ u) :
    0 ≤ probability s u ∧ probability s u ≤ 1 := by
  have pos : 0 < s := by linarith
  exact ⟨rpow_nonneg pos.le _,rpow_le_one_of_one_le_of_nonpos one (by linarith)⟩

theorem small (one : 1 ≤ s) (large : 18 ≤ s^(0.00025:ℝ)) (hu : 0.0005 ≤ u) :
    2*s^(0.50025:ℝ)*probability s u ≤ 1 := by
  have pos : 0 < s := by linarith
  have e : 2*s^(0.50025:ℝ)*probability s u*s^(0.00025:ℝ) ≤ 2 := by
    rw [probability,mul_assoc,mul_assoc,← rpow_add pos,← rpow_add pos]
    exact mul_le_of_le_one_right (by norm_num)
      (rpow_le_one_of_one_le_of_nonpos one (by linarith))
  have nn : 0 ≤ 2*s^(0.50025:ℝ)*probability s u := by unfold probability; positivity
  linarith only [e,mul_le_mul_of_nonneg_left large nn]

theorem enough (one : 1 ≤ s) (large : 18 ≤ s^(0.00025:ℝ)) (hu : 0.0005 ≤ u)
    {m : ℝ} (high : s^(1.00025+2*u) ≤ m + 2*s) :
    16 ≤ m*(probability s u)^2 := by
  have pos : 0 < s := by linarith
  have e : s*(probability s u)^2 ≤ 1 := by
    rw [probability,← rpow_mul_natCast pos.le,mul_comm,← rpow_add_one pos.ne']
    apply rpow_le_one_of_one_le_of_nonpos one
    norm_num
    linarith
  have eq : s^(1.00025+2*u)*(probability s u)^2 = s^(0.00025:ℝ) := by
    rw [probability,← rpow_mul_natCast pos.le,← rpow_add pos]
    congr 1
    push_cast
    ring
  linarith only [e,eq,large,mul_le_mul_of_nonneg_right high (sq_nonneg (probability s u))]

theorem mean_cost (pos : 0 < s) (u : ℝ) :
    4*s^(0.50025:ℝ)*(s*probability s u) = 4*s^(1.00025-u) := by
  rw [probability,mul_comm s,← rpow_add_one pos.ne',mul_assoc,← rpow_add pos]
  congr 2
  ring

end
end FourierDim.Energy
