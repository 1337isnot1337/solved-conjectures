import Conjectures.FastJLTwoSides
import Conjectures.FastJLCompression

/-! A single choice of scale absorbs all constants, independently of the data. -/
namespace FastJL
open Real
noncomputable section

variable {z N k r m : ℕ}

theorem penalty_small (hk : 0 < k) (hz : 400+16*sideCost m ≤ (z:ℝ))
    (hn : N = k*z^64) (hr : r = k*z^32) :
    penalty N k r m ((z:ℝ)⁻¹) ≤ (z:ℝ)⁻¹/2 := by
  let c := sideCost m
  have hs : 1 ≤ c := side_ge m
  have hc : 0 < c := by linarith
  have hz₀ : 0 < (z:ℝ) := by linarith [side_ge m]
  have ht := payment hs hk hz hn hr
  calc
    _ = 4*c*exp (2*budget N k + -(((z:ℝ)⁻¹)^2*r/2)) := by
      rw [penalty,leak,exp_add]
      unfold c
      ring
    _ ≤ 4*c*exp (-(8*c*z)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
    _ = 4*c/exp (8*c*z) := by rw [exp_neg,div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_le_iff₀ (exp_pos _)]
      field_simp
      linarith [add_one_le_exp (c*z*8)]

def allowance (m : ℕ) := 2*bothCost m
def floorSize (m : ℕ) := 400+16*sideCost m + allowance m

theorem allowance_ge (m : ℕ) : 1 ≤ allowance m := by
  unfold allowance
  linarith [both_ge m]
theorem floorSize_ge (m : ℕ) : 4 ≤ floorSize m := by
  unfold floorSize
  linarith [side_ge m,allowance_ge m]
theorem floorSize_payment (m : ℕ) : 400+16*sideCost m ≤ floorSize m := by
  unfold floorSize
  linarith [allowance_ge m]

theorem pay_step {ρ : ℝ} (hp : 0 ≤ ρ) (hs : floorSize m * ρ ≤ 1) :
    bothCost m * (allowance m*ρ^2 + ρ) ≤ allowance m * ρ := by
  have hm : allowance m*ρ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hp) hs
    unfold floorSize
    linarith [side_ge m]
  have ht : allowance m*ρ^2 + ρ ≤ 2*ρ := by nlinarith [mul_le_mul_of_nonneg_right hm hp]
  exact (mul_le_mul_of_nonneg_left ht (by linarith [both_ge m] : 0 ≤ bothCost m)).trans_eq
    (by unfold allowance; ring)

theorem risk_step {ρ : ℝ} (hp : 0 ≤ ρ) (hs : floorSize m * ρ ≤ 1) :
    ρ/2 + (ρ^2+ρ^2) ≤ ρ := by
  have h := mul_le_mul_of_nonneg_right (floorSize_ge m) hp
  nlinarith

end
end FastJL
