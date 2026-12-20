import Conjectures.CliqueFreePackingParameterScale

/-!
# The packing theorem from local adjustments alone

Every numerical condition of the iteration is verified here for
large degree, uniformly before the first stopping time. The remaining
hypothesis specifies local multiplier and drop operations.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Filter
open scoped Classical
noncomputable section

variable {A g d p : ℝ} {r : ℕ}

namespace ParameterScale

variable (h : ParameterScale A g d)
include h

theorem weight : 1/d^(3/4:ℝ) = basePower d^(-6000:ℤ) := by
  rw [basePower_zpow h.hd,one_div,← rpow_neg h.hd.le]
  norm_num

theorem base_pos : 0 < basePower d := by linarith only [h.scale]

theorem order_pos : 0 < (orderAt g d:ℝ) :=
  lt_of_lt_of_le (zpow_pos h.base_pos _) h.k_lo

theorem weight_le : 1/d^(3/4:ℝ) ≤ 1 := by
  rw [h.weight]
  exact (PowerBound.exact_pow h.scale (-6000)).unit (by decide)

theorem threshold : 1+log d/8 ≤ log ((orderAt g d:ℝ)*(1/d^(3/4:ℝ))) := by
  have low : basePower d^(1998:ℤ) ≤ (orderAt g d:ℝ)*(1/d^(3/4:ℝ)) :=
    lower_mul h.scale h.k_lo h.weight.ge
  have hl := log_le_log (zpow_pos h.base_pos _) low
  rw [log_zpow,basePower,log_rpow h.hd] at hl
  push_cast at hl
  linarith only [hl,h.load]

theorem uniform : 1/(orderAt g d:ℝ) ≤ 1/d^(3/4:ℝ) := by
  rw [div_le_iff₀ h.order_pos,mul_comm]
  have low : basePower d^(1998:ℤ) ≤ (orderAt g d:ℝ)*(1/d^(3/4:ℝ)) :=
    lower_mul h.scale h.k_lo h.weight.ge
  have hx : 1 ≤ basePower d := by linarith only [h.scale]
  exact le_trans (by simpa only [zpow_zero] using
    zpow_le_zpow_right₀ hx (show (0:ℤ) ≤ 1998 by decide)) low

theorem log_cost :
    log ((orderAt g d:ℝ)*(16*upper A (log d)*(1/d^(3/4:ℝ)))) ≤ log d := by
  have h₁ : PowerBound (basePower d) 8001 (orderAt g d) :=
    ⟨h.scale,h.order_pos.le,h.k_hi⟩
  have h₂ : PowerBound (basePower d) 1 16 := .constant h.scale (by norm_num) (by norm_num)
  have h₃ : PowerBound (basePower d) 1 (upper A (log d)) :=
    ⟨h.scale,zero_le_one.trans h.small,by rw [zpow_one]; exact h.upper_le⟩
  have h₄ := PowerBound.exact_pow h.scale (-6000)
  have pos := h.order_pos
  have mult := zero_lt_one.trans_le h.small
  have hp := h.hd
  refine log_le_log (by positivity) ?_
  rw [h.weight]
  have eq : basePower d ^ (8000:ℤ) = d := by rw [basePower_zpow h.hd]; norm_num
  exact (h₁.mul ((h₂.mul h₃).mul h₄)).lower eq.le (by decide)

theorem step_scale (lo : 1/(log d)^4 < p) (hi : p ≤ 1) :
    StepScale (basePower d) (orderAt g d) (d^(-(1/40):ℝ)) p (log d) (1/d^(3/4:ℝ))
      (upper A (log d)) ((log d)^4) (supportCap (log d)) (log d)
      ((d^(-(1/40):ℝ))^(3/2:ℝ)) := by
  have hp : 0 < log d := by linarith only [h.load]
  have hb := pow_le_pow_left₀ hp.le h.log_le 4
  refine ⟨h.scale,h.k_lo,h.k_hi,?_,?_,h.weight,?_,hi,by linarith only [h.load],
    h.log_le,h.small,h.upper_le,by positivity,?_,h.support,h.support_le,
    hp.le,h.log_le,h.threshold,h.log_cost⟩
  · rw [basePower_zpow h.hd]
    norm_num
  · rw [basePower_zpow h.hd,← rpow_mul h.hd.le]
    norm_num
  · rw [zpow_neg,← one_div]
    exact le_trans (one_div_le_one_div_of_le (by positivity) hb) lo.le
  exact hb

theorem scalar : ScalarBounds A g d := by
  refine ⟨h.uniform,h.weight_le,?_⟩
  intro p lo hi
  exact ⟨_,_,_,_,_,_,_,(h.step_scale lo hi).numerical h.radius_le h.count h.count_le⟩

end ParameterScale

theorem packing_of_adjustments (hA : 0 ≤ A) (hg : 1 ≤ g)
    (adjust : ∀ᶠ Λ : ℝ in atTop, LocalAdjustments r A g Λ) :
    ∀ᶠ d : ℝ in atTop, Packing r (1000*exp (2*(g+1))) d :=
  conditional_packing hg adjust ((parameter_scale hA hg).mono fun _ h => h.scalar)

end
end CliqueFreePacking.Drift
