import Conjectures.ABSSNumClock

namespace ABSS
open Real Filter
noncomputable section

theorem horizon : ∀ᶠ d : ℝ in atTop, ∃ T : ℕ,
    d^(-0.01:ℝ)/2 ≤ (1-d^(-0.09:ℝ))^T ∧ (1-d^(-0.09:ℝ))^T ≤ d^(-0.01:ℝ) ∧
    (T:ℝ)*(100*d^(-0.135:ℝ)*(d^(0.0001:ℝ))^2) ≤ (d^(-0.01:ℝ)/2)^3/100000 := by
  filter_upwards [Numeric.large] with d h
  obtain ⟨T,time,lo,hi⟩ := h.stopping
  refine ⟨T,lo,hi,?_⟩
  have dp := h.pos
  have t : (T:ℝ) ≤ 2*d^(0.095:ℝ) := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ d^(0.095:ℝ) by positivity)
    exact (Nat.cast_le.mpr time).trans (by linarith only [e,h.one (a:=0.095) (by norm_num)])
  refine (mul_le_mul_of_nonneg_right t (by positivity)).trans ?_
  rw [div_pow,← rpow_mul_natCast dp.le,← rpow_mul_natCast dp.le]
  have bound : 160000000 * (d^(0.095:ℝ) * d^(-0.135:ℝ) * d^((0.0001:ℝ)*(2:ℕ))) ≤
      d^((-0.01:ℝ)*(3:ℕ)) := by
    rw [← rpow_add dp,← rpow_add dp]
    exact h.absorb (by norm_num) (by norm_num)
  linarith only [bound]

end
end ABSS
