import Conjectures.ABSSRowsTiny

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section



open Real Filter

theorem budget : ∀ᶠ d : ℝ in atTop, ∀ B p : ℝ, d^(1.8:ℝ) ≤ B → B ≤ d^6 →
    d^(-0.01:ℝ)/2 ≤ p → p ≤ d^(-0.01:ℝ) →
    Budget B d p (d^(0.0001:ℝ)) ⌊d^(0.005:ℝ)⌋₊ := by
  filter_upwards [Label.growth,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.09)).eventually_ge_atTop 1024]
    with d growth large
  obtain ⟨base,wide,cheap⟩ := growth
  intro B p low high lo _
  have hd : 1 ≤ d := by linarith
  have dp : 0 < d := by linarith
  have bp : 0 < B := lt_of_lt_of_le (by positivity) low
  have pp : 0 < p := lt_of_lt_of_le (by positivity) lo
  obtain ⟨pos,upper,lower⟩ := Label.size_range dp wide
  have hb : 0 < ⌊d^(0.005:ℝ)⌋₊ := by exact_mod_cast pos
  have xp : 1024 ≤ d^(0.1:ℝ) :=
    large.trans (rpow_le_rpow_of_exponent_le hd (by norm_num))
  have cap := upper.trans (rpow_le_rpow_of_exponent_le hd (by norm_num : (0.005:ℝ) ≤ 0.1))
  obtain ⟨m,M⟩ := width_bounds hd large low high lo
  have result := affordable xp bp pp hb cap m M (tiny_price hd lower cheap)
  rw [show (d^(0.1:ℝ))^10 = d by rw [← rpow_mul_natCast dp.le]; norm_num] at result
  exact result
end
end ABSS.Rows
