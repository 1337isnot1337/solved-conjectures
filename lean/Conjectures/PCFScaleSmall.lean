import Conjectures.PCFScaleLogs

/-! First choose the block parameter. Then every sufficiently large
reciprocal denominator satisfies the logarithmic estimates. -/

namespace PCF
open Real Filter

namespace Parameters

theorem small :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/100 ∧ 1000000*(a+2*a*exp 2000000) ≤ 1/1000 := by
  let d := 1000000*(1+2*exp 2000000)
  have hd : 0 < d := by unfold d; positivity
  let a := min (1/100) ((1/1000)/d)
  have bound : a*d ≤ 1/1000 := (le_div_iff₀ hd).mp (min_le_right _ _)
  refine ⟨a,by unfold a; positivity,min_le_left _ _,?_⟩
  unfold d at bound
  linarith only [bound]

theorem eventual_size : ∀ᶠ x : ℝ in atTop, Size x⁻¹ := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  have bound := isLittleO_log_id_atTop.bound (show 0 < log 2 / 10240 by positivity)
  have large := tendsto_log_atTop.eventually (eventually_ge_atTop (2 * log 1000))
  filter_upwards [eventually_ge_atTop 10000,bound,large] with x big est high
  have hx : 0 < x := by linarith
  rw [Real.norm_eq_abs,id_eq,Real.norm_eq_abs,abs_of_pos hx] at est
  refine ⟨inv_pos.mpr hx,?_,?_,?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) big
  · simpa only [log_inv,neg_neg] using high
  have ratio : log x / x ≤ log 2 / 10240 := (div_le_iff₀ hx).mpr ((le_abs_self _).trans est)
  rw [log_inv]
  rw [div_eq_inv_mul] at ratio
  linarith only [ratio]

theorem choose {a : ℝ} (ha : 0 < a) :
    ∃ k : ℕ, 0 < k ∧ Size (k:ℝ)⁻¹ ∧ (k:ℝ)⁻¹ ≤ a^2/32 := by
  have b : 0 < a^2/32 := by positivity
  have cond : ∀ᶠ k : ℕ in atTop, 0 < k ∧ Size (k:ℝ)⁻¹ ∧ (k:ℝ)⁻¹ ≤ a^2/32 := by
    have t := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [eventually_gt_atTop 0,t.eventually eventual_size,
      t.eventually (eventually_ge_atTop (a^2/32)⁻¹)] with k hk h1 h2
    exact ⟨hk,h1,(inv_le_comm₀ (by positivity) b).mpr h2⟩
  exact cond.exists

end Parameters
end PCF
