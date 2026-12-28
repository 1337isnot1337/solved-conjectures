import Definitions.Def_Prove2MeErdosReveszNewSite

open Filter Topology

namespace Prove2MeErdosReveszNewSite.Records

/-- Above the initial values the scale dominates the logarithm. -/
theorem scale_top (d : ℕ) (hd : 3 ≤ d) : Tendsto (waitScale d) atTop atTop := by
  have hlog : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < (d : ℝ) - 2 := by linarith
  have he : (d : ℝ) / (d - 2 : ℝ) = 2 / (d - 2 : ℝ) + 1 := by
    field_simp
    ring
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [hlog.eventually_gt_atTop 1] with k hk
  have hpos := lt_trans zero_lt_one hk
  have hlogpos := Real.log_pos hk
  simp only [waitScale, Real.rpow_eq_pow, he, Real.rpow_add_one hpos.ne']
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogpos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hlogpos.le
    (Real.log_le_self hpos.le) (div_nonneg (by norm_num) hden.le)) hpos.le

private lemma log_ratio {x y : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hxy : ∀ᶠ k in atTop, x k ≤ y k ∧ y k ≤ 2 * x k) :
    Tendsto (fun k => Real.log (y k) / Real.log (x k)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k => Real.log 2 / Real.log (x k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hx)
  have h1 : Tendsto (fun k => Real.log 2 / Real.log (x k) + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using h0.add_const 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
  · filter_upwards [hx.eventually_gt_atTop 1, hxy] with k hk h
    exact (one_le_div (Real.log_pos hk)).2 (Real.log_le_log (zero_lt_one.trans hk) h.1)
  · filter_upwards [hx.eventually_gt_atTop 1, hxy] with k hk h
    have hpos := zero_lt_one.trans hk
    have hb := Real.log_le_log (hpos.trans_le h.1) h.2
    rw [Real.log_mul (by norm_num) hpos.ne'] at hb
    rw [div_le_iff₀ (Real.log_pos hk), add_mul, div_mul_cancel₀ _ (Real.log_pos hk).ne', one_mul]
    exact hb

/-- Logarithmic and iterated logarithmic factors both have relative change
tending to zero on any interval between a time and its double. -/
theorem scale_ratio (d : ℕ) (hd : 3 ≤ d) (u v : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (huv : ∀ᶠ k in atTop, u k ≤ v k ∧ v k ≤ 2 * u k) :
    Tendsto (fun k => waitScale d (v k) / waitScale d (u k)) atTop (𝓝 1) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < (d : ℝ) - 2 := by linarith
  have hxu : Tendsto (fun k => (u k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hu
  have hxy : ∀ᶠ k in atTop, (u k : ℝ) ≤ v k ∧ (v k : ℝ) ≤ 2 * u k := by
    filter_upwards [huv] with k h
    exact_mod_cast h
  have hlog : Tendsto (fun k => Real.log (u k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hxu
  have hlogs : ∀ᶠ k in atTop, Real.log (u k : ℝ) ≤ Real.log (v k : ℝ) ∧
      Real.log (v k : ℝ) ≤ 2 * Real.log (u k : ℝ) := by
    filter_upwards [hxu.eventually_gt_atTop 2, hxy] with k hk h
    have hp : 0 < (u k : ℝ) := lt_trans (by norm_num) hk
    have hb := Real.log_le_log (hp.trans_le h.1) h.2
    rw [Real.log_mul (by norm_num) hp.ne'] at hb
    exact ⟨Real.log_le_log hp h.1, by linarith [Real.log_le_log (by norm_num) hk.le]⟩
  have hnum := (log_ratio hxu hxy).rpow_const (p := (d : ℝ) / (d - 2 : ℝ))
    (.inr (div_nonneg (by positivity) hden.le))
  have hbot := (log_ratio hlog hlogs).rpow_const (p := 2 / (d - 2 : ℝ))
    (.inr (div_nonneg (by norm_num) hden.le))
  rw [Real.one_rpow] at hnum hbot
  have hlim := hnum.div hbot one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 1, hlogs] with k hk h
  have hp := zero_lt_one.trans hk
  simp only [Pi.div_apply, waitScale, Real.rpow_eq_pow]
  rw [Real.div_rpow (hp.le.trans h.1) hp.le,
    Real.div_rpow (Real.log_pos (hk.trans_le h.1)).le (Real.log_pos hk).le,
    div_div_div_comm]

end Prove2MeErdosReveszNewSite.Records
