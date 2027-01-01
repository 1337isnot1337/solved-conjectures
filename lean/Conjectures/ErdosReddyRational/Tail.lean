import Conjectures.ErdosReddyRational.Factor
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Tail integrals of a power asymptotic

`tendsto_tail`: integrating from infinity carries a power asymptotic over with the exponent lowered
by one, also in the presence of an oscillating term `a cos (x ^ ρ)`. Repeated use gives (23).
-/

open Complex Set MeasureTheory Filter Metric
open scoped Real Topology

namespace ErdosReddyRational

/-- Integration by parts for the oscillating tail. -/
lemma abs_integral_rpow_mul_cos_le {β ρ x : ℝ} (hβ : 1 < β) (hρ : 0 < ρ) (hx : 0 < x) :
    |∫ t in Ioi x, t ^ (-β) * Real.cos (t ^ ρ)| ≤ 2 / ρ * x ^ (1 - β - ρ) := by
  set c := 1 - β - ρ with hc
  have hc0 : c < 0 := by linarith
  have hce : -β - ρ = c - 1 := by rw [hc]; ring
  have hid : ∀ h : ℝ → ℝ, Measurable h → (∀ t, |h t| ≤ 1) → ∀ e : ℝ, e < -1 →
      IntegrableOn (fun t => t ^ e * h t) (Ioi x) := by
    intro h hm hh e he
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt he hx)
      ((measurable_id.pow_const e).mul hm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t ^ e := Real.rpow_nonneg (hx.trans ht).le _
    rw [norm_mul, Real.norm_of_nonneg ht0]
    exact mul_le_of_le_one_right ht0 (hh t)
  have h1 : IntegrableOn (fun t => t ^ (-β) * Real.cos (t ^ ρ)) (Ioi x) :=
    hid _ (Real.measurable_cos.comp (measurable_id.pow_const ρ))
      (fun t => Real.abs_cos_le_one _) _ (by linarith)
  have h2 : IntegrableOn (fun t => t ^ (c - 1) * Real.sin (t ^ ρ)) (Ioi x) :=
    hid _ (Real.measurable_sin.comp (measurable_id.pow_const ρ))
      (fun t => Real.abs_sin_le_one _) _ (by linarith)
  set F : ℝ → ℝ := fun t => t ^ c * Real.sin (t ^ ρ) / ρ with hF
  have hderiv : ∀ t ∈ Ici x, HasDerivAt F
      (t ^ (-β) * Real.cos (t ^ ρ) + c / ρ * (t ^ (c - 1) * Real.sin (t ^ ρ))) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht
    have d1 := Real.hasDerivAt_rpow_const (x := t) (p := c) (Or.inl ht0.ne')
    have d2 := (Real.hasDerivAt_rpow_const (x := t) (p := ρ) (Or.inl ht0.ne')).sin
    have e : t ^ (-β) = t ^ c * t ^ (ρ - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; rw [hc]; ring
    refine ((d1.mul d2).div_const ρ).congr_deriv ?_
    rw [e]
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => t ^ c / ρ) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have ht0 : 0 ≤ t ^ c := Real.rpow_nonneg ht.le _
      rw [hF, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg ht0, abs_of_pos hρ]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right ht0 (Real.abs_sin_le_one _)) hρ.le
    · have h := (tendsto_rpow_neg_atTop (neg_pos.2 hc0)).div_const ρ
      simpa only [neg_neg, zero_div] using h
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (h1.add (h2.const_mul _)) hlim
  rw [integral_add h1 (h2.const_mul _), integral_const_mul] at hftc
  have h3 : |∫ t in Ioi x, t ^ (c - 1) * Real.sin (t ^ ρ)| ≤ x ^ c / (-c) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      (integrableOn_Ioi_rpow_of_lt (by linarith : c - 1 < -1) hx) ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t ^ (c - 1) := Real.rpow_nonneg (hx.trans ht).le _
      rw [norm_mul, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_right ht0 (Real.abs_sin_le_one _)
    · rw [integral_Ioi_rpow_of_lt (by linarith) hx, sub_add_cancel, div_neg, neg_div]
  have h4 : |F x| ≤ x ^ c / ρ := by
    have ht0 : 0 ≤ x ^ c := Real.rpow_nonneg hx.le _
    rw [hF, abs_div, abs_mul, abs_of_nonneg ht0, abs_of_pos hρ]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right ht0 (Real.abs_sin_le_one _)) hρ.le
  have h5 : |c / ρ * ∫ t in Ioi x, t ^ (c - 1) * Real.sin (t ^ ρ)| ≤ x ^ c / ρ := by
    rw [abs_mul, abs_div, abs_of_neg hc0, abs_of_pos hρ]
    refine (mul_le_mul_of_nonneg_left h3 (div_nonneg (neg_nonneg.2 hc0.le) hρ.le)).trans
      (le_of_eq ?_)
    have : c ≠ 0 := hc0.ne
    field_simp
  have h6 : ∫ t in Ioi x, t ^ (-β) * Real.cos (t ^ ρ)
      = -F x - c / ρ * ∫ t in Ioi x, t ^ (c - 1) * Real.sin (t ^ ρ) := by
    linarith
  rw [h6, show 2 / ρ * x ^ c = x ^ c / ρ + x ^ c / ρ by ring]
  refine (abs_sub _ _).trans (add_le_add ?_ h5)
  rwa [abs_neg]

/-- The tail integral of a power asymptotic with an oscillating term. -/
lemma tendsto_tail {g : ℝ → ℝ} {β ρ a L : ℝ} (hβ : 1 < β) (hρ : 0 < ρ)
    (hg : ContinuousOn g (Ici 0))
    (hl : Tendsto (fun x => x ^ β * g x - a * Real.cos (x ^ ρ)) atTop (𝓝 L)) :
    IntegrableOn g (Ioi 0) ∧
      Tendsto (fun x => x ^ (β - 1) * ∫ t in Ioi x, g t) atTop (𝓝 (L / (β - 1))) := by
  have hβ0 : 0 < β - 1 := by linarith
  set e : ℝ → ℝ := fun x => x ^ β * g x - a * Real.cos (x ^ ρ) - L with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h := hl.sub_const L
    rwa [sub_self] at h
  have hdec : ∀ t : ℝ, 0 < t → g t
      = L * t ^ (-β) + a * (t ^ (-β) * Real.cos (t ^ ρ)) + t ^ (-β) * e t := by
    intro t ht
    have h1 : t ^ (-β) * t ^ β = 1 := by rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    simp only [he]
    linear_combination (-g t) * h1
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((he0.eventually (Metric.ball_mem_nhds 0 one_pos)).and
    (eventually_ge_atTop 1))
  have hX1 : 1 ≤ X := (hX X le_rfl).2
  have hX0 : 0 < X := by linarith
  have htail : IntegrableOn g (Ioi X) := by
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by linarith : -β < -1) hX0).const_mul
      (|L| + |a| + 1)) ((hg.mono fun t ht => (hX0.trans ht).le).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hX0.trans ht
    have htp : 0 ≤ t ^ (-β) := Real.rpow_nonneg ht0.le _
    have h1 := (hX t ht.le).1
    rw [dist_zero_right, Real.norm_eq_abs] at h1
    have h2 : g t = t ^ (-β) * (L + a * Real.cos (t ^ ρ) + e t) := by rw [hdec t ht0]; ring
    rw [h2, Real.norm_eq_abs, abs_mul, abs_of_nonneg htp, mul_comm _ (t ^ (-β))]
    refine mul_le_mul_of_nonneg_left ((abs_add_three _ _ _).trans
      (add_le_add (add_le_add le_rfl ?_) h1.le)) htp
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hint : IntegrableOn g (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hX0.le]
    exact ((hg.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self).union htail
  refine ⟨hint, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε * (β - 1) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hosc : Tendsto (fun x : ℝ => |a| * (2 / ρ) * x ^ (-ρ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hρ).const_mul (|a| * (2 / ρ))
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (he0.eventually (Metric.ball_mem_nhds 0 hδ0))
  filter_upwards [hosc.eventually (gt_mem_nhds (half_pos hε)), eventually_ge_atTop (max X Y)]
    with x hx hxm
  have hxX : X ≤ x := le_trans (le_max_left _ _) hxm
  have hxY : Y ≤ x := le_trans (le_max_right _ _) hxm
  have hx0 : 0 < x := lt_of_lt_of_le hX0 hxX
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-β)) (Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hx0
  have hcos : IntegrableOn (fun t : ℝ => t ^ (-β) * Real.cos (t ^ ρ)) (Ioi x) := by
    refine Integrable.mono' hpow ((measurable_id.pow_const _).mul
      (Real.measurable_cos.comp (measurable_id.pow_const ρ))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htp : 0 ≤ t ^ (-β) := Real.rpow_nonneg (hx0.trans ht).le _
    rw [norm_mul, Real.norm_of_nonneg htp]
    exact mul_le_of_le_one_right htp (Real.abs_cos_le_one _)
  have hI : ∫ t in Ioi x, t ^ (-β) = x ^ (1 - β) / (β - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hx0, show -β + 1 = 1 - β by ring,
      show β - 1 = -(1 - β) by ring, div_neg, neg_div]
  have hg' : IntegrableOn g (Ioi x) := hint.mono_set (Ioi_subset_Ioi hx0.le)
  have hsum : IntegrableOn (fun t => L * t ^ (-β) + a * (t ^ (-β) * Real.cos (t ^ ρ))) (Ioi x) :=
    (hpow.const_mul L).add (hcos.const_mul a)
  have herr : IntegrableOn (fun t => t ^ (-β) * e t) (Ioi x) := by
    refine (hg'.sub hsum).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [hdec t (hx0.trans ht)]; ring
  have hsplit : ∫ t in Ioi x, g t = L * (x ^ (1 - β) / (β - 1))
      + a * (∫ t in Ioi x, t ^ (-β) * Real.cos (t ^ ρ)) + ∫ t in Ioi x, t ^ (-β) * e t := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => hdec t (hx0.trans ht),
      integral_add hsum herr, integral_add (hpow.const_mul L) (hcos.const_mul a),
      integral_const_mul, integral_const_mul, hI]
  have herrb : |∫ t in Ioi x, t ^ (-β) * e t| ≤ δ * (x ^ (1 - β) / (β - 1)) := by
    rw [← Real.norm_eq_abs, ← hI, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hpow.const_mul δ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htp : 0 ≤ t ^ (-β) := Real.rpow_nonneg (hx0.trans ht).le _
    have h1 := hY t (hxY.trans ht.le)
    rw [dist_zero_right] at h1
    rw [norm_mul, Real.norm_of_nonneg htp, mul_comm δ]
    exact mul_le_mul_of_nonneg_left h1.le htp
  have hp : x ^ (β - 1) * x ^ (1 - β) = 1 := by
    rw [← Real.rpow_add hx0, show β - 1 + (1 - β) = 0 by ring, Real.rpow_zero]
  have hq : x ^ (β - 1) * x ^ (1 - β - ρ) = x ^ (-ρ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hxp : 0 ≤ x ^ (β - 1) := Real.rpow_nonneg hx0.le _
  have hfin : x ^ (β - 1) * (∫ t in Ioi x, g t) - L / (β - 1)
      = x ^ (β - 1) * (a * (∫ t in Ioi x, t ^ (-β) * Real.cos (t ^ ρ)))
        + x ^ (β - 1) * ∫ t in Ioi x, t ^ (-β) * e t := by
    rw [hsplit]
    linear_combination (L / (β - 1)) * hp
  have b1 : |x ^ (β - 1) * (a * (∫ t in Ioi x, t ^ (-β) * Real.cos (t ^ ρ)))|
      ≤ |a| * (2 / ρ) * x ^ (-ρ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hxp]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (abs_integral_rpow_mul_cos_le hβ hρ hx0) (abs_nonneg a)) hxp).trans (le_of_eq ?_)
    rw [← hq]; ring
  have b2 : |x ^ (β - 1) * ∫ t in Ioi x, t ^ (-β) * e t| ≤ ε / 2 := by
    rw [abs_mul, abs_of_nonneg hxp]
    refine (mul_le_mul_of_nonneg_left herrb hxp).trans (le_of_eq ?_)
    have h : x ^ (β - 1) * (δ * (x ^ (1 - β) / (β - 1))) = δ / (β - 1) := by
      linear_combination (δ / (β - 1)) * hp
    rw [h, hδ]
    field_simp
  rw [Real.dist_eq, hfin]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ |a| * (2 / ρ) * x ^ (-ρ) + ε / 2 := add_le_add b1 b2
    _ < ε := by linarith

/-- An exponential growth bound of order `ρ`. -/
def ExpBound (ρ : ℝ) (G : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ z, ‖G z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ ρ))

lemma ExpBound.of_le_add {ρ K : ℝ} {G H : ℂ → ℂ} (hρ : 0 < ρ) (hG : ExpBound ρ G) (hK : 0 ≤ K)
    (h : ∀ z, ∀ M : ℝ, (∀ w, ‖w‖ ≤ ‖z‖ → ‖G w‖ ≤ M) → ‖H z‖ ≤ K + ‖z‖ * M) :
    ExpBound ρ H := by
  obtain ⟨C, hC⟩ := hG
  set C' := max C 0 with hC'
  refine ⟨C' + Real.log (K + 1) + (ρ⁻¹ + 1), fun z => ?_⟩
  set r := ‖z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrp : 0 ≤ r ^ ρ := Real.rpow_nonneg hr0 _
  have hM : ∀ w, ‖w‖ ≤ r → ‖G w‖ ≤ Real.exp (C' * (1 + r ^ ρ)) := by
    intro w hw
    refine (hC w).trans (Real.exp_le_exp.2 ?_)
    refine mul_le_mul (le_max_left _ _) (add_le_add le_rfl
      (Real.rpow_le_rpow (norm_nonneg _) hw hρ.le)) ?_ (le_max_right _ _)
    have := Real.rpow_nonneg (norm_nonneg w) ρ
    linarith
  refine (h z _ hM).trans ?_
  have h1 : r + 1 ≤ Real.exp ((ρ⁻¹ + 1) * (1 + r ^ ρ)) := by
    have hi : 0 ≤ ρ⁻¹ := (inv_pos.2 hρ).le
    have hl : Real.log (r + 1) ≤ 1 + r ^ ρ / ρ := by
      rcases le_total r 1 with h1 | h1
      · have h2 := Real.log_le_sub_one_of_pos (show 0 < r + 1 by linarith)
        have h3 : 0 ≤ r ^ ρ / ρ := div_nonneg hrp hρ.le
        linarith
      · have h2 : Real.log (r + 1) ≤ Real.log (2 * r) :=
          Real.log_le_log (by linarith) (by linarith)
        rw [Real.log_mul two_ne_zero (by linarith)] at h2
        have h3 := Real.log_le_rpow_div hr0 hρ
        have h4 := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
        linarith
    conv_lhs => rw [← Real.exp_log (show 0 < r + 1 by linarith)]
    refine Real.exp_le_exp.2 (hl.trans ?_)
    rw [div_eq_inv_mul]
    nlinarith [mul_nonneg hi hrp]
  have h2 : 1 ≤ Real.exp (C' * (1 + r ^ ρ)) :=
    Real.one_le_exp (mul_nonneg (le_max_right _ _) (by linarith))
  have h3 : K + 1 ≤ Real.exp (Real.log (K + 1) * (1 + r ^ ρ)) := by
    conv_lhs => rw [← Real.exp_log (by linarith : (0 : ℝ) < K + 1)]
    refine Real.exp_le_exp.2 (le_mul_of_one_le_right (Real.log_nonneg (by linarith)) (by linarith))
  rw [add_mul, add_mul, Real.exp_add, Real.exp_add]
  set E := Real.exp (C' * (1 + r ^ ρ))
  calc K + r * E ≤ (K + 1) * (r + 1) * E := by
        nlinarith [mul_nonneg hK hr0, mul_nonneg (mul_nonneg hK hr0) (sub_nonneg.2 h2),
          mul_nonneg hK (sub_nonneg.2 h2)]
    _ ≤ Real.exp (Real.log (K + 1) * (1 + r ^ ρ)) * Real.exp ((ρ⁻¹ + 1) * (1 + r ^ ρ)) * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul h3 h1 (by linarith) (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = _ := by ring

end ErdosReddyRational
