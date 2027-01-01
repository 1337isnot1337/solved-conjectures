import Conjectures.PlanarShortWindows.Curve
import Conjectures.PlanarShortWindows.Conditional

/-! # Consequences at the critical scale, and several windows at once -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}

/-- The limiting growth exponent at the critical scale. -/
lemma crv_div {e u : ℝ} (hu : 0 < u) : max (1 - e / u ^ 2) 0 = crv e u / u := by
  rw [crv_eq hu, mul_div_cancel_left₀ _ hu.ne']

/-- At `m = ⌊exp (u √(log n))⌋` the exponent `log (1 + F) / log m` tends in law to `(1 - E/u²)₊`. -/
theorem exponent_law [l.IsCountablyGenerated] (hD : DPRZ) (hn : Tendsto n l atTop) {u : ℝ} (hu : 0 < u) :
    TendstoInDistribution (fun i ω => Real.log (1 + F (n i) (win (n i) u) ω) / Real.log (win (n i) u)) l
      (fun e => max (1 - e / u ^ 2) 0) (fun _ => W) (expMeasure 1) := by
  have h1 : TendstoInDistribution (fun i ω => max (1 - En' (n i) ω / u ^ 2) 0) l
      (fun e => max (1 - e / u ^ 2) 0) (fun _ => W) (expMeasure 1) :=
    (En'_law hn).continuous_comp (g := fun e : ℝ => max (1 - e / u ^ 2) 0) (by fun_prop)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 (tim_of_prob fun ε hε => ?_) fun i =>
    ((dep_F (n i) (win (n i) u)).comp fun k : ℕ => Real.log (1 + k) / Real.log (win (n i) u)).measurable.aemeasurable
  have h2 : Tendsto (fun i => √(Real.log (n i)) / Real.log (win (n i) u)) l (𝓝 u⁻¹) := by
    refine ((win_log hn hu).inv₀ hu.ne').congr fun i => ?_
    rw [inv_div]
  have h3 := curve_point hD hn hu (show 0 < ε * u / 4 by positivity)
  refine squeeze_zero' (Eventually.of_forall fun i => measureReal_nonneg) ?_ h3
  have hH : Tendsto (fun i => Real.log (n i)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hui : u⁻¹ < 2 * u⁻¹ := by
    have : 0 < u⁻¹ := by positivity
    linarith
  filter_upwards [h2.eventually_lt_const hui,
    (Metric.tendsto_nhds.1 h2) (ε / (4 * u)) (by positivity), hH.eventually_gt_atTop 0,
    (win_win hn hu).L_top.eventually_gt_atTop 0] with i h4 h5 h6 h7
  refine measureReal_mono fun ω hω => ?_
  have h8 : ε ≤ |Real.log (1 + F (n i) (win (n i) u) ω) / Real.log (win (n i) u) - max (1 - En' (n i) ω / u ^ 2) 0| := hω
  change ε * u / 4 ≤ |_|
  by_contra h9
  rw [not_le] at h9
  set q := √(Real.log (n i)) / Real.log (win (n i) u) with hq
  set y := Real.log (1 + F (n i) (win (n i) u) ω) / √(Real.log (n i)) with hy
  set c := crv (En' (n i) ω) u with hc
  have hs : 0 < √(Real.log (n i)) := Real.sqrt_pos.2 h6
  have hq0 : 0 < q := by positivity
  have h10 : Real.log (1 + F (n i) (win (n i) u) ω) / Real.log (win (n i) u) = q * y := by
    rw [hq, hy]; field_simp
  have hE : 0 ≤ En' (n i) ω := by unfold En'; positivity
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcu : c ≤ u := by
    have : 0 ≤ En' (n i) ω / u := by positivity
    exact max_le (by linarith) hu.le
  rw [h10, crv_div hu, show q * y - c / u = q * (y - c) + (q - u⁻¹) * c by ring] at h8
  have h11 : |q * (y - c)| < ε / 2 := by
    rw [abs_mul, abs_of_pos hq0]
    have : q * |y - c| ≤ 2 * u⁻¹ * |y - c| := mul_le_mul_of_nonneg_right h4.le (abs_nonneg _)
    have h12 : 2 * u⁻¹ * |y - c| < 2 * u⁻¹ * (ε * u / 4) := mul_lt_mul_of_pos_left h9 (by positivity)
    have h13 : 2 * u⁻¹ * (ε * u / 4) = ε / 2 := by field_simp; norm_num
    linarith
  have h14 : |(q - u⁻¹) * c| ≤ ε / 4 := by
    rw [abs_mul, abs_of_nonneg hc0]
    have h15 : |q - u⁻¹| < ε / (4 * u) := h5
    refine (mul_le_mul h15.le hcu hc0 (by positivity)).trans (le_of_eq (by field_simp))
  linarith [abs_add_le (q * (y - c)) ((q - u⁻¹) * c)]

/-- The distribution function of the limiting exponent, at positive arguments. -/
theorem exponent_cdf [l.IsCountablyGenerated] (hD : DPRZ) (hn : Tendsto n l atTop) {u : ℝ} (hu : 0 < u) {x : ℝ}
    (hx : 0 < x) :
    Tendsto (fun i => Pr {ω | Real.log (1 + F (n i) (win (n i) u) ω) / Real.log (win (n i) u) ≤ x}) l
      (𝓝 (Real.exp (-(u ^ 2 * max 0 (1 - x))))) := by
  have hm : Measurable fun e : ℝ => max (1 - e / u ^ 2) 0 := by fun_prop
  have h0 : expMeasure 1 ((fun e : ℝ => max (1 - e / u ^ 2) 0) ⁻¹' frontier (Iic x)) = 0 := by
    have h1 : (fun e : ℝ => max (1 - e / u ^ 2) 0) ⁻¹' frontier (Iic x) ⊆ {u ^ 2 * (1 - x)} := by
      intro e he
      rw [frontier_Iic] at he
      have h2 : max (1 - e / u ^ 2) 0 = x := he
      rcases max_choice (1 - e / u ^ 2) 0 with h3 | h3
      · rw [h3] at h2; rw [mem_singleton_iff, ← h2]; field_simp; ring
      · rw [h3] at h2; linarith
    refine measure_mono_null h1 ?_
    unfold expMeasure gammaMeasure
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  have h1 := dist_prob (exponent_law hD hn hu) (fun i =>
    ((dep_F (n i) (win (n i) u)).comp fun k : ℕ => Real.log (1 + k) / Real.log (win (n i) u)).measurable)
    hm (measurableSet_Iic (a := x)) h0
  have h2 : (expMeasure 1).real ((fun e : ℝ => max (1 - e / u ^ 2) 0) ⁻¹' Iic x) =
      Real.exp (-(u ^ 2 * max 0 (1 - x))) := by
    rcases le_total 1 x with h3 | h3
    · rw [max_eq_left (by linarith), mul_zero, neg_zero, Real.exp_zero]
      have h4 : (fun e : ℝ => max (1 - e / u ^ 2) 0) ⁻¹' Iic x =ᵐ[expMeasure 1] univ := by
        have h5 : (expMeasure 1).real (Iic 0) = 0 := by rw [exp_Iic le_rfl]; simp
        have h6 : ∀ᵐ e ∂(expMeasure 1), e ∉ Iic (0 : ℝ) := measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h5)
        refine eventuallyEqSet_iff.2 (h6.mono fun e he => ⟨fun _ => mem_univ _, fun _ => ?_⟩)
        have h7 : 0 < e := not_le.1 he
        change max (1 - e / u ^ 2) 0 ≤ x
        have : 0 ≤ e / u ^ 2 := by positivity
        exact max_le (by linarith) (by linarith)
      rw [measureReal_congr h4, probReal_univ]
    · rw [max_eq_right (by linarith)]
      have h4 : (fun e : ℝ => max (1 - e / u ^ 2) 0) ⁻¹' Iic x = (Iio (u ^ 2 * (1 - x)))ᶜ := by
        ext e
        simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_Iio, not_lt, max_le_iff, hx.le, and_true]
        rw [sub_le_comm, le_div_iff₀ (by positivity), mul_comm]
      have h5 : Iio (u ^ 2 * (1 - x)) =ᵐ[expMeasure 1] Iic (u ^ 2 * (1 - x)) := by
        unfold expMeasure gammaMeasure
        exact (withDensity_absolutelyContinuous _ _).ae_eq Iio_ae_eq_Iic
      rw [h4, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_congr h5,
        exp_Iic (mul_nonneg (by positivity) (by linarith))]; ring
  rw [h2] at h1
  exact h1

/-- At `m = ⌊exp √(log n)⌋` the probability of no discovery tends to `1/e`. -/
theorem zero_critical [l.IsCountablyGenerated] (hD : DPRZ) (hn : Tendsto n l atTop) :
    Tendsto (fun i => Pr {ω | F (n i) (win (n i) 1) ω = 0}) l (𝓝 (Real.exp (-1))) := by
  have hW := win_win hn one_pos
  have hH := hW.H_top
  have h1 := (positive_law hD hW).mul (((Real.continuous_exp.tendsto _).comp (win_sq hn one_pos).neg).const_sub 1)
  have h2 := h1.const_sub 1
  rw [one_pow, one_mul, sub_sub_cancel] at h2
  refine h2.congr' ?_
  filter_upwards [hW.L_sq_pos] with i hi
  have h3 : 1 - Real.exp (-(Real.log (win (n i) 1) ^ 2 / Real.log (n i))) ≠ 0 :=
    sub_ne_zero.2 ((Real.exp_lt_one_iff.2 (neg_lt_zero.2 hi)).ne).symm
  simp only [Function.comp_apply]
  rw [div_mul_cancel₀ _ h3]
  have h4 : {ω | 0 < F (n i) (win (n i) 1) ω} = {ω | F (n i) (win (n i) 1) ω = 0}ᶜ := by
    ext ω; exact Nat.pos_iff_ne_zero
  rw [h4, Pr_compl ((dep_F (n i) (win (n i) 1)).comp fun k => k = 0).measurableSet, sub_sub_cancel]

/-- At `m = ⌊exp √(log n)⌋` the probability of more than `√m` discoveries tends to `1 - e^{-1/2}`. -/
theorem many_critical [l.IsCountablyGenerated] (hD : DPRZ) (hn : Tendsto n l atTop) :
    Tendsto (fun i => Pr {ω | √(win (n i) 1) < F (n i) (win (n i) 1) ω}) l (𝓝 (1 - Real.exp (-(1 / 2)))) := by
  have hW := win_win hn one_pos
  have hcdf : ∀ x : ℝ, 0 < x → x < 1 → Tendsto (fun i => Pr {ω | x < Real.log (1 + F (n i) (win (n i) 1) ω) /
      Real.log (win (n i) 1)}) l (𝓝 (1 - Real.exp (-(1 - x)))) := by
    intro x hx hx1
    have h1 := (exponent_cdf hD hn one_pos hx).const_sub 1
    rw [one_pow, one_mul, max_eq_right (by linarith)] at h1
    refine h1.congr fun i => ?_
    rw [← Pr_compl ((dep_F (n i) (win (n i) 1)).comp fun k : ℕ =>
      Real.log (1 + k) / Real.log (win (n i) 1) ≤ x).measurableSet]
    refine congrArg Pr (Set.ext fun ω => ?_)
    simp only [mem_compl_iff, mem_ofPred_eq, not_le]
  have hsq : ∀ i, 0 < win (n i) 1 → √(win (n i) 1 : ℝ) = Real.exp (1 / 2 * Real.log (win (n i) 1)) := fun i hi => by
    have hi0 : (0 : ℝ) < win (n i) 1 := by exact_mod_cast hi
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hi0, mul_comm]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hc : Tendsto (fun δ : ℝ => 1 - Real.exp (-(1 - (1 / 2 + δ)))) (𝓝[>] 0) (𝓝 (1 - Real.exp (-(1 / 2)))) := by
      have : Continuous fun δ : ℝ => 1 - Real.exp (-(1 - (1 / 2 + δ))) := by fun_prop
      have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      norm_num at h1 ⊢; exact h1
    have hd : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) (1 / 2) :=
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)
    obtain ⟨δ, h1, h2, h3⟩ := ((hc.eventually_const_lt ha).and hd).exists
    filter_upwards [(hcdf (1 / 2 + δ) (by linarith) (by linarith)).eventually_const_lt h1,
      hW.m_top.eventually_gt_atTop 0, hW.L_top.eventually_gt_atTop 0,
      (hW.L_top.const_mul_atTop h2).eventually_ge_atTop (Real.log 2)] with i h4 h5 h6 h7
    refine h4.trans_le (Pr_mono fun ω hω => ?_)
    have h8 : 1 / 2 + δ < Real.log (1 + F (n i) (win (n i) 1) ω) / Real.log (win (n i) 1) := hω
    rw [lt_div_iff₀ h6, Real.lt_log_iff_exp_lt (by positivity), add_mul, Real.exp_add, ← hsq i h5] at h8
    have h9 : 2 ≤ Real.exp (δ * Real.log (win (n i) 1)) := by
      rw [← Real.log_le_iff_le_exp two_pos]; exact h7
    have h10 : 1 ≤ √(win (n i) 1 : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast h5)
    have h11 := mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ √(win (n i) 1 : ℝ))
    change √(win (n i) 1 : ℝ) < _
    linarith
  · have h1 := hcdf (1 / 2) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
    filter_upwards [h1.eventually_lt_const ha, hW.m_top.eventually_gt_atTop 0,
      hW.L_top.eventually_gt_atTop 0] with i h4 h5 h6
    refine lt_of_le_of_lt (Pr_mono fun ω hω => ?_) h4
    have h8 : √(win (n i) 1 : ℝ) < F (n i) (win (n i) 1) ω := hω
    change (1 / 2 : ℝ) < Real.log (1 + F (n i) (win (n i) 1) ω) / Real.log (win (n i) 1)
    rw [lt_div_iff₀ h6, Real.lt_log_iff_exp_lt (by positivity), ← hsq i h5]; linarith

/-! ### Finite lists of windows -/

variable {κ' : Type*} [Finite κ'] {m : κ' → ι → ℕ}

/-- Equation (1) holds simultaneously for finitely many windows at the same `n`. -/
theorem size_law_list [l.IsCountablyGenerated] (hD : DPRZ) (h : ∀ k, Win l n (m k)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => Pr {ω | ∃ k, ε ≤ |Real.log (1 + F (n i) (m k i) ω) / Real.log (m k i) -
      max (1 - Real.log (n i) * En' (n i) ω / Real.log (m k i) ^ 2) 0|}) l (𝓝 0) :=
  Pr_exists fun k => size_law hD (h k) hε

/-- The comparison of the zero events holds simultaneously for finitely many critical windows. -/
theorem critical_zero_list [l.IsCountablyGenerated] (hD : DPRZ) (h : ∀ k, Win l n (m k)) {a : κ' → ℝ}
    (ha0 : ∀ k, 0 < a k) (ha : ∀ k, Tendsto (fun i => Real.log (m k i) ^ 2 / Real.log (n i)) l (𝓝 (a k))) :
    Tendsto (fun i => Pr {ω | ∃ k, ¬ (F (n i) (m k i) ω = 0 ↔ a k < En' (n i) ω)}) l (𝓝 0) :=
  Pr_exists fun k => critical_zero hD (h k) (ha0 k) (ha k)

/-- Equation (2) holds simultaneously for finitely many windows. -/
theorem ratio_law_list [l.IsCountablyGenerated] (h : ∀ k, Win l n (m k))
    (ha : ∀ k, Tendsto (fun i => Real.log (m k i) ^ 2 / Real.log (n i)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => Pr {ω | ∃ k, ε ≤ |Real.log (m k i) / Real.log (n i) *
      Real.log (R (n i) (m k i) ω / max (F (n i) (m k i) ω : ℝ) 1) - En' (n i) ω|}) l (𝓝 0) :=
  Pr_exists fun k => ratio_law (h k) (ha k) hε

end PlanarShortWindows
