import Conjectures.PlanarShortWindows.TailLaw
import Mathlib.MeasureTheory.Integral.Gamma

/-! # Moments of the count

Equation (12) of the written proof. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-! ### A layer-cake formula -/

lemma exp_tail_int {p : ℝ} (hp : 0 < p) (c : ℝ) :
    IntegrableOn (fun t : ℝ => p * Real.exp (-(p * t))) (Ioi c) ∧
      ∫ t in Ioi c, p * Real.exp (-(p * t)) = Real.exp (-(p * c)) := by
  have h1 := integrableOn_exp_mul_Ioi (show -p < 0 by linarith) c
  have h2 := integral_exp_mul_Ioi (show -p < 0 by linarith) c
  simp only [neg_mul] at h1 h2
  refine ⟨h1.const_mul p, ?_⟩
  rw [integral_const_mul, h2]; field_simp

lemma layer_point {p x : ℝ} (hp : 0 < p) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ^ p = ∫ t in Ioi (0 : ℝ), (if Real.exp (-t) ≤ x then p * Real.exp (-(p * t)) else 0) := by
  rcases h0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hp.ne']
    simp only [not_le.2 (Real.exp_pos _), ite_false, integral_zero]
  · have h2 : ∀ t : ℝ, Real.exp (-t) ≤ x ↔ -Real.log x ≤ t := fun t => by
      rw [← Real.le_log_iff_exp_le h]; constructor <;> intro <;> linarith
    simp only [h2]
    have h3 : 0 ≤ -Real.log x := by linarith [Real.log_nonpos h0 h1]
    have h4 : (fun t : ℝ => if -Real.log x ≤ t then p * Real.exp (-(p * t)) else 0) =
        (Ici (-Real.log x)).indicator fun t => p * Real.exp (-(p * t)) := by
      ext t; simp [indicator_apply]
    rw [h4, setIntegral_indicator measurableSet_Ici]
    have h5 : ∫ t in Ioi 0 ∩ Ici (-Real.log x), p * Real.exp (-(p * t)) =
        ∫ t in Ioi (-Real.log x), p * Real.exp (-(p * t)) := by
      refine setIntegral_congr_set (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [Measure.ae_ne volume (-Real.log x)] with t ht
      exact ⟨fun h => lt_of_le_of_ne h.2 (Ne.symm ht), fun h => ⟨h3.trans_lt h, mem_Ici.2 (le_of_lt h)⟩⟩
    rw [h5, (exp_tail_int hp _).2, Real.rpow_def_of_pos h]; congr 1; ring

/-- **Layer cake** in the exponential scale. -/
lemma layer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (h0 : ∀ ω, 0 ≤ X ω) (h1 : ∀ ω, X ω ≤ 1) {p : ℝ} (hp : 0 < p) :
    ∫ ω, X ω ^ p ∂μ = ∫ t in Ioi (0 : ℝ), p * Real.exp (-(p * t)) * μ.real {ω | Real.exp (-t) ≤ X ω} := by
  have hm : MeasurableSet {q : Ω × ℝ | Real.exp (-q.2) ≤ X q.1} :=
    measurableSet_le (by fun_prop) (hX.comp measurable_fst)
  have hi : Integrable (fun q : Ω × ℝ => if Real.exp (-q.2) ≤ X q.1 then p * Real.exp (-(p * q.2)) else 0)
      (μ.prod (volume.restrict (Ioi 0))) := by
    have h2 : Integrable (fun q : Ω × ℝ => p * Real.exp (-(p * q.2))) (μ.prod (volume.restrict (Ioi 0))) :=
      (exp_tail_int hp 0).1.comp_snd μ
    refine (h2.indicator hm).congr (ae_of_all _ fun q => ?_)
    simp [indicator_apply]
  calc ∫ ω, X ω ^ p ∂μ = ∫ ω, (∫ t in Ioi (0 : ℝ), (if Real.exp (-t) ≤ X ω then p * Real.exp (-(p * t)) else 0)) ∂μ :=
        integral_congr_ae (ae_of_all _ fun ω => layer_point hp (h0 ω) (h1 ω))
    _ = ∫ t in Ioi (0 : ℝ), ∫ ω, (if Real.exp (-t) ≤ X ω then p * Real.exp (-(p * t)) else 0) ∂μ :=
        integral_integral_swap hi
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        have h3 : MeasurableSet {ω | Real.exp (-t) ≤ X ω} := measurableSet_le measurable_const hX
        have h4 : (fun ω => if Real.exp (-t) ≤ X ω then p * Real.exp (-(p * t)) else 0) =
            {ω | Real.exp (-t) ≤ X ω}.indicator fun _ => p * Real.exp (-(p * t)) := by
          ext ω; simp [indicator_apply]
        beta_reduce
        rw [h4, integral_indicator_const _ h3, smul_eq_mul, mul_comm]

lemma lin_exp_int {p : ℝ} (hp : 0 < p) (a : ℝ) :
    IntegrableOn (fun t : ℝ => p * Real.exp (-(p * t)) * (a + t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), p * Real.exp (-(p * t)) * (a + t) = a + 1 / p := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hp
  have h2 : IntegrableOn (fun t : ℝ => t ^ ((2 : ℝ) - 1) * Real.exp (-(p * t))) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at h1
    have : 0 < (1 / p) ^ (2 : ℝ) * Real.Gamma 2 := mul_pos (by positivity) (Real.Gamma_pos_of_pos two_pos)
    linarith
  have h3 : ∀ t : ℝ, t ^ ((2 : ℝ) - 1) = t := fun t => by norm_num
  simp only [h3] at h1 h2
  have h4 := exp_tail_int hp 0
  have h5 : (fun t : ℝ => p * Real.exp (-(p * t)) * (a + t)) =
      fun t => a * (p * Real.exp (-(p * t))) + p * (t * Real.exp (-(p * t))) := by ext t; ring
  rw [h5]
  have h6 : IntegrableOn (fun t : ℝ => a * (p * Real.exp (-(p * t)))) (Ioi 0) := h4.1.const_mul a
  have h7 : IntegrableOn (fun t : ℝ => p * (t * Real.exp (-(p * t)))) (Ioi 0) := h2.const_mul p
  refine ⟨h6.add h7, ?_⟩
  rw [integral_add h6 h7, integral_const_mul a, h4.2, integral_const_mul p, h1, mul_zero, neg_zero, Real.exp_zero]
  have h8 : Real.Gamma 2 = 1 := by
    have h := Real.Gamma_nat_eq_factorial 1
    rw [Nat.cast_one, one_add_one_eq_two] at h; rw [h]; simp
  rw [h8, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- A tail bound gives a moment bound. -/
lemma moment_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (h0 : ∀ ω, 0 ≤ X ω) (h1 : ∀ ω, X ω ≤ 1) {p : ℝ} (hp : 0 < p) {C : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → μ.real {ω | Real.exp (-t) ≤ X ω} ≤ C * (1 + t)) :
    ∫ ω, X ω ^ p ∂μ ≤ C * (1 + 1 / p) := by
  rw [layer hX h0 h1 hp, ← (lin_exp_int hp 1).2, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) ((lin_exp_int hp 1).1.const_mul C) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  have := mul_le_mul_of_nonneg_left (h t (le_of_lt ht)) (show 0 ≤ p * Real.exp (-(p * t)) by positivity)
  beta_reduce; linarith

/-! ### The moments -/

variable {ι : Type*} {l : Filter ι} {n m : ι → ℕ}

/-- The fraction of new sites. -/
noncomputable def frac (n m : ℕ) (ω : Steps) : ℝ := (F n m ω : ℝ) / R n m ω

lemma frac_nonneg (n m : ℕ) (ω : Steps) : 0 ≤ frac n m ω := by unfold frac; positivity

lemma F_le_R (n m : ℕ) (ω : Steps) : F n m ω ≤ R n m ω := by
  refine Finset.card_le_card (Finset.sdiff_subset.trans ?_)
  exact Finset.image_subset_image (Finset.Icc_subset_Icc_left (Nat.le_succ n))

lemma frac_le_one (n m : ℕ) (ω : Steps) : frac n m ω ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast F_le_R n m ω) (Nat.cast_nonneg _)

lemma dep_frac (n m : ℕ) : Dep (n + m) (frac n m) := fun ω ω' h => by
  unfold frac; rw [dep_F n m ω ω' h, dep_R n m ω ω' h]

/-- Averaging the conditional tail bound. -/
lemma tail_bound (h : Win l n m) : ∀ᶠ i in l, ∀ t : ℝ, 0 ≤ t →
    Pr {ω | Real.exp (-t) ≤ frac (n i) (m i) ω} ≤ 129 * (Real.log (m i) / Real.log (n i)) * (1 + t) := by
  filter_upwards [cond_tail_time h] with i hi t ht
  have h1 := PP_rng_le (m i) (Q := fun V ω => Big t V (unv V (n i) ω))
    (fun V => ((dep_unv V (n i)).comp fun T => Big t V T).measurableSet)
    (f := fun _ => 129 * (Real.log (m i) / Real.log (n i)) * (1 + t)) fun η =>
      (hi (rng (m i) η) (card_rng_pos _ _) (fun y hy => by
        obtain ⟨j, hj, rfl⟩ := mem_rng.1 hy
        exact (nm_pos_le η j).trans (by exact_mod_cast hj)) t ht).trans (le_of_eq (by ring))
  rw [integral_const, probReal_univ, one_smul] at h1
  exact (walk_big (n i) (m i) t).le.trans h1

lemma one_sub_exp_lim {y : ι → ℝ} (h0 : ∀ᶠ i in l, 0 < y i) (hy : Tendsto y l (𝓝 0)) :
    Tendsto (fun i => (1 - Real.exp (-y i)) / y i) l (𝓝 1) := by
  have h1 : Tendsto (fun i => 1 / (1 + y i)) l (𝓝 1) := by
    have := (hy.const_add 1).inv₀ (by norm_num); simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [h0] with i hi
    rw [le_div_iff₀ hi]
    have := exp_frac hi.le
    rwa [one_div_mul_eq_div]
  · filter_upwards [h0] with i hi
    rw [div_le_one hi]; linarith [Real.add_one_le_exp (-y i)]

/-- The tail at a fixed threshold. -/
lemma tail_fixed (hD : DPRZ) (h : Win l n m) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => Real.log (n i) / Real.log (m i) * Pr {ω | Real.exp (-t) ≤ frac (n i) (m i) ω}) l (𝓝 t) := by
  have h1 : Tendsto (fun i => Pr {ω | Real.exp (-t) ≤ frac (n i) (m i) ω} /
      (1 - Real.exp (-(min t (Real.log (m i)) * Real.log (m i) / Real.log (n i))))) l (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [tail_law hD h ht (half_pos hε)] with i hi
    rw [Real.dist_eq]; exact (hi t le_rfl).trans_lt (half_lt_self hε)
  have h2 : Tendsto (fun i => t * (Real.log (m i) / Real.log (n i))) l (𝓝 0) := by
    have := h.small.const_mul t; rwa [mul_zero] at this
  have h3 : ∀ᶠ i in l, 0 < t * (Real.log (m i) / Real.log (n i)) := by
    filter_upwards [h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0] with i h1 h2; positivity
  have h4 := (h1.mul (one_sub_exp_lim h3 h2)).mul_const t
  rw [mul_one, one_mul] at h4
  refine h4.congr' ?_
  filter_upwards [h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0, h.L_top.eventually_ge_atTop t, h3]
    with i h5 h6 h7 h8
  rw [min_eq_left h7, mul_div_assoc]
  have h9 : 0 < 1 - Real.exp (-(t * (Real.log (m i) / Real.log (n i)))) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  generalize 1 - Real.exp (-(t * (Real.log (m i) / Real.log (n i)))) = D at h9 ⊢
  field_simp

/-- **Theorem 2**, equation (12): the moments of the fraction. -/
theorem frac_moment [l.IsCountablyGenerated] (hD : DPRZ) (h : Win l n m) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun i => (∫ ω, ((F (n i) (m i) ω : ℝ) / R (n i) (m i) ω) ^ p ∂W) /
      (Real.log (m i) / (p * Real.log (n i)))) l (𝓝 1) := by
  have h1 : Tendsto (fun i => ∫ t in Ioi (0 : ℝ), p * Real.exp (-(p * t)) *
      (Real.log (n i) / Real.log (m i) * Pr {ω | Real.exp (-t) ≤ frac (n i) (m i) ω})) l
      (𝓝 (∫ t in Ioi (0 : ℝ), p * Real.exp (-(p * t)) * (0 + t))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => 129 * (p * Real.exp (-(p * t)) * (1 + t))) ?_ ?_ ((lin_exp_int hp 1).1.const_mul 129) ?_
    · refine Eventually.of_forall fun i => Measurable.aestronglyMeasurable ?_
      have h2 : Measurable fun t : ℝ => Pr {ω | Real.exp (-t) ≤ frac (n i) (m i) ω} :=
        Monotone.measurable fun s t hst => Pr_mono fun ω hω =>
          (Real.exp_le_exp.2 (neg_le_neg hst)).trans hω
      fun_prop
    · filter_upwards [tail_bound h, h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0] with i h2 h3 h4
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      have h5 := Pr_nonneg {ω | Real.exp (-t) ≤ frac (n i) (m i) ω}
      rw [Real.norm_of_nonneg (by positivity)]
      have h6 : Real.log (n i) / Real.log (m i) * Pr {ω | Real.exp (-t) ≤ frac (n i) (m i) ω} ≤ 129 * (1 + t) := by
        refine (mul_le_mul_of_nonneg_left (h2 t (le_of_lt ht)) (by positivity)).trans (le_of_eq ?_)
        field_simp
      refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq (by ring))
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      rw [zero_add]
      exact (tail_fixed hD h ht).const_mul _
  rw [(lin_exp_int hp 0).2, zero_add] at h1
  have h2 := h1.const_mul p
  rw [mul_one_div_cancel hp.ne'] at h2
  refine h2.congr' ?_
  filter_upwards [h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0] with i h3 h4
  have h5 := layer (μ := W) (dep_frac (n i) (m i)).measurable (frac_nonneg _ _) (frac_le_one _ _) hp
  change _ = (∫ ω, frac (n i) (m i) ω ^ p ∂W) / _
  rw [h5]
  have h6 : ∀ t : ℝ, p * Real.exp (-(p * t)) *
      (Real.log (n i) / Real.log (m i) * Pr {ω | Real.exp (-t) ≤ frac (n i) (m i) ω}) =
      Real.log (n i) / Real.log (m i) * (p * Real.exp (-(p * t)) * W.real {ω | Real.exp (-t) ≤ frac (n i) (m i) ω}) :=
    fun t => by unfold Pr; ring
  simp only [h6]
  rw [integral_const_mul]; field_simp

/-! ### Moments of the count itself -/

/-- The normalised range `R / (π m / log m)` of the future walk. -/
noncomputable def nrm (m : ℕ) (V : Finset Site) : ℝ := (V.card : ℝ) * (Real.log m / (π * m))

lemma nrm_nonneg (m : ℕ) (V : Finset Site) : 0 ≤ nrm m V := by unfold nrm; positivity

/-- Positive powers of the normalised range converge in mean. -/
lemma nrm_lim (hm : Tendsto m l atTop) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun i => ∫ η, |nrm (m i) (rng (m i) η) ^ p - 1| ∂W) l (𝓝 0) := by
  suffices h : Tendsto (fun m : ℕ => ∫ η, |nrm m (rng m η) ^ p - 1| ∂W) atTop (𝓝 0) from h.comp hm
  obtain ⟨C, hC⟩ := moment_lim ⌈2 * p⌉₊
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i =>
    ha.trans_le (integral_nonneg fun _ => abs_nonneg _), fun a ha => ?_⟩
  set ε := a / (4 * (|C| + 3)) with hε
  have hε0 : 0 < ε := by positivity
  have hcont : Tendsto (fun x : ℝ => |x ^ p - 1|) (𝓝 1) (𝓝 0) := by
    have h1 : ContinuousAt (fun x : ℝ => |x ^ p - 1|) 1 :=
      ((Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).sub continuousAt_const).abs
    have h2 := h1.tendsto
    simpa using h2
  obtain ⟨δ, hδ, h1⟩ := Metric.tendsto_nhds_nhds.1 hcont (a / 4) (by positivity)
  filter_upwards [hC, (range_law hδ).eventually_lt_const (show 0 < a / 4 * ε by positivity)] with m h2 h3
  set B := {η | δ ≤ |((rng m η).card : ℝ) * (Real.log m / (π * m)) - 1|} with hB
  have hmB : MeasurableSet B := meas_rng m fun V => δ ≤ |(V.card : ℝ) * (Real.log m / (π * m)) - 1|
  have hpt : ∀ η, |nrm m (rng m η) ^ p - 1| ≤
      a / 4 + (ε * (nrm m (rng m η) ^ ⌈2 * p⌉₊ + 2) + B.indicator (fun _ => ε⁻¹) η) := by
    intro η
    set x := nrm m (rng m η) with hx
    have hx0 : 0 ≤ x := nrm_nonneg _ _
    have h4 : 0 ≤ ε * (x ^ ⌈2 * p⌉₊ + 2) := by positivity
    by_cases hη : η ∈ B
    · rw [indicator_of_mem hη]
      set y := x ^ p with hy
      have hy0 : 0 ≤ y := by positivity
      have h5 : y ^ 2 ≤ x ^ ⌈2 * p⌉₊ + 1 := by
        rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0, ← Real.rpow_natCast]
        rcases le_total x 1 with h6 | h6
        · have h7 : x ^ (p * ((2 : ℕ) : ℝ)) ≤ 1 := Real.rpow_le_one hx0 h6 (by positivity)
          have h8 : 0 ≤ x ^ ((⌈2 * p⌉₊ : ℕ) : ℝ) := by positivity
          linarith
        · have h7 : x ^ (p * ((2 : ℕ) : ℝ)) ≤ x ^ ((⌈2 * p⌉₊ : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h6 (by
              have := Nat.le_ceil (2 * p); push_cast; linarith)
          linarith
      have h6 : |y - 1| ≤ y + 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have h7 : y + 1 ≤ ε * (y ^ 2 + 1) + ε⁻¹ := by
        have h8 : 0 ≤ ε * (y - ε⁻¹ / 2) ^ 2 := by positivity
        have h9 : 0 ≤ ε * (1 - ε⁻¹ / 2) ^ 2 := by positivity
        have h10 : ε * (y - ε⁻¹ / 2) ^ 2 = ε * y ^ 2 - y + ε⁻¹ / 4 := by field_simp; ring
        have h11 : ε * (1 - ε⁻¹ / 2) ^ 2 = ε - 1 + ε⁻¹ / 4 := by field_simp; ring
        have h12 : 0 < ε⁻¹ := by positivity
        linarith
      have h8 := mul_le_mul_of_nonneg_left h5 hε0.le
      linarith
    · rw [indicator_of_notMem hη, add_zero]
      have h5 : dist x 1 < δ := not_le.1 hη
      have h6 := h1 h5
      rw [Real.dist_0_eq_abs, abs_abs] at h6
      linarith
  have hi1 : Integrable (fun η => |nrm m (rng m η) ^ p - 1|) W := int_rng m fun V => |nrm m V ^ p - 1|
  have hi2 : Integrable (fun η => ε * (nrm m (rng m η) ^ ⌈2 * p⌉₊ + 2)) W :=
    int_rng m fun V => ε * (nrm m V ^ ⌈2 * p⌉₊ + 2)
  have hi3 : Integrable (B.indicator fun _ => ε⁻¹) W := (integrable_const _).indicator hmB
  have hi4 : Integrable (fun η => nrm m (rng m η) ^ ⌈2 * p⌉₊) W := int_rng m fun V => nrm m V ^ ⌈2 * p⌉₊
  have hi5 : Integrable (fun η => ε * (nrm m (rng m η) ^ ⌈2 * p⌉₊ + 2) + B.indicator (fun _ => ε⁻¹) η) W :=
    hi2.add hi3
  have hi6 : Integrable (fun η => a / 4 + (ε * (nrm m (rng m η) ^ ⌈2 * p⌉₊ + 2) + B.indicator (fun _ => ε⁻¹) η)) W :=
    (integrable_const (a / 4)).add hi5
  refine (integral_mono hi1 hi6 hpt).trans_lt ?_
  rw [integral_add (integrable_const _) hi5, integral_add hi2 hi3, integral_const_mul,
    integral_add hi4 (integrable_const _), integral_indicator_const _ hmB]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h4 : ∫ η, nrm m (rng m η) ^ ⌈2 * p⌉₊ ∂W ≤ C := h2
  have h5 : ε * (∫ η, nrm m (rng m η) ^ ⌈2 * p⌉₊ ∂W + 2) ≤ a / 4 := by
    have h6 : ∫ η, nrm m (rng m η) ^ ⌈2 * p⌉₊ ∂W + 2 ≤ |C| + 3 := by linarith [le_abs_self C]
    refine (mul_le_mul_of_nonneg_left h6 hε0.le).trans (le_of_eq ?_)
    rw [hε]; field_simp
  have h6 : W.real B * ε⁻¹ < a / 4 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hε0]; exact h3
  linarith

/-- The fraction of `V` missed through time `n`. -/
noncomputable def fr (n : ℕ) (V : Finset Site) (ω : Steps) : ℝ := ((unv V n ω).card : ℝ) / V.card

lemma dep_fr (n : ℕ) (V : Finset Site) : Dep n (fr n V) := fun ω ω' h => by
  unfold fr; rw [dep_unv V n ω ω' h]

lemma fr_nonneg (n : ℕ) (V : Finset Site) (ω : Steps) : 0 ≤ fr n V ω := by unfold fr; positivity

lemma fr_le_one (n : ℕ) (V : Finset Site) (ω : Steps) : fr n V ω ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ V)) (Nat.cast_nonneg _)

/-- The conditional moment bound. -/
lemma cond_moment (h : Win l n m) {p : ℝ} (hp : 0 < p) : ∀ᶠ i in l, ∀ η,
    ∫ ω, fr (n i) (rng (m i) η) ω ^ p ∂W ≤ 129 * (Real.log (m i) / Real.log (n i)) * (1 + 1 / p) := by
  filter_upwards [cond_tail_time h] with i hi η
  refine moment_of_tail (dep_fr _ _).measurable (fr_nonneg _ _) (fr_le_one _ _) hp fun t ht => ?_
  refine le_trans (le_of_eq ?_) ((hi (rng (m i) η) (card_rng_pos _ _) (fun y hy => by
        obtain ⟨j, hj, rfl⟩ := mem_rng.1 hy
        exact (nm_pos_le η j).trans (by exact_mod_cast hj)) t ht).trans (le_of_eq (by ring)))
  refine congrArg Pr (Set.ext fun ω => ?_)
  exact Big_iff (card_rng_pos _ _)

/-- Integrating over the pair of walks. -/
lemma integral_pair (n m : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ∫ ω, f (R n m ω) (F n m ω) (loc n ω) ∂W =
    ∫ η, ∫ ω, f (rng m η).card (unv (rng m η) n ω).card (ell n ω) ∂W ∂W := by
  have hd : ∀ V, Dep n fun ω => f V.card (unv V n ω).card (ell n ω) := fun V ω ω' h => by
    beta_reduce; rw [dep_unv V n ω ω' h, dep_ell n ω ω' h]
  have hm : Measurable fun p : Steps × Steps => f (rng m p.1).card (unv (rng m p.1) n p.2).card (ell n p.2) :=
    meas_joint_fun (f := fun V ω => f V.card (unv V n ω).card (ell n ω)) m fun V => (hd V).measurable
  have hm1 : Measurable fun ω => f (R n m ω) (F n m ω) (loc n ω) := by
    have : Dep (n + m) fun ω => f (R n m ω) (F n m ω) (loc n ω) := fun ω ω' h => by
      beta_reduce
      rw [dep_R n m ω ω' h, dep_F n m ω ω' h, (dep_loc n).mono (Nat.le_add_right n m) ω ω' h]
    exact this.measurable
  have h1 := one_walk_map n m f
  have h2 : ∫ ω, f (R n m ω) (F n m ω) (loc n ω) ∂W =
      ∫ p : Steps × Steps, f (rng m p.1).card (unv (rng m p.1) n p.2).card (ell n p.2) ∂W2 := by
    rw [← integral_map hm1.aemeasurable (f := fun x : ℝ => x) measurable_id'.aestronglyMeasurable, h1,
      integral_map hm.aemeasurable measurable_id'.aestronglyMeasurable]
  rw [h2, W2]
  refine integral_prod _ ?_
  -- the function takes finitely many values
  refine Integrable.of_bound hm.aestronglyMeasurable
    (∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (m + 2), ∑ c ∈ Finset.range (n + 2), |f a b c|)
    (ae_of_all _ fun p => ?_)
  have h3 : (rng m p.1).card ∈ Finset.range (m + 2) := Finset.mem_range.2 (by have := card_rng_le m p.1; omega)
  have h4 : (unv (rng m p.1) n p.2).card ∈ Finset.range (m + 2) := Finset.mem_range.2 (by
    have := card_rng_le m p.1
    have : (unv (rng m p.1) n p.2).card ≤ (rng m p.1).card := Finset.card_le_card (Finset.filter_subset _ _)
    omega)
  have h5 : ell n p.2 ∈ Finset.range (n + 2) := Finset.mem_range.2 (by
    have : ell n p.2 ≤ (Finset.range (n + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_range] at this; omega)
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
    abs_nonneg (f a b c)) h3)
  refine le_trans ?_ (Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun c _ => abs_nonneg _) h4)
  exact Finset.single_le_sum (f := fun c => |f (rng m p.1).card (unv (rng m p.1) n p.2).card c|)
    (fun c _ => abs_nonneg _) h5

/-- **Theorem 2**, equation (12): the moments of the count. -/
theorem count_moment [l.IsCountablyGenerated] (hD : DPRZ) (h : Win l n m) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun i => (∫ ω, (F (n i) (m i) ω : ℝ) ^ p ∂W) /
      ((π * m i / Real.log (m i)) ^ p * (Real.log (m i) / (p * Real.log (n i))))) l (𝓝 1) := by
  have h1 := frac_moment hD h hp
  have h2 := (nrm_lim h.m_top hp).const_mul (129 * (p + 1))
  rw [mul_zero] at h2
  have h3 : Tendsto (fun i => (∫ ω, (F (n i) (m i) ω : ℝ) ^ p ∂W) /
      ((π * m i / Real.log (m i)) ^ p * (Real.log (m i) / (p * Real.log (n i)))) -
      (∫ ω, ((F (n i) (m i) ω : ℝ) / R (n i) (m i) ω) ^ p ∂W) / (Real.log (m i) / (p * Real.log (n i)))) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [cond_moment h hp, h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0,
      h.m_top.eventually_gt_atTop 0] with i h4 h5 h6 h7
    have hm0 : (0 : ℝ) < m i := by exact_mod_cast h7
    set c := Real.log (m i) / (p * Real.log (n i)) with hc
    have hc0 : 0 < c := by positivity
    set q := (π * m i / Real.log (m i)) ^ p with hq
    have hq0 : 0 < q := by positivity
    set g : Steps → ℝ := fun η => ∫ ω, fr (n i) (rng (m i) η) ω ^ p ∂W with hg
    have h8 : ∫ ω, ((F (n i) (m i) ω : ℝ) / R (n i) (m i) ω) ^ p ∂W = ∫ η, g η ∂W :=
      integral_pair (n i) (m i) fun ρ f _ => ((f : ℝ) / ρ) ^ p
    have h9 : ∫ ω, (F (n i) (m i) ω : ℝ) ^ p ∂W = ∫ η, q * (nrm (m i) (rng (m i) η) ^ p * g η) ∂W := by
      refine (integral_pair (n i) (m i) fun _ f _ => (f : ℝ) ^ p).trans (integral_congr_ae (ae_of_all _ fun η => ?_))
      change ∫ ω, ((unv (rng (m i) η) (n i) ω).card : ℝ) ^ p ∂W =
        q * (nrm (m i) (rng (m i) η) ^ p * ∫ ω, fr (n i) (rng (m i) η) ω ^ p ∂W)
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have hV : (0 : ℝ) < (rng (m i) η).card := by exact_mod_cast card_rng_pos _ _
      beta_reduce
      rw [hq, ← Real.mul_rpow (nrm_nonneg _ _) (fr_nonneg _ _ _),
        ← Real.mul_rpow (by positivity) (mul_nonneg (nrm_nonneg _ _) (fr_nonneg _ _ _))]
      congr 1
      unfold nrm fr; field_simp
    have hgi : Integrable g W := int_rng (m i) fun V => ∫ ω, fr (n i) V ω ^ p ∂W
    have hgi2 : Integrable (fun η => nrm (m i) (rng (m i) η) ^ p * g η) W :=
      int_rng (m i) fun V => nrm (m i) V ^ p * ∫ ω, fr (n i) V ω ^ p ∂W
    have hgi3 : Integrable (fun η => |nrm (m i) (rng (m i) η) ^ p - 1| *
        (129 * (Real.log (m i) / Real.log (n i)) * (1 + 1 / p))) W :=
      int_rng (m i) fun V => |nrm (m i) V ^ p - 1| * (129 * (Real.log (m i) / Real.log (n i)) * (1 + 1 / p))
    have hg0 : ∀ η, 0 ≤ g η := fun η => integral_nonneg fun ω => Real.rpow_nonneg (fr_nonneg _ _ _) _
    rw [h8, h9, integral_const_mul, mul_div_mul_left _ _ hq0.ne', ← sub_div, ← integral_sub hgi2 hgi,
      Real.norm_eq_abs, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    have h10 : |∫ η, (nrm (m i) (rng (m i) η) ^ p * g η - g η) ∂W| ≤
        ∫ η, |nrm (m i) (rng (m i) η) ^ p - 1| * (129 * (Real.log (m i) / Real.log (n i)) * (1 + 1 / p)) ∂W := by
      refine abs_integral_le_integral_abs.trans (integral_mono (hgi2.sub hgi).abs hgi3 fun η => ?_)
      change |nrm (m i) (rng (m i) η) ^ p * g η - g η| ≤ _
      rw [show nrm (m i) (rng (m i) η) ^ p * g η - g η = (nrm (m i) (rng (m i) η) ^ p - 1) * g η by ring, abs_mul,
        abs_of_nonneg (hg0 η)]
      exact mul_le_mul_of_nonneg_left (h4 η) (abs_nonneg _)
    refine h10.trans (le_of_eq ?_)
    rw [integral_mul_const, hc]; field_simp
  have h4 := h3.add h1
  rw [zero_add] at h4
  refine h4.congr fun i => ?_
  ring

end PlanarShortWindows
