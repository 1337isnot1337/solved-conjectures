import Conjectures.RadialLimitsSmallCoefficients.Product
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.MeasureTheory.Function.Egorov

/-!
# Power series on circles

Parseval's inequality on a circle, and the uniqueness theorem for power series with square summable
coefficients: a radial limit that vanishes on a set of positive measure forces the series to vanish.
-/

open MeasureTheory Set Filter Topology Polynomial
open scoped Real

namespace RadialLimitsSmallCoefficients

noncomputable section

/-- The partial sum `∑ n < K, a n (r z) ^ n` as a polynomial in `z`. -/
def psum (a : ℕ → ℂ) (r : ℝ) (K : ℕ) : ℂ[X] := ∑ n ∈ Finset.range K, C (a n * r ^ n) * X ^ n

theorem psum_coeff (a : ℕ → ℂ) (r : ℝ) (K n : ℕ) :
    (psum a r K).coeff n = if n < K then a n * r ^ n else 0 := by
  simp only [psum, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  simp

theorem psum_eval (a : ℕ → ℂ) (r : ℝ) (K : ℕ) (z : ℂ) :
    (psum a r K).eval z = ∑ n ∈ Finset.range K, a n * (r * z) ^ n := by
  rw [psum, eval_finsetSum]
  exact Finset.sum_congr rfl fun n _ => by simp [mul_pow, mul_assoc]

section

variable {a : ℕ → ℂ} {f : ℂ → ℂ} (hf : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => a n * z ^ n) (f z))
include hf

theorem norm_summable {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Summable fun n => ‖a n‖ * r ^ n := by
  have := (hf r (by rwa [Complex.norm_real, Real.norm_of_nonneg h0])).summable.norm
  simpa [Real.norm_of_nonneg h0] using this

/-- Partial sums converge uniformly on the circle of radius `r < 1`. -/
theorem psum_near {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ K in atTop, ∀ ζ : Circle, ‖f (r * (ζ : ℂ)) - (psum a r K).eval (ζ : ℂ)‖ ≤ η := by
  have hs := norm_summable hf h0 h1
  filter_upwards [(tendsto_sum_nat_add fun n => ‖a n‖ * r ^ n).eventually_le_const hη] with K hK ζ
  have hn : ‖(r : ℂ) * ζ‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, Circle.norm_coe, mul_one]
  have h := (hasSum_nat_add_iff' K).2 (hf (r * (ζ : ℂ)) (by rwa [hn]))
  rw [psum_eval]
  refine (h.norm_le_of_bounded ((summable_nat_add_iff K).2 hs).hasSum fun n => ?_).trans hK
  rw [norm_mul, norm_pow, hn]

omit hf in
theorem psum_e2 (r : ℝ) (K : ℕ) :
    ∑ n ∈ Finset.range K, ‖a n‖ ^ 2 * r ^ (2 * n) =
      ∫ ζ : Circle, ‖(psum a r K).eval (ζ : ℂ)‖ ^ 2 ∂mT := by
  rw [← parseval, ← e2_eq_sum, e2, tsum_eq_sum (s := Finset.range K) fun n hn => by
    rw [psum_coeff, ite_eq_right (by simpa using hn)]; simp]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [psum_coeff, ite_eq_left (Finset.mem_range.1 hn), norm_mul, norm_pow, Complex.norm_real,
    mul_pow, ← pow_mul, mul_comm n 2, pow_mul ‖r‖, Real.norm_eq_abs, sq_abs, ← pow_mul]

/-- **Parseval's inequality** on the circle of radius `r`. -/
theorem parseval_le {r A : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    (hA : ∀ ζ : Circle, ‖f (r * (ζ : ℂ))‖ ≤ A) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * r ^ (2 * n) ≤ A ^ 2 := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 1)
  have key : ∀ η : ℝ, 0 < η →
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * r ^ (2 * n) ≤ (A + η) ^ 2 := by
    intro η hη
    obtain ⟨K, hK, hKN⟩ := ((psum_near hf h0 h1 hη).and (eventually_ge_atTop N)).exists
    calc _ ≤ ∑ n ∈ Finset.range K, ‖a n‖ ^ 2 * r ^ (2 * n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hKN)
            fun _ _ _ => by positivity
      _ = ∫ ζ : Circle, ‖(psum a r K).eval (ζ : ℂ)‖ ^ 2 ∂mT := psum_e2 r K
      _ ≤ ∫ _ : Circle, (A + η) ^ 2 ∂mT := by
          refine integral_mono (integrable_mT
            ((((psum a r K).continuous.comp circle_coe_cont)).norm.pow 2))
            (integrable_const _) fun ζ => ?_
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have := norm_sub_norm_le ((psum a r K).eval (ζ : ℂ)) (f (r * (ζ : ℂ)))
          rw [norm_sub_rev] at this
          linarith [hK ζ, hA ζ]
      _ = _ := by simp
  have hc : Tendsto (fun η : ℝ => (A + η) ^ 2) (𝓝[>] 0) (𝓝 (A ^ 2)) := by
    have : Continuous fun η : ℝ => (A + η) ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hc (by filter_upwards [self_mem_nhdsWithin] with η hη using key η hη)

end

/-- Points of the circle are null sets. -/
instance : NullSingletonClass mT := by
  refine ⟨fun c => ?_⟩
  have h1 : mT {(1 : Circle)} = 0 := by
    by_contra hne
    have hp : 0 < mT.real {(1 : Circle)} := ENNReal.toReal_pos hne (measure_ne_top _ _)
    set h := min 1 (mT.real {(1 : Circle)} / 4) with hh
    have h0 : 0 < h := by positivity
    have := measure_near_one h0 (min_le_left _ _)
    have h2 : mT.real {(1 : Circle)} ≤ mT.real {ζ : Circle | ‖1 - (ζ : ℂ)‖ < h} :=
      measureReal_mono (by rintro _ rfl; simpa using h0)
    linarith [min_le_right (1 : ℝ) (mT.real {(1 : Circle)} / 4)]
  have h2 := (measurePreserving_mul_left mT c⁻¹).measure_preimage
    (measurableSet_singleton (1 : Circle)).nullMeasurableSet
  rw [h1] at h2
  convert h2 using 2
  ext x; simp [eq_comm]

/-- Functions that are integrable over the unit circle are integrable for `mT`. -/
theorem integrable_mT_of_circle {f : ℂ → ℝ} (hm : Measurable f) (hf : CircleIntegrable f 0 1) :
    Integrable (fun ζ : Circle => f ζ) mT := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hmeas : Measurable fun x : AddCircle (2 * π) => f (AddCircle.toCircle x) :=
    hm.comp (circle_coe_cont.measurable.comp AddCircle.continuous_toCircle.measurable)
  rw [← map_toCircle, toCircle_emb.integrable_map_iff]
  have h1 : Integrable (fun x : AddCircle (2 * π) => f (AddCircle.toCircle x)) volume := by
    have h2 := AddCircle.measurePreserving_mk (2 * π) 0
    rw [← h2.integrable_comp hmeas.aestronglyMeasurable]
    have h3 := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1 hf
    rw [zero_add]
    refine h3.congr (Eventually.of_forall fun t => ?_)
    simp [AddCircle.toCircle_apply_mk, circleMap, Real.pi_ne_zero]
  rw [AddCircle.volume_eq_smul_haarAddCircle] at h1
  exact (integrable_smul_measure (by simp [Real.pi_pos]) (by simp [ENNReal.mul_eq_top])).1 h1

/-- Jensen's inequality for a polynomial that is small on the set `K`. -/
theorem jensen_small {p : ℂ[X]} (hp : p.coeff 0 ≠ 0) {K : Set Circle} (hK : MeasurableSet K)
    {δ : ℝ} (hδ : ∀ ζ ∈ K, ‖p.eval (ζ : ℂ)‖ ≤ δ) :
    Real.log ‖p.coeff 0‖ ≤ mT.real K * Real.log δ + ∫ ζ : Circle, ‖p.eval (ζ : ℂ)‖ ^ 2 ∂mT := by
  have hp0 : p ≠ 0 := fun h => hp (by simp [h])
  have h1 : Real.log ‖p.coeff 0‖ ≤ ∫ ζ : Circle, Real.log ‖p.eval (ζ : ℂ)‖ ∂mT := by
    rw [integral_mT (fun z => Real.log ‖p.eval z‖), ← logMahlerMeasure_def,
      logMahlerMeasure_eq_log_MahlerMeasure]
    refine Real.log_le_log (norm_pos_iff.2 hp) ?_
    simpa using norm_coeff_le_choose_mul_mahlerMeasure 0 p
  have hsq : Integrable (fun ζ : Circle => ‖p.eval (ζ : ℂ)‖ ^ 2) mT :=
    integrable_mT ((p.continuous.comp circle_coe_cont).norm.pow 2)
  have hroots : ∀ᵐ ζ : Circle ∂mT, p.eval (ζ : ℂ) ≠ 0 := by
    have hfin : {ζ : Circle | p.eval (ζ : ℂ) = 0}.Finite := by
      refine Set.Finite.of_finite_image (f := fun ζ : Circle => (ζ : ℂ)) ?_
        Circle.coe_injective.injOn
      refine (p.roots.toFinset.finite_toSet).subset ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      simpa [hp0] using hζ
    exact measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero mT)
  have hi : Integrable (fun ζ : Circle => Real.log ‖p.eval (ζ : ℂ)‖) mT := by
    refine integrable_mT_of_circle (f := fun z => Real.log ‖p.eval z‖) ?_ ?_
    · exact Real.measurable_log.comp p.continuous.norm.measurable
    · rw [circleIntegrable_def]; exact intervalIntegrable_mahlerMeasure p
  · refine h1.trans ?_
    have h2 : ∫ ζ : Circle, Real.log ‖p.eval (ζ : ℂ)‖ ∂mT ≤
        ∫ ζ : Circle, (K.indicator (fun _ => Real.log δ) ζ + ‖p.eval (ζ : ℂ)‖ ^ 2) ∂mT := by
      refine integral_mono_ae hi (((integrable_const _).indicator hK).add hsq) ?_
      filter_upwards [hroots] with ζ hζ
      have hpos := norm_pos_iff.2 hζ
      by_cases hm : ζ ∈ K
      · simp only [indicator_of_mem hm]
        linarith [Real.log_le_log hpos (hδ ζ hm), sq_nonneg ‖p.eval (ζ : ℂ)‖]
      · simp only [indicator_of_notMem hm]
        nlinarith [Real.log_le_sub_one_of_pos hpos, sq_nonneg (‖p.eval (ζ : ℂ)‖ - 1)]
    refine h2.trans (le_of_eq ?_)
    rw [integral_add ((integrable_const _).indicator hK) hsq, integral_indicator_const _ hK,
      smul_eq_mul]

/-- The case of a nonzero constant term. -/
theorem hardy_unique_aux {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => a n * z ^ n) (f z))
    (ha : Summable fun n => ‖a n‖ ^ 2) (h0 : a 0 ≠ 0) :
    ∀ᵐ ζ : Circle ∂mT, ¬ Tendsto (fun t : ℝ => f (t * (ζ : ℂ))) (𝓝[<] 1) (𝓝 0) := by
  -- a sequence of radii
  set r : ℕ → ℝ := fun j => 1 - 1 / ((j : ℝ) + 2) with hr
  have hj : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 2) ∧ 1 / ((j : ℝ) + 2) ≤ 1 := fun j => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) j; linarith
  have hr0 : ∀ j, 0 ≤ r j := fun j => by simp only [hr]; linarith [(hj j).2]
  have hr1 : ∀ j, r j < 1 := fun j => by simp only [hr]; linarith [(hj j).1]
  have hrt : Tendsto r atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hr1⟩
    have : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine this.congr fun j => ?_
      push_cast; congr 1; ring
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub this
    rwa [sub_zero] at h1
  have hcont : ∀ j, Continuous fun ζ : Circle => f (r j * (ζ : ℂ)) := by
    intro j
    have h : TendstoUniformly (fun (K : ℕ) (ζ : Circle) => (psum a (r j) K).eval (ζ : ℂ))
        (fun ζ : Circle => f (r j * (ζ : ℂ))) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [psum_near hf (hr0 j) (hr1 j) (half_pos hε)] with K hK ζ
      rw [dist_eq_norm]; linarith [hK ζ]
    exact h.continuous (Frequently.of_forall fun K =>
      (psum a (r j) K).continuous.comp circle_coe_cont)
  set E : Set Circle := {ζ | Tendsto (fun j => f (r j * (ζ : ℂ))) atTop (𝓝 0)} with hE
  have hEm : MeasurableSet E := measurableSet_tendsto (𝓝 0) fun j => (hcont j).measurable
  suffices hE0 : mT E = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE0] with ζ hζ ht
    exact hζ (ht.comp hrt)
  by_contra hne
  have hpos : 0 < mT E := pos_iff_ne_zero.2 hne
  have hlt : mT E < ⊤ := measure_lt_top _ _
  obtain ⟨t, htE, htm, htμ, hu⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := mT)
    (fun j => (hcont j).stronglyMeasurable) (stronglyMeasurable_const (b := (0 : ℂ))) hEm hlt.ne
    (Eventually.of_forall fun ζ hζ => hζ)
    (show 0 < mT E / 2 from ENNReal.half_pos hne)
  set K := E \ t with hK
  have hKm : MeasurableSet K := MeasurableSet.diff hEm htm
  have hKpos : 0 < mT.real K := by
    refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
    have h2 : mT E ≤ mT K + mT t := by
      rw [← sdiff_union_of_subset htE]; exact measure_union_le _ _
    rw [h, zero_add] at h2
    exact absurd (h2.trans htμ) (not_le.2 (ENNReal.half_lt_self hne hlt.ne))
  set S := ∑' n, ‖a n‖ ^ 2 with hS
  -- the inequality for every bound `δ` on `K`
  have key : ∀ δ : ℝ, 0 < δ → Real.log ‖a 0‖ ≤ mT.real K * Real.log δ + S := by
    intro δ hδ
    obtain ⟨j, hjK⟩ := ((Metric.tendstoUniformlyOn_iff.1 hu) (δ / 2) (by positivity)).exists
    obtain ⟨N, hN, hN0⟩ := ((psum_near hf (hr0 j) (hr1 j) (half_pos hδ)).and
      (eventually_gt_atTop 0)).exists
    have hc : (psum a (r j) N).coeff 0 = a 0 := by
      rw [psum_coeff, ite_eq_left hN0]; simp
    have := jensen_small (p := psum a (r j) N) (by rwa [hc]) hKm (δ := δ) fun ζ hζ => by
      have h1 := hjK ζ hζ
      rw [dist_zero_left] at h1
      have h2 := norm_sub_norm_le ((psum a (r j) N).eval (ζ : ℂ)) (f (r j * (ζ : ℂ)))
      rw [norm_sub_rev] at h2
      linarith [hN ζ]
    rw [hc, ← psum_e2] at this
    refine this.trans (add_le_add le_rfl ?_)
    calc _ ≤ ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := Finset.sum_le_sum fun n _ =>
          mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hr0 j) (hr1 j).le)
      _ ≤ S := ha.sum_le_tsum _ fun _ _ => sq_nonneg _
  have h3 := key (Real.exp ((Real.log ‖a 0‖ - S - 1) / mT.real K)) (Real.exp_pos _)
  rw [Real.log_exp, mul_div_cancel₀ _ hKpos.ne'] at h3
  linarith

/-- A power series with square summable coefficients whose radial limit is zero on a set that is not
a null set vanishes identically. -/
theorem hardy_unique {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => a n * z ^ n) (f z))
    (ha : Summable fun n => ‖a n‖ ^ 2)
    (hE : mT {ζ : Circle | Tendsto (fun t : ℝ => f (t * (ζ : ℂ))) (𝓝[<] 1) (𝓝 0)} ≠ 0) :
    ∀ n, a n = 0 := by
  classical
  by_contra hne
  push Not at hne
  set m := Nat.find hne with hm
  have hm0 : a m ≠ 0 := Nat.find_spec hne
  have hlow : ∀ n < m, a n = 0 := fun n hn => not_not.1 (Nat.find_min hne hn)
  set F : ℂ → ℂ := fun z => ∑' n, a (n + m) * z ^ n with hF
  have hFs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => a (n + m) * z ^ n) (F z) := by
    intro z hz
    refine Summable.hasSum ?_
    have h1 := (summable_nat_add_iff m).2 (norm_summable hf (norm_nonneg z) hz)
    by_cases hz0 : z = 0
    · exact summable_of_ne_finset_zero (s := {0}) fun n hn => by
        rw [hz0, zero_pow (by simpa using hn), mul_zero]
    · refine Summable.of_norm ?_
      have hz' : ‖z‖ ^ m ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hz0)
      refine (h1.mul_right (‖z‖ ^ m)⁻¹).congr fun n => ?_
      rw [norm_mul, norm_pow, pow_add]; field_simp
  have hfF : ∀ z : ℂ, ‖z‖ < 1 → f z = z ^ m * F z := by
    intro z hz
    have h1 := (hasSum_nat_add_iff' m).2 (hf z hz)
    rw [Finset.sum_eq_zero fun n hn => by rw [hlow n (Finset.mem_range.1 hn), zero_mul],
      sub_zero] at h1
    have h2 := (hFs z hz).mul_left (z ^ m)
    refine h1.unique (h2.congr_fun fun n => ?_)
    rw [pow_add]; ring
  have hae := hardy_unique_aux hFs ((summable_nat_add_iff m).2 ha) (by simpa using hm0)
  refine hE (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [hae] with ζ hζ ht
  refine hζ ?_
  have hc : Tendsto (fun t : ℝ => ((t * (ζ : ℂ)) ^ m)⁻¹) (𝓝[<] 1) (𝓝 (((1 : ℝ) * (ζ : ℂ)) ^ m)⁻¹) := by
    have h1 : Tendsto (fun t : ℝ => (t * (ζ : ℂ)) ^ m) (𝓝 1) (𝓝 (((1 : ℝ) * (ζ : ℂ)) ^ m)) := by
      have : Continuous fun t : ℝ => ((t : ℂ) * (ζ : ℂ)) ^ m := by fun_prop
      exact this.tendsto 1
    refine (h1.mono_left nhdsWithin_le_nhds).inv₀ ?_
    simp
  have h2 := hc.mul ht
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht'
  have hn : ‖(t : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'.1.le, Circle.norm_coe, mul_one]
    exact ht'.2
  have hz : (t : ℂ) * ζ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast ht'.1.ne') (Circle.coe_ne_zero ζ)
  rw [hfF _ hn, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz), one_mul]

end

end RadialLimitsSmallCoefficients
