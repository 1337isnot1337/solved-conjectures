import Conjectures.ErdosStretchedExponentialFrequencies.Counts
import Conjectures.ErdosStretchedExponentialFrequencies.Limit
import Conjectures.ErdosStretchedExponentialFrequencies.Variance
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A Gaussian limit for stretched exponential frequencies

Let `c > 1`, `α > 0` and `A, C ≥ 0`, and let `m k` be integers with
`|m k - c ^ (k ^ α)| ≤ C * k ^ A` for `k ≥ 1`. For arbitrary fixed phases `θ k` and a Borel set
`B ⊆ [0, 1)` of positive measure,

`√(2 / N) * ∑_{k = 1}^{N} cos (2 π m_k x + θ_k)`

converges in distribution to the standard normal law when `x` has the normalized Lebesgue measure
on `B`. This is `gaussian_limit`, with distribution functions in `gaussian_limit_cdf`. The integer
parts `⌊c ^ (k ^ α)⌋` are treated in `floor_cosine_limit` and `floor_cosine_sine_limit`, and the
two other printed normalizations in `unit_cosine_limit` and `floor_cosine_sine_mean_square`.

The arithmetic input is `pair_bound`: a positive number has `O(N ^ ε)` representations as a sum or
difference of two tail frequencies with indices up to `N`. It is proved with the determinant method
of Bombieri and Pila. The written proof then applies a theorem of Murai. Here the limit is proved
directly: the index range is cut into a fixed number of long blocks separated by short gaps, the
fourth moment of a block is bounded by the count of signed relations, and characteristic functions
are compared block by block. No published theorem is assumed.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace ErdosStretchedExponentialFrequencies

/-- The normalized cosine sum `√(2 / N) * ∑_{k = 1}^{N} cos (2 π m_k x + θ_k)`. -/
noncomputable def normalizedSum (m : ℕ → ℤ) (θ : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  √(2 / N) * ∑ k ∈ Icc 1 N, Real.cos (2 * Real.pi * m k * x + θ k)

lemma normalizedSum_continuous (m : ℕ → ℤ) (θ : ℕ → ℝ) (N : ℕ) :
    Continuous (normalizedSum m θ N) := by
  unfold normalizedSum; fun_prop

/-- The hypothesis on the frequencies with the base written as an exponential. -/
lemma approx_of_rpow {c α A C : ℝ} (hc : 1 < c) {m : ℕ → ℤ}
    (hm : ∀ k : ℕ, 1 ≤ k → |(m k : ℝ) - c ^ ((k : ℝ) ^ α)| ≤ C * (k : ℝ) ^ A) :
    Approx (Real.log c) α A C m := by
  intro k hk
  have := hm k hk
  rwa [Real.rpow_def_of_pos (by linarith)] at this

/-- Replacing the indicator of a set by a nearby weight. -/
lemma weight_error {B : Set ℝ} (hB : MeasurableSet B) (hsub : B ⊆ Set.Ico 0 1) {f : ℝ → ℝ}
    (hf : Continuous f) (hint : Integrable (fun x => B.indicator (fun _ => (1 : ℝ)) x - f x))
    {u : ℝ → ℂ} (hu : Continuous u) (hu1 : ∀ x, ‖u x‖ ≤ 1) :
    ‖(∫ x in B, u x) - ∫ x in (0 : ℝ)..1, (f x : ℂ) * u x‖ ≤
      ∫ x, |B.indicator (fun _ => (1 : ℝ)) x - f x| := by
  have e1 : ∫ x in B, u x = ∫ x in Set.Ico (0 : ℝ) 1, B.indicator u x := by
    rw [setIntegral_indicator hB, Set.inter_eq_self_of_subset_right hsub]
  have e2 : ∫ x in (0 : ℝ)..1, (f x : ℂ) * u x = ∫ x in Set.Ico (0 : ℝ) 1, (f x : ℂ) * u x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]
  have huI : IntegrableOn u (Set.Ico (0 : ℝ) 1) :=
    (hu.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ico_subset_Icc_self
  have hfI : IntegrableOn (fun x => (f x : ℂ) * u x) (Set.Ico (0 : ℝ) 1) :=
    ((show Continuous fun x => (f x : ℂ) * u x by fun_prop).integrableOn_Icc
      (a := 0) (b := 1)).mono_set Set.Ico_subset_Icc_self
  rw [e1, e2, ← integral_sub (huI.indicator hB) hfI]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
    hint.abs.integrableOn (Eventually.of_forall fun x => ?_))
    (setIntegral_le_integral hint.abs (Eventually.of_forall fun x => abs_nonneg _))
  have e3 : B.indicator u x - (f x : ℂ) * u x =
      ((B.indicator (fun _ => (1 : ℝ)) x - f x : ℝ) : ℂ) * u x := by
    by_cases hx : x ∈ B <;> simp [hx, sub_mul]
  simp only
  rw [e3, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu1 x)

section

variable {c α A C : ℝ}

/-- The integrals of the exponentials over a Borel set. -/
lemma exp_integral_limit (hc : 1 < c) (hα : 0 < α) (hA : 0 ≤ A) (hC : 0 ≤ C) {m : ℕ → ℤ}
    (hm : ∀ k : ℕ, 1 ≤ k → |(m k : ℝ) - c ^ ((k : ℝ) ^ α)| ≤ C * (k : ℝ) ^ A) (θ : ℕ → ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) (hsub : B ⊆ Set.Ico 0 1) (l : ℝ) :
    Tendsto (fun N : ℕ => ∫ x in B, Complex.exp (((l * normalizedSum m θ N x : ℝ) : ℂ) *
      Complex.I)) atTop (𝓝 (Real.exp (-l ^ 2 / 2) * (volume.real B : ℂ))) := by
  have ha : 0 < Real.log c := Real.log_pos hc
  have hmA := approx_of_rpow hc hm
  obtain ⟨k₀, hk₀, c₀, hc₀, htail⟩ := exists_tailGap (A := A) (C := C) ha hα
  have h := htail m hmA
  set b := min α 1
  have hb0 : 0 < b := lt_min hα one_pos
  obtain ⟨K, hK0, hK⟩ := relations_count ha hα hA hC hc₀ hk₀ (ε := b / 2) (by positivity)
  have hBfin : volume B ≠ ⊤ :=
    ((measure_mono hsub).trans_lt (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 4 := by positivity
  have hmem : MemLp (B.indicator fun _ => (1 : ℝ)) 1 volume :=
    memLp_indicator_const 1 hB.nullMeasurableSet 1 (Or.inr hBfin)
  obtain ⟨f, hfs, hf, hfε⟩ := hmem.exist_eLpNorm_sub_le (by simp) le_rfl hε3
  have hfI : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfs
  have hint : Integrable (fun x => B.indicator (fun _ => (1 : ℝ)) x - f x) :=
    (memLp_one_iff_integrable.1 hmem).sub hfI
  have herr : ∫ x, |B.indicator (fun _ => (1 : ℝ)) x - f x| ≤ ε / 4 := by
    rw [eLpNorm_one_eq_lintegral_enorm (show AEStronglyMeasurable
      ((B.indicator fun _ => (1 : ℝ)) - f) volume from hint.aestronglyMeasurable)] at hfε
    have h1 := integral_norm_eq_lintegral_enorm hint.aestronglyMeasurable
    simp only [Real.norm_eq_abs] at h1
    rw [h1]
    exact ENNReal.toReal_le_of_le_ofReal hε3.le hfε
  have hsm := smooth_limit h hα hc₀ hk₀ θ hK0 (β := b / 2) (by positivity)
    (fun N hN I hI => by
      have := (hK m hmA h N hN I hI).2
      rwa [show 2 - min α 1 + b / 2 = 2 - b / 2 by simp only [b]; ring] at this)
    (hf.of_le (by simp)) l
  filter_upwards [(Metric.tendsto_nhds.1 hsm) (ε / 4) hε3] with N hN
  rw [dist_eq_norm] at hN ⊢
  set u : ℝ → ℂ := fun x => Complex.exp (((l * normalizedSum m θ N x : ℝ) : ℂ) * Complex.I)
  have huc : Continuous u := by
    have := normalizedSum_continuous m θ N
    simp only [u]; fun_prop
  have e1 := weight_error hB hsub hf.continuous hint huc
    (fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have e2 := weight_error hB hsub hf.continuous hint (u := fun _ => 1) continuous_const (by simp)
  simp only [mul_one, setIntegral_const, Complex.real_smul] at e2
  have e3 : ∀ x, wexp f (l * √(2 / N)) m θ (Icc 1 N) x = (f x : ℂ) * u x := by
    intro x
    simp only [wexp, u, normalizedSum, trig, mul_assoc]
  simp_rw [e3] at hN
  set E := Real.exp (-l ^ 2 / 2)
  have hE1 : ‖(E : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg l])
  have e4 : ‖(E : ℂ) * (volume.real B - ∫ x in (0 : ℝ)..1, (f x : ℂ))‖ ≤ ε / 4 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hE1).trans (e2.trans herr)
  have e5 : (∫ x in B, u x) - (E : ℂ) * (volume.real B : ℂ) =
      ((∫ x in B, u x) - ∫ x in (0 : ℝ)..1, (f x : ℂ) * u x) +
      ((∫ x in (0 : ℝ)..1, (f x : ℂ) * u x) - E * ∫ x in (0 : ℝ)..1, (f x : ℂ)) -
      (E : ℂ) * (volume.real B - ∫ x in (0 : ℝ)..1, (f x : ℂ)) := by ring
  rw [e5]
  have := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (e1.trans herr) hN.le)) e4)
  linarith

/-- **Gaussian limit with a scale.** The multiple `r` of the normalized sum has limiting variance
`r ^ 2`. -/
theorem gaussian_limit_scaled (hc : 1 < c) (hα : 0 < α) (hA : 0 ≤ A) (hC : 0 ≤ C) (m : ℕ → ℤ)
    (hm : ∀ k : ℕ, 1 ≤ k → |(m k : ℝ) - c ^ ((k : ℝ) ^ α)| ≤ C * (k : ℝ) ^ A) (θ : ℕ → ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hsub : B ⊆ Set.Ico 0 1) [IsProbabilityMeasure volume[|B]]
    (r : ℝ) :
    TendstoInDistribution (fun (N : ℕ) x => r * normalizedSum m θ N x) atTop id
      (fun _ => volume[|B]) (gaussianReal 0 (Real.toNNReal (r ^ 2))) where
  forall_aemeasurable N :=
    (continuous_const.mul (normalizedSum_continuous m θ N)).measurable.aemeasurable
  tendsto := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    have hB0 : volume B ≠ 0 := by
      intro h0
      have := measure_univ (μ := (volume[|B] : Measure ℝ))
      rw [cond_eq_zero_of_meas_eq_zero h0] at this
      simp at this
    have hBfin : volume B ≠ ⊤ :=
      ((measure_mono hsub).trans_lt (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
    have hBr : (volume.real B : ℂ) ≠ 0 := by
      exact_mod_cast (ENNReal.toReal_pos hB0 hBfin).ne'
    have h1 := (exp_integral_limit hc hα hA hC hm θ hB hsub (t * r)).const_mul
      ((volume.real B : ℂ)⁻¹)
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id, charFun_gaussianReal]
    have e1 : (volume.real B : ℂ)⁻¹ * (Real.exp (-(t * r) ^ 2 / 2) * (volume.real B : ℂ)) =
        Complex.exp (t * (0 : ℝ) * Complex.I - (Real.toNNReal (r ^ 2) : ℝ) * t ^ 2 / 2) := by
      rw [mul_comm, mul_assoc, mul_inv_cancel₀ hBr, mul_one, Complex.ofReal_exp,
        Real.coe_toNNReal _ (sq_nonneg r)]
      congr 1
      push_cast
      ring
    rw [e1] at h1
    refine h1.congr fun N => ?_
    rw [charFun_apply_real, integral_map (φ := fun x => r * normalizedSum m θ N x)
      (continuous_const.mul (normalizedSum_continuous m θ N)).measurable.aemeasurable
      (by fun_prop), ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv]
    rw [← Measure.real, Complex.real_smul, Complex.ofReal_inv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    congr 2
    push_cast
    ring

/-- **Pair estimate.** There is an index `k₀` depending on `c`, `α`, `A`, `C` such that for every
`ε > 0` the number of pairs `k₀ ≤ ℓ < k ≤ N` with `m k = D + σ * m ℓ` is at most `K * N ^ ε`,
uniformly in the frequencies, in `N`, in `D > 0` and in `σ = ±1`. -/
theorem pair_bound (hc : 1 < c) (hα : 0 < α) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ m : ℕ → ℤ,
      (∀ k : ℕ, 1 ≤ k → |(m k : ℝ) - c ^ ((k : ℝ) ^ α)| ≤ C * (k : ℝ) ^ A) →
      ∀ N : ℕ, 1 ≤ N → ∀ D σ : ℝ, 0 < D → σ = 1 ∨ σ = -1 →
        ((pairSet k₀ N m D σ).card : ℝ) ≤ K * (N : ℝ) ^ ε := by
  obtain ⟨k₀, hk₀, c₀, hc₀, htail⟩ := exists_tailGap (A := A) (C := C) (Real.log_pos hc) hα
  refine ⟨k₀, hk₀, fun ε hε => ?_⟩
  obtain ⟨K, -, hK⟩ := pair_estimate (Real.log_pos hc) hα hA hC hc₀ hk₀ hε
  exact ⟨K, fun m hm => hK m (approx_of_rpow hc hm) (htail m (approx_of_rpow hc hm))⟩

/-- Normalized Lebesgue measure on a subset of `[0, 1)` of positive measure is a probability
measure. -/
lemma isProbabilityMeasure_cond {B : Set ℝ} (hsub : B ⊆ Set.Ico 0 1) (hpos : 0 < volume B) :
    IsProbabilityMeasure (volume[|B] : Measure ℝ) :=
  cond_isProbabilityMeasure_of_finite hpos.ne'
    ((measure_mono hsub).trans_lt (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne

/-- **Main theorem.** For integers within `C * k ^ A` of `c ^ (k ^ α)` and arbitrary fixed phases,
the sum over `1 ≤ k ≤ N` of the cosines, multiplied by `√(2 / N)`, converges in distribution to the
standard normal law under normalized Lebesgue measure on any Borel subset `B` of `[0, 1)` with
positive measure. -/
theorem gaussian_limit (hc : 1 < c) (hα : 0 < α) (hA : 0 ≤ A) (hC : 0 ≤ C) (m : ℕ → ℤ)
    (hm : ∀ k : ℕ, 1 ≤ k → |(m k : ℝ) - c ^ ((k : ℝ) ^ α)| ≤ C * (k : ℝ) ^ A) (θ : ℕ → ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hsub : B ⊆ Set.Ico 0 1) (hpos : 0 < volume B) :
    haveI := isProbabilityMeasure_cond hsub hpos
    TendstoInDistribution
      (fun (N : ℕ) (x : ℝ) => √(2 / N) * ∑ k ∈ Icc 1 N, Real.cos (2 * Real.pi * m k * x + θ k))
      atTop id (fun _ => volume[|B]) (gaussianReal 0 1) := by
  have := isProbabilityMeasure_cond hsub hpos
  simpa [normalizedSum] using gaussian_limit_scaled hc hα hA hC m hm θ B hB hsub 1

/-- The distribution function form of `gaussian_limit`. -/
theorem gaussian_limit_cdf (hc : 1 < c) (hα : 0 < α) (hA : 0 ≤ A) (hC : 0 ≤ C) (m : ℕ → ℤ)
    (hm : ∀ k : ℕ, 1 ≤ k → |(m k : ℝ) - c ^ ((k : ℝ) ^ α)| ≤ C * (k : ℝ) ^ A) (θ : ℕ → ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hsub : B ⊆ Set.Ico 0 1) (hpos : 0 < volume B) (s : ℝ) :
    Tendsto (fun N : ℕ => volume.real {x ∈ B |
        √(2 / N) * ∑ k ∈ Icc 1 N, Real.cos (2 * Real.pi * m k * x + θ k) ≤ s} / volume.real B)
      atTop (𝓝 ((√(2 * Real.pi))⁻¹ * ∫ y in Set.Iic s, Real.exp (-y ^ 2 / 2))) := by
  have := isProbabilityMeasure_cond hsub hpos
  have h1 := (gaussian_limit hc hα hA hC m hm θ B hB hsub hpos).tendsto
  have h2 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h1
    (E := Set.Iic s) (by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      simp only [ProbabilityMeasure.coe_mk, Measure.map_id, frontier_Iic]
      exact measure_singleton s)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at h2
  have h3 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h2
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg fun y => gaussianPDFReal_nonneg 0 1 y)] at h3
  have e : ∫ y in Set.Iic s, gaussianPDFReal 0 1 y =
      (√(2 * Real.pi))⁻¹ * ∫ y in Set.Iic s, Real.exp (-y ^ 2 / 2) := by
    simp [gaussianPDFReal, integral_const_mul]
  rw [e] at h3
  refine h3.congr fun N => ?_
  have hmeas := (normalizedSum_continuous m θ N).measurable
  change (Measure.map (normalizedSum m θ N) volume[|B] (Set.Iic s)).toReal = _
  rw [Measure.map_apply hmeas measurableSet_Iic, cond_apply hB, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- With divisor `√N` in place of `√(N / 2)` the limiting variance is `1 / 2`. -/
theorem unit_cosine_limit (hc : 1 < c) (hα : 0 < α) (hA : 0 ≤ A) (hC : 0 ≤ C) (m : ℕ → ℤ)
    (hm : ∀ k : ℕ, 1 ≤ k → |(m k : ℝ) - c ^ ((k : ℝ) ^ α)| ≤ C * (k : ℝ) ^ A) (θ : ℕ → ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hsub : B ⊆ Set.Ico 0 1) (hpos : 0 < volume B) :
    haveI := isProbabilityMeasure_cond hsub hpos
    TendstoInDistribution
      (fun (N : ℕ) (x : ℝ) => (∑ k ∈ Icc 1 N, Real.cos (2 * Real.pi * m k * x + θ k)) / √N)
      atTop id (fun _ => volume[|B]) (gaussianReal 0 (1 / 2)) := by
  have := isProbabilityMeasure_cond hsub hpos
  have h := gaussian_limit_scaled hc hα hA hC m hm θ B hB hsub (√2)⁻¹
  have e1 : Real.toNNReal ((√2)⁻¹ ^ 2) = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), Real.toNNReal_inv]; simp
  have e2 : (fun (N : ℕ) (x : ℝ) => (√2)⁻¹ * normalizedSum m θ N x) =
      fun (N : ℕ) (x : ℝ) => (∑ k ∈ Icc 1 N, Real.cos (2 * Real.pi * m k * x + θ k)) / √N := by
    funext N x
    have : √(2 : ℝ) ≠ 0 := by positivity
    rw [normalizedSum, Real.sqrt_div (by norm_num), ← mul_assoc, ← mul_div_assoc,
      inv_mul_cancel₀ this, one_div, ← div_eq_inv_mul]
  rw [e1, e2] at h
  exact h

lemma floor_approx (c α : ℝ) (k : ℕ) (_ : 1 ≤ k) :
    |((⌊c ^ ((k : ℝ) ^ α)⌋ : ℤ) : ℝ) - c ^ ((k : ℝ) ^ α)| ≤ 1 * (k : ℝ) ^ (0 : ℝ) := by
  rw [Real.rpow_zero, mul_one, abs_sub_comm, abs_le]
  constructor <;> linarith [Int.floor_le (c ^ ((k : ℝ) ^ α)), Int.lt_floor_add_one (c ^ ((k : ℝ) ^ α))]

lemma cos_add_sin (y : ℝ) : Real.cos y + Real.sin y = √2 * Real.cos (y + -(Real.pi / 4)) := by
  have h : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  rw [← sub_eq_add_neg, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination (-(Real.cos y + Real.sin y) / 2) * h

/-- **Integer parts, cosine sum.** For every `c > 1` and `α > 0` the cosine sum with frequencies
`⌊c ^ (k ^ α)⌋` divided by `√(N / 2)` has a standard normal limit. -/
theorem floor_cosine_limit (hc : 1 < c) (hα : 0 < α)
    (B : Set ℝ) (hB : MeasurableSet B) (hsub : B ⊆ Set.Ico 0 1) (hpos : 0 < volume B) :
    haveI := isProbabilityMeasure_cond hsub hpos
    TendstoInDistribution
      (fun (N : ℕ) (x : ℝ) =>
        (∑ k ∈ Icc 1 N, Real.cos (2 * Real.pi * ⌊c ^ ((k : ℝ) ^ α)⌋ * x)) / √(N / 2))
      atTop id (fun _ => volume[|B]) (gaussianReal 0 1) := by
  have := isProbabilityMeasure_cond hsub hpos
  have h := gaussian_limit hc hα le_rfl zero_le_one (fun k => ⌊c ^ ((k : ℝ) ^ α)⌋)
    (floor_approx c α) (fun _ => 0) B hB hsub hpos
  convert h using 3 with N x
  rw [div_eq_inv_mul, ← Real.sqrt_inv, inv_div]
  simp

/-- **Integer parts, cosine plus sine.** For every `c > 1` and `α > 0` the sum of the cosines and
sines with frequencies `⌊c ^ (k ^ α)⌋` divided by `√N` has a standard normal limit. -/
theorem floor_cosine_sine_limit (hc : 1 < c) (hα : 0 < α)
    (B : Set ℝ) (hB : MeasurableSet B) (hsub : B ⊆ Set.Ico 0 1) (hpos : 0 < volume B) :
    haveI := isProbabilityMeasure_cond hsub hpos
    TendstoInDistribution
      (fun (N : ℕ) (x : ℝ) => 1 / √N * ∑ k ∈ Icc 1 N,
        (Real.cos (2 * Real.pi * ⌊c ^ ((k : ℝ) ^ α)⌋ * x) +
          Real.sin (2 * Real.pi * ⌊c ^ ((k : ℝ) ^ α)⌋ * x)))
      atTop id (fun _ => volume[|B]) (gaussianReal 0 1) := by
  have := isProbabilityMeasure_cond hsub hpos
  have h := gaussian_limit hc hα le_rfl zero_le_one (fun k => ⌊c ^ ((k : ℝ) ^ α)⌋)
    (floor_approx c α) (fun _ => -(Real.pi / 4)) B hB hsub hpos
  convert h using 3 with N x
  simp_rw [cos_add_sin]
  rw [← mul_sum, Real.sqrt_div (by norm_num)]
  ring

/-- For the integer parts, the sum of the cosines and sines has squared norm `N + O(1)` on the full
period. -/
theorem floor_cosine_sine_norm (hc : 1 < c) (hα : 0 < α) :
    ∃ K : ℝ, ∀ N : ℕ, |(∫ x in Set.Ico (0 : ℝ) 1, (∑ k ∈ Icc 1 N,
      (Real.cos (2 * Real.pi * ⌊c ^ ((k : ℝ) ^ α)⌋ * x) +
        Real.sin (2 * Real.pi * ⌊c ^ ((k : ℝ) ^ α)⌋ * x))) ^ 2) - N| ≤ K := by
  obtain ⟨k₀, -, c₀, -, htail⟩ := exists_tailGap (A := 0) (C := 1) (Real.log_pos hc) hα
  obtain ⟨K, hK⟩ := full_second_moment (htail _ (approx_of_rpow hc (floor_approx c α)))
    fun _ => -(Real.pi / 4)
  refine ⟨2 * K, fun N => ?_⟩
  have h := hK N
  simp_rw [cos_add_sin, ← mul_sum, mul_pow]
  rw [integral_const_mul, Real.sq_sqrt (by norm_num), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [trig] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- With divisor `N / √2` the sum of the cosines and sines tends to zero in mean square with
respect to normalized Lebesgue measure on every subset `B` of `[0, 1)`, in particular on every
Borel subset of positive measure. -/
theorem floor_cosine_sine_mean_square (hc : 1 < c) (hα : 0 < α) (B : Set ℝ)
    (hsub : B ⊆ Set.Ico 0 1) :
    Tendsto (fun N : ℕ => ∫ x, ((∑ k ∈ Icc 1 N,
      (Real.cos (2 * Real.pi * ⌊c ^ ((k : ℝ) ^ α)⌋ * x) +
        Real.sin (2 * Real.pi * ⌊c ^ ((k : ℝ) ^ α)⌋ * x))) / (N / √2)) ^ 2 ∂volume[|B])
      atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := floor_cosine_sine_norm hc hα
  set S : ℕ → ℝ → ℝ := fun N x => ∑ k ∈ Icc 1 N,
      (Real.cos (2 * Real.pi * ⌊c ^ ((k : ℝ) ^ α)⌋ * x) +
        Real.sin (2 * Real.pi * ⌊c ^ ((k : ℝ) ^ α)⌋ * x))
  have hS : ∀ N, Continuous (S N) := fun N => by simp only [S]; fun_prop
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => (volume.real B)⁻¹ *
      (2 * (N : ℝ)⁻¹ + 2 * K * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹))) atTop (𝓝 0) := by
    have := ((hinv.const_mul 2).add ((hinv.mul hinv).const_mul (2 * K))).const_mul
      (volume.real B)⁻¹
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun N => integral_nonneg fun x => sq_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have e : ∀ x, (S N x / (N / √2)) ^ 2 = 2 * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * S N x ^ 2 := by
    intro x
    rw [div_pow, div_pow, h2]
    field_simp
  change ∫ x, (S N x / (N / √2)) ^ 2 ∂volume[|B] ≤ _
  simp_rw [e]
  rw [integral_const_mul, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, ← Measure.real]
  have h3 : ∫ x in B, S N x ^ 2 ≤ ∫ x in Set.Ico (0 : ℝ) 1, S N x ^ 2 :=
    setIntegral_mono_set
      ((((hS N).pow 2).integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ico_subset_Icc_self)
      (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall hsub)
  have h4 : ∫ x in Set.Ico (0 : ℝ) 1, S N x ^ 2 ≤ N + K := by linarith [(abs_le.1 (hK N)).2]
  calc _ ≤ 2 * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * ((volume.real B)⁻¹ * (N + K)) := by
        gcongr
        exact h3.trans h4
    _ = _ := by field_simp

end

end ErdosStretchedExponentialFrequencies
