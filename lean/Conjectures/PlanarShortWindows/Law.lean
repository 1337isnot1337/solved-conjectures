import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Convergence of transforms and convergence in law -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Real ENNReal

namespace PlanarShortWindows

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

/-- Integration against the exponential law of mean one. -/
lemma integral_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂(expMeasure 1) = ∫ x in Ioi (0 : ℝ), Real.exp (-x) • f x := by
  rw [expMeasure, gammaMeasure, integral_withDensity_eq_integral_toReal_smul (by unfold gammaPDF; fun_prop)
    (ae_of_all _ fun x => by simp [gammaPDF]), ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  congr 1; ext x
  have h := exponentialPDF_eq 1 x
  simp only [exponentialPDF, exponentialPDFReal] at h
  rw [show gammaPDF 1 1 x = _ from h]
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem (by exact hx)]; simp [hx, (Real.exp_pos _).le]
  · rw [indicator_of_notMem (by exact hx)]; simp [hx]

lemma exp_transform {w u : ℝ} (hw : 0 ≤ w) :
    ∫ x : ℝ, Complex.exp (Complex.I * (u * x : ℝ)) * Complex.exp (-(w * x : ℝ)) ∂(expMeasure 1) =
      1 / (1 + w - Complex.I * u) := by
  rw [integral_exp]
  have e : ∀ x : ℝ, Real.exp (-x) • (Complex.exp (Complex.I * (u * x : ℝ)) * Complex.exp (-(w * x : ℝ))) =
      Complex.exp (-(1 + w - Complex.I * u) * x) := by
    intro x
    rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp only [e]
  rw [integral_exp_mul_complex_Ioi (by simp; linarith)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]

/-- **The transform of `(E, √(2E) Z)`.** -/
lemma mixed_transform (u v : ℝ) :
    ∫ q : ℝ × ℝ, Complex.exp (Complex.I * (u * q.1 + v * (√(2 * q.1) * q.2) : ℝ))
      ∂((expMeasure 1).prod (gaussianReal 0 1)) = 1 / (1 + (v ^ 2 : ℝ) - Complex.I * u) := by
  have hint : Integrable (fun q : ℝ × ℝ => Complex.exp (Complex.I * (u * q.1 + v * (√(2 * q.1) * q.2) : ℝ)))
      ((expMeasure 1).prod (gaussianReal 0 1)) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun q => ?_)
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [integral_prod _ hint, ← exp_transform (sq_nonneg v)]
  have h0 : ∀ᵐ x ∂(expMeasure 1), 0 ≤ x := by
    have : expMeasure 1 (Iio 0) = 0 := by
      rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
      exact lintegral_gammaPDF_of_nonpos le_rfl
    rw [ae_iff]; simp only [not_le]; exact this
  refine integral_congr_ae ?_
  filter_upwards [h0] with x hx
  have h1 := charFun_gaussianReal (μ := 0) (v := 1) (v * √(2 * x))
  rw [charFun_apply_real] at h1
  have e : ∀ z : ℝ, Complex.exp (Complex.I * (u * x + v * (√(2 * x) * z) : ℝ)) =
      Complex.exp (Complex.I * (u * x : ℝ)) * Complex.exp (((v * √(2 * x) : ℝ) : ℂ) * z * Complex.I) := by
    intro z; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_const_mul, h1]
  congr 2
  have h2 : ((√(2 * x) : ℝ) : ℂ) ^ 2 = 2 * x := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  push_cast
  rw [mul_pow, h2]; ring

variable {ι : Type*} {l : Filter ι} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- Lévy's theorem along a countably generated filter. -/
lemma levy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [l.IsCountablyGenerated] {X : ι → Ω → E} {X' : Ω' → E}
    (hX : ∀ i, Measurable (X i)) (hX' : Measurable X')
    (h : ∀ t : E, Tendsto (fun i => charFun (μ.map (X i)) t) l (𝓝 (charFun (μ'.map X') t))) :
    TendstoInDistribution X l X' (fun _ => μ) μ' where
  forall_aemeasurable i := (hX i).aemeasurable
  aemeasurable_limit := hX'.aemeasurable
  tendsto := tendsto_of_seq_tendsto fun s hs =>
    (TendstoInDistribution.of_tendsto_charFun (X := fun n => X (s n)) (P := fun _ => μ) (P' := μ')
      (fun n => (hX (s n)).aemeasurable) hX'.aemeasurable fun t => (h t).comp hs).tendsto

lemma charFun_pair {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {A B : Ω → ℝ} (hA : Measurable A)
    (hB : Measurable B) (t : WithLp 2 (ℝ × ℝ)) : charFun (ν.map fun ω => WithLp.toLp 2 (A ω, B ω)) t =
      ∫ ω, Complex.exp (Complex.I * (t.fst * A ω + t.snd * B ω : ℝ)) ∂ν := by
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]; rfl

lemma charFun_one {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {A : Ω → ℝ} (hA : Measurable A) (t : ℝ) :
    charFun (ν.map A) t = ∫ ω, Complex.exp (Complex.I * (t * A ω : ℝ)) ∂ν := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only; congr 1; push_cast; ring

/-- Lévy's theorem for pairs of real variables. -/
lemma levy_pair [l.IsCountablyGenerated] {X Y : ι → Ω → ℝ} {X' Y' : Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hX' : Measurable X') (hY' : Measurable Y')
    (h : ∀ u v : ℝ, Tendsto (fun i => ∫ ω, Complex.exp (Complex.I * (u * X i ω + v * Y i ω : ℝ)) ∂μ) l
      (𝓝 (∫ ω, Complex.exp (Complex.I * (u * X' ω + v * Y' ω : ℝ)) ∂μ'))) :
    TendstoInDistribution (fun i ω => (X i ω, Y i ω)) l (fun ω => (X' ω, Y' ω)) (fun _ => μ) μ' := by
  have h1 : TendstoInDistribution (fun i ω => WithLp.toLp 2 (X i ω, Y i ω)) l
      (fun ω => WithLp.toLp 2 (X' ω, Y' ω)) (fun _ => μ) μ' := by
    refine levy (fun i => by have := hX i; have := hY i; fun_prop) (by fun_prop) fun t => ?_
    rw [charFun_pair _ hX' hY']
    exact (h t.fst t.snd).congr fun i => (charFun_pair _ (hX i) (hY i) t).symm
  exact h1.continuous_comp (g := WithLp.ofLp) (by fun_prop)

/-- Lévy's theorem for one real variable. -/
lemma levy_real [l.IsCountablyGenerated] {X : ι → Ω → ℝ} {X' : Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX' : Measurable X')
    (h : ∀ u : ℝ, Tendsto (fun i => ∫ ω, Complex.exp (Complex.I * (u * X i ω : ℝ)) ∂μ) l
      (𝓝 (∫ ω, Complex.exp (Complex.I * (u * X' ω : ℝ)) ∂μ'))) :
    TendstoInDistribution X l X' (fun _ => μ) μ' := by
  refine levy hX hX' fun t => ?_
  rw [charFun_one _ hX']
  exact (h t).congr fun i => (charFun_one _ (hX i) t).symm

/-- Probabilities of sets whose boundary is null for the limit. -/
lemma dist_prob {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [HasOuterApproxClosed E] {X : ι → Ω → E} {X' : Ω' → E} (h : TendstoInDistribution X l X' (fun _ => μ) μ')
    (hX : ∀ i, Measurable (X i)) (hX' : Measurable X') {A : Set E} (hA : MeasurableSet A)
    (h0 : μ' (X' ⁻¹' frontier A) = 0) :
    Tendsto (fun i => μ.real (X i ⁻¹' A)) l (𝓝 (μ'.real (X' ⁻¹' A))) := by
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto (E := A) (by
    simp only [ProbabilityMeasure.coe_mk]
    rw [Measure.map_apply hX' isClosed_frontier.measurableSet]; exact h0)
  simp only [ProbabilityMeasure.coe_mk] at h1
  rw [Measure.map_apply hX' hA] at h1
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1).congr fun i => ?_
  simp only [Function.comp]; rw [Measure.map_apply (hX i) hA]; rfl

/-- A transform tending to one means convergence to zero in probability. -/
lemma prob_of_char [l.IsCountablyGenerated] {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (h : ∀ u : ℝ, Tendsto (fun i => ∫ ω, Complex.exp (Complex.I * (u * X i ω : ℝ)) ∂μ) l (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun i => μ.real {ω | ε ≤ |X i ω|}) l (𝓝 0) := by
  have h1 : TendstoInDistribution X l (fun _ : Ω => (0 : ℝ)) (fun _ => μ) μ :=
    levy_real hX measurable_const fun u => by simpa using h u
  have hc : IsClosed {x : ℝ | ε ≤ |x|} := isClosed_le continuous_const continuous_abs
  have h2 := dist_prob h1 hX measurable_const (A := {x | ε ≤ |x|}) hc.measurableSet (by
    have : (fun _ : Ω => (0 : ℝ)) ⁻¹' frontier {x | ε ≤ |x|} = ∅ := by
      ext ω; simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro h
      have := hc.frontier_subset h
      simp only [mem_ofPred_eq, abs_zero] at this; linarith
    rw [this, measure_empty])
  have e : (fun _ : Ω => (0 : ℝ)) ⁻¹' {x | ε ≤ |x|} = ∅ := by
    ext ω; simpa using hε
  rw [e, measureReal_empty] at h2
  exact h2

end PlanarShortWindows
