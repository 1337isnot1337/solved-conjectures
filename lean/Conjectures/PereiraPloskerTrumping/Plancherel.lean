module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # An integrability criterion for Fourier transforms -/

@[expose] public section

open MeasureTheory Set Filter Topology FourierTransform SchwartzMap
open scoped ContDiff

namespace PereiraPloskerTrumping

lemma continuous_fourier {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop) hf

/-- The pointwise Fourier transform of an integrable square integrable function represents its
`L²` transform. -/
lemma fourier_ae_eq {f : ℝ → ℂ} (hf : Integrable f) (h2 : MemLp f 2) :
    𝓕 f =ᵐ[volume] (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  refine ae_eq_of_integral_contDiff_smul_eq (continuous_fourier hf).locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num)) fun g hg hgs => ?_
  have hG1 : HasCompactSupport fun x => (g x : ℂ) := hgs.comp_left (g := Complex.ofReal) rfl
  have hG2 : ContDiff ℝ ∞ fun x => (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
  set G : 𝓢(ℝ, ℂ) := hG1.toSchwartzMap hG2 with hG
  have h1 := congrArg (fun T => T G) (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h1
  have h3 : ∫ x, (𝓕 G) x • (h2.toLp f) x = ∫ x, (𝓕 G) x • f x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  have h4 : ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x = ∫ x, G x • 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      (μ := volume) (ν := volume) Real.continuous_fourierChar (by fun_prop) G.integrable hf
  rw [h3] at h1
  have h5 := h4.symm.trans h1
  simpa [hG] using h5

lemma plancherel {f : ℝ → ℂ} (hf : Integrable f) (h2 : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ ∫ t, ‖𝓕 f t‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hae := fourier_ae_eq hf h2
  have hm : MemLp (𝓕 f) 2 := (memLp_congr_ae hae).2 (Lp.memLp _)
  refine ⟨hm, ?_⟩
  have h1 : ‖(𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ))‖ = ‖h2.toLp f‖ := Lp.norm_fourier_eq _
  have key : ∀ {g : ℝ → ℂ} (hg : MemLp g 2), ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    intro g hg
    have := L2.inner_def (𝕜 := ℂ) (hg.toLp g) (hg.toLp g)
    have h3 := congrArg Complex.re this
    rw [inner_self_eq_norm_sq_to_K] at h3
    have h4 : ∫ a, inner ℂ ((hg.toLp g) a) ((hg.toLp g) a) = ((∫ x, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [h4, Complex.ofReal_re] at h3
    rw [← h3]
    norm_cast
  have h2' : hm.toLp (𝓕 f) = 𝓕 (h2.toLp f) := by
    refine Lp.ext ?_
    exact hm.coeFn_toLp.trans hae
  rw [← key hm, ← key h2, h2', h1]

/-- A differentiable function supported at scale `r` and controlled by `A` there has a Fourier
transform of integral norm at most `4 A`. -/
lemma integrable_fourier_of_scale {f : ℝ → ℂ} {r A : ℝ} (hr : 0 < r) (hA : 0 < A)
    (hd : Differentiable ℝ f) (hs : ∀ x, r < |x| → f x = 0) (hs' : ∀ x, r < |x| → deriv f x = 0)
    (hb : ∀ x, ‖f x‖ ≤ A) (hb' : ∀ x, ‖deriv f x‖ ≤ A / r) :
    Integrable (𝓕 f) ∧ ∫ t, ‖𝓕 f t‖ ≤ 4 * A := by
  -- integrability of bounded functions with support in `[-r, r]`
  have main : ∀ {g : ℝ → ℂ} {C : ℝ}, AEStronglyMeasurable g → (∀ x, r < |x| → g x = 0) →
      (∀ x, ‖g x‖ ≤ C) → Integrable g ∧ MemLp g 2 ∧ ∫ x, ‖g x‖ ^ 2 ≤ 2 * r * C ^ 2 := by
    intro g C hgm hg0 hgC
    have hC : 0 ≤ C := (norm_nonneg _).trans (hgC 0)
    have hsupp : Function.support g ⊆ Icc (-r) r := fun x hx => by
      by_contra h
      exact hx (hg0 x (by by_contra h'; exact h (abs_le.1 (not_lt.1 h'))))
    have hI : Integrable g := by
      rw [← integrableOn_iff_integrable_of_support_subset hsupp]
      exact Measure.integrableOn_of_bounded (M := C) (by simp) hgm (Eventually.of_forall hgC)
    have hle : ∀ x, ‖g x‖ ^ 2 ≤ (Icc (-r) r).indicator (fun _ => C ^ 2) x := by
      intro x
      by_cases h : x ∈ Icc (-r) r
      · rw [indicator_of_mem h]
        have := hgC x
        gcongr
      · rw [indicator_of_notMem h, Function.notMem_support.1 fun h' => h (hsupp h')]; simp
    have hindI : Integrable ((Icc (-r) r).indicator fun _ : ℝ => C ^ 2) :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    have hI2 : Integrable fun x => ‖g x‖ ^ 2 :=
      hindI.mono' (hgm.norm.pow 2) (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hle x)
    refine ⟨hI, (memLp_two_iff_integrable_sq_norm hgm).2 hI2, ?_⟩
    refine (integral_mono hI2 hindI hle).trans (le_of_eq ?_)
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  obtain ⟨f1, f2, f3⟩ := main hd.continuous.aestronglyMeasurable hs hb
  obtain ⟨g1, g2, g3⟩ := main (measurable_deriv f).aestronglyMeasurable hs' hb'
  obtain ⟨p1, p2⟩ := plancherel f1 f2
  obtain ⟨q1, q2⟩ := plancherel g1 g2
  rw [Real.fourier_deriv f1 hd g1] at q1 q2
  have hq : ∀ t : ℝ, ‖(2 * Real.pi * Complex.I * t) • 𝓕 f t‖ ^ 2 =
      (2 * Real.pi) ^ 2 * (t ^ 2 * ‖𝓕 f t‖ ^ 2) := by
    intro t
    have hpi := Real.pi_pos
    have : ‖(2 * Real.pi * Complex.I * t : ℂ)‖ = 2 * Real.pi * |t| := by
      simp [abs_of_pos hpi]
    rw [norm_smul, this, mul_pow, mul_pow, sq_abs]; ring
  have i1 : Integrable fun t => ‖𝓕 f t‖ ^ 2 := p1.integrable_norm_pow (by norm_num)
  have i2 : Integrable fun t => t ^ 2 * ‖𝓕 f t‖ ^ 2 := by
    have h := q1.integrable_norm_pow (by norm_num)
    have h2 : Integrable fun t : ℝ => (2 * Real.pi) ^ 2 * (t ^ 2 * ‖𝓕 f t‖ ^ 2) := by
      refine h.congr (Eventually.of_forall fun t => ?_)
      have := hq t
      simpa using this
    have h3 := h2.const_mul (((2 * Real.pi) ^ 2)⁻¹)
    refine h3.congr (Eventually.of_forall fun t => ?_)
    have hpi := Real.pi_pos
    dsimp only
    field_simp
  simp only [hq] at q2
  rw [integral_const_mul] at q2
  have b1 : ∫ t, ‖𝓕 f t‖ ^ 2 ≤ 2 * r * A ^ 2 := p2 ▸ f3
  have b2 : ∫ t, t ^ 2 * ‖𝓕 f t‖ ^ 2 ≤ A ^ 2 / r := by
    have h1 : (2 * Real.pi) ^ 2 * ∫ t, t ^ 2 * ‖𝓕 f t‖ ^ 2 ≤ 2 * r * (A / r) ^ 2 := q2 ▸ g3
    have h2 : 0 ≤ ∫ t, t ^ 2 * ‖𝓕 f t‖ ^ 2 := integral_nonneg fun t => by positivity
    have h3 : 2 * r * (A / r) ^ 2 = 2 * (A ^ 2 / r) := by field_simp
    rw [h3] at h1
    have h4 : 2 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith
  -- the comparison function
  have hc : Integrable fun t : ℝ => (1 + (t * r) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_right' hr.ne'
  have hcI : ∫ t : ℝ, (1 + (t * r) ^ 2)⁻¹ = Real.pi / r := by
    rw [Measure.integral_comp_mul_right (fun t : ℝ => (1 + t ^ 2)⁻¹), integral_univ_inv_one_add_sq,
      abs_of_pos (inv_pos.2 hr), smul_eq_mul]; ring
  set K : ℝ → ℝ := fun t => A * r / 2 * (1 + (t * r) ^ 2)⁻¹ +
    (1 / (2 * A * r) * ‖𝓕 f t‖ ^ 2 + r / (2 * A) * (t ^ 2 * ‖𝓕 f t‖ ^ 2)) with hK
  have hKi : Integrable K := (hc.const_mul _).add ((i1.const_mul _).add (i2.const_mul _))
  have hle : ∀ t, ‖𝓕 f t‖ ≤ K t := by
    intro t
    set y := ‖𝓕 f t‖
    set D := 1 + (t * r) ^ 2 with hD
    have hD0 : 0 < D := by positivity
    have e : K t = (A * r) / 2 * D⁻¹ + D / (2 * (A * r)) * y ^ 2 := by
      simp only [hK, hD]; field_simp; ring
    rw [e]
    have hAr : 0 < A * r := mul_pos hA hr
    have h1 : 0 ≤ (A * r - D * y) ^ 2 / (2 * (A * r) * D) := by positivity
    have h2 : (A * r - D * y) ^ 2 / (2 * (A * r) * D) =
        (A * r) / 2 * D⁻¹ + D / (2 * (A * r)) * y ^ 2 - y := by field_simp; ring
    linarith
  have hFi : Integrable (𝓕 f) := hKi.mono' (continuous_fourier f1).aestronglyMeasurable
    (Eventually.of_forall hle)
  refine ⟨hFi, (integral_mono hFi.norm hKi hle).trans ?_⟩
  have hsum : Integrable fun t : ℝ => 1 / (2 * A * r) * ‖𝓕 f t‖ ^ 2 +
    r / (2 * A) * (t ^ 2 * ‖𝓕 f t‖ ^ 2) := (i1.const_mul _).add (i2.const_mul _)
  simp only [hK]
  rw [integral_add (hc.const_mul _) hsum, integral_add (i1.const_mul _) (i2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hcI]
  have c1 : A * r / 2 * (Real.pi / r) = A * Real.pi / 2 := by field_simp
  have c2 : 1 / (2 * A * r) * ∫ t, ‖𝓕 f t‖ ^ 2 ≤ A := by
    calc _ ≤ 1 / (2 * A * r) * (2 * r * A ^ 2) := by gcongr
      _ = A := by field_simp
  have c3 : r / (2 * A) * ∫ t, t ^ 2 * ‖𝓕 f t‖ ^ 2 ≤ A / 2 := by
    calc _ ≤ r / (2 * A) * (A ^ 2 / r) := by gcongr
      _ = A / 2 := by field_simp
  rw [c1]
  nlinarith [Real.pi_lt_four]

end PereiraPloskerTrumping
