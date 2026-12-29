import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.DiscriminantsAndCapacity.Parseval

/-!
# The area inequality for Faber polynomials

Let `f` be the exterior map of the lemniscate `|p| ≤ 1`, and let `F` be a polynomial with
`F (f ζ) = ζ ^ k + ∑_l β_l ζ ^ (-(l+1))`. Then `∑_l (l+1) |β_l| ^ 2 ≤ k`. This is the part of
Grunsky's inequality that the proof of Theorem 2 needs. It says that the integral of `|F'| ^ 2`
over the inside of the image of a circle is not negative. We integrate with a smooth cutoff that
is a function of `|p| ^ 2`, so that Green's formula is needed only for functions with compact
support in the whole plane.
-/

open Finset Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace DiscriminantsAndCapacity

noncomputable section

/-- Green's formula for a function with compact support. -/
private lemma integral_dbar {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ z, (fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I) = 0 := by
  have hint : ∀ v : ℂ, Integrable (fun z => fderiv ℝ g z v) := by
    intro v
    refine Continuous.integrable_of_hasCompactSupport
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const) ?_
    exact (hc.fderiv ℝ).mono' (fun z hz => subset_closure fun h => hz (by simp [h]))
  have hzero : ∀ v : ℂ, ∫ z, fderiv ℝ g z v = 0 := by
    intro v
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
      (f := fun _ : ℂ => (1 : ℂ)) (g := g) (v := v) (by simp) (by simpa using hint v)
      (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
      (fun _ _ => differentiableAt_const _) (fun z _ => hg.differentiable one_ne_zero z)
    simpa using h
  rw [integral_add (hint 1) ((hint _).const_mul _), integral_const_mul, hzero, hzero]
  simp

/-- The function that is integrated in the plane. -/
private def Psi (c : ℝ → ℝ) (p F : Polynomial ℂ) (z : ℂ) : ℂ :=
  ((deriv c (‖p.eval z‖ ^ 2) : ℝ) : ℂ) * (p.eval z * conj (p.derivative.eval z)) *
    (conj (F.eval z) * F.derivative.eval z)

private lemma hasFDerivAt_poly (p : Polynomial ℂ) (z : ℂ) :
    HasFDerivAt (𝕜 := ℝ) (fun z => p.eval z)
      ((ContinuousLinearMap.toSpanSingleton ℂ (p.derivative.eval z)).restrictScalars ℝ) z :=
  (p.hasDerivAt z).hasFDerivAt.restrictScalars ℝ

private lemma contDiff_poly (p : Polynomial ℂ) : ContDiff ℝ 1 fun z => p.eval z :=
  by
  have h : ContDiff ℂ 1 fun z => Polynomial.aeval z p := p.contDiff_aeval 1
  simpa using h.restrict_scalars ℝ

/-- The integral of `|F'| ^ 2` with the cutoff `c (|p| ^ 2)` is not negative, and Green's formula
expresses it by the integral of `Psi`. -/
private lemma integral_Psi_re_nonpos {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c) (hc0 : ∀ t, 0 ≤ c t) {b : ℝ}
    (hcb : ∀ t, b ≤ t → c t = 0) {p : Polynomial ℂ} (hp : 0 < p.degree) (F : Polynomial ℂ) :
    (∫ z, Psi c p F z).re ≤ 0 := by
  set g : ℂ → ℂ := fun z => (c (‖p.eval z‖ ^ 2) : ℂ) * (conj (F.eval z) * F.derivative.eval z)
    with hg
  have hq : ContDiff ℝ 1 fun z => ‖p.eval z‖ ^ 2 := (contDiff_poly p).norm_sq ℝ
  have hcq : ContDiff ℝ 1 fun z => (c (‖p.eval z‖ ^ 2) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hc.comp hq)
  have hconj : ContDiff ℝ 1 fun z => conj (F.eval z) :=
    Complex.conjCLE.contDiff.comp (contDiff_poly F)
  have hgd : ContDiff ℝ 1 g := hcq.mul (hconj.mul (contDiff_poly F.derivative))
  have hsupp : ∀ (h : ℂ → ℂ), (∀ z, b ≤ ‖p.eval z‖ ^ 2 → h z = 0) → HasCompactSupport h := by
    intro h hh
    have hlarge : Tendsto (fun z => ‖p.eval z‖) (cocompact ℂ) atTop :=
      p.tendsto_norm_atTop hp tendsto_norm_cocompact_atTop
    have hev : ∀ᶠ z in cocompact ℂ, max 1 b ≤ ‖p.eval z‖ := hlarge.eventually_ge_atTop _
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 hev
    refine HasCompactSupport.intro hK fun z hz => hh z ?_
    have h1 : max 1 b ≤ ‖p.eval z‖ := hKs hz
    have h2 := (le_max_left 1 b).trans h1
    have h3 := (le_max_right 1 b).trans h1
    nlinarith
  have hgc : HasCompactSupport g := hsupp g fun z hz => by rw [hg]; simp [hcb _ hz]
  have hderiv : ∀ z, fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I =
      2 * ((c (‖p.eval z‖ ^ 2) * ‖F.derivative.eval z‖ ^ 2 : ℝ) : ℂ) + 2 * Psi c p F z := by
    intro z
    have h1 := ((hc.differentiable one_ne_zero (‖p.eval z‖ ^ 2)).hasDerivAt.comp_hasFDerivAt z
      (hasFDerivAt_poly p z).norm_sq)
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp z h1
    have h3 := Complex.conjCLE.hasFDerivAt.comp z (hasFDerivAt_poly F z)
    have h4 := h2.mul (h3.mul (hasFDerivAt_poly F.derivative z))
    have h5 : fderiv ℝ g z = _ := h4.fderiv
    have hv : ∀ v, fderiv ℝ g z v =
        ((deriv c (‖p.eval z‖ ^ 2) * (2 * (v * p.derivative.eval z * conj (p.eval z)).re) : ℝ) : ℂ) *
          (conj (F.eval z) * F.derivative.eval z) +
        (c (‖p.eval z‖ ^ 2) : ℂ) * (conj (v * F.derivative.eval z) * F.derivative.eval z +
          conj (F.eval z) * (v * F.derivative.derivative.eval z)) := by
      intro v
      rw [h5]
      simp [Complex.inner, smul_eq_mul]
      ring
    have hq' : (‖F.derivative.eval z‖ ^ 2 : ℂ) =
        conj (F.derivative.eval z) * F.derivative.eval z := (Complex.conj_mul' _).symm
    have hI : ∀ w : ℂ, ((w.re : ℝ) : ℂ) + Complex.I * ((Complex.I * w).re : ℝ) = conj w := by
      intro w
      apply Complex.ext <;> simp
    have h6 := hI (p.derivative.eval z * conj (p.eval z))
    rw [map_mul, Complex.conj_conj] at h6
    rw [hv, hv, mul_assoc Complex.I (p.derivative.eval z), one_mul]
    unfold Psi
    push_cast
    rw [hq', mul_comm (p.eval z), ← h6]
    simp only [map_mul, map_one, Complex.conj_I]
    linear_combination (-(c (‖p.eval z‖ ^ 2) : ℂ) * (conj (F.derivative.eval z) *
      F.derivative.eval z) + (c (‖p.eval z‖ ^ 2) : ℂ) * (conj (F.eval z) *
      F.derivative.derivative.eval z)) * Complex.I_sq
  have hint1 : Integrable fun z =>
      2 * ((c (‖p.eval z‖ ^ 2) * ‖F.derivative.eval z‖ ^ 2 : ℝ) : ℂ) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hsupp _ fun z hz => by simp [hcb _ hz])
    have := hcq.continuous
    have := F.derivative.continuous
    push_cast
    fun_prop
  have hint2 : Integrable fun z => 2 * Psi c p F z := by
    have h : (fun z => 2 * Psi c p F z) = fun z =>
        (fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I) -
          2 * ((c (‖p.eval z‖ ^ 2) * ‖F.derivative.eval z‖ ^ 2 : ℝ) : ℂ) := by
      funext z; rw [hderiv]; ring
    rw [h]
    refine Integrable.sub ?_ hint1
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have := hgd.continuous_fderiv one_ne_zero
      fun_prop
    · exact (hgc.fderiv ℝ).mono' (fun z hz => subset_closure fun h => hz (by simp [h]))
  have hmain := integral_dbar hgd hgc
  simp_rw [hderiv] at hmain
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul, integral_complex_ofReal,
    ← mul_add] at hmain
  have h0 := (mul_eq_zero.1 hmain).resolve_left two_ne_zero
  have h1 := congrArg Complex.re h0
  rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h1
  have h2 : 0 ≤ ∫ z, c (‖p.eval z‖ ^ 2) * ‖F.derivative.eval z‖ ^ 2 :=
    integral_nonneg fun z => mul_nonneg (hc0 _) (by positivity)
  linarith

private lemma det_smul (a : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.normSq_apply]

/-- The integral of `Psi` in the coordinates `r, θ` of the exterior of the unit disc. The cutoff
`c` is constant outside `r₁ ^ (2m) ≤ t ≤ r₂ ^ (2m)`. -/
private lemma integral_Psi_eq {m : ℕ} (hm : 1 ≤ m) {p : Polynomial ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f exterior) (hinj : Set.InjOn f exterior)
    (him : f '' exterior = outside p) (hpf : ∀ ζ ∈ exterior, p.eval (f ζ) = ζ ^ m)
    (F : Polynomial ℂ) {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c) {r₁ r₂ : ℝ} (hr₁ : 1 < r₁) (hr₂0 : 0 ≤ r₂)
    (hca : ∀ t ≤ r₁ ^ (2 * m), deriv c t = 0) (hcb : ∀ t, r₂ ^ (2 * m) ≤ t → deriv c t = 0) :
    let K : ℝ → ℝ → ℂ := fun r θ => (r * Complex.exp (θ * Complex.I)) *
      deriv (fun ζ => F.eval (f ζ)) (r * Complex.exp (θ * Complex.I)) *
      conj (F.eval (f (r * Complex.exp (θ * Complex.I))))
    let w : ℝ → ℝ := fun r => deriv c (r ^ (2 * m)) * (m * r ^ (2 * m - 1))
    IntegrableOn (fun r => (w r : ℂ) * ∫ θ in Set.Ioo (-Real.pi) Real.pi, K r θ)
      (Set.Ioc r₁ r₂) ∧
    ∫ z, Psi c p F z =
      ∫ r in Set.Ioc r₁ r₂, (w r : ℂ) * ∫ θ in Set.Ioo (-Real.pi) Real.pi, K r θ := by
  intro K w
  set G : ℂ → ℂ := fun ζ => F.eval (f ζ) with hGdef
  have hGd : DifferentiableOn ℂ G exterior := F.differentiable.comp_differentiableOn hf
  set H : ℂ → ℂ := fun ζ => ((deriv c (‖ζ‖ ^ (2 * m)) * (m * ‖ζ‖ ^ (2 * (m - 1))) : ℝ) : ℂ) *
    (ζ * deriv G ζ * conj (G ζ)) with hH
  have hdc : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hHc : ContinuousOn H exterior := by
    have h1 : ContinuousOn (deriv G) exterior := (hGd.deriv isOpen_exterior).continuousOn
    have h2 : ContinuousOn (fun ζ => conj (G ζ)) exterior :=
      Complex.continuous_conj.comp_continuousOn hGd.continuousOn
    refine ContinuousOn.mul (Continuous.continuousOn ?_) ((continuousOn_id.mul h1).mul h2)
    fun_prop
  -- the integral over the exterior
  have hstep1 : ∫ z, Psi c p F z = ∫ ζ in exterior, H ζ := by
    have h0 : ∫ z in outside p, Psi c p F z = ∫ z, Psi c p F z := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have h1 : ‖p.eval z‖ ≤ 1 := not_lt.1 hz
      have h2 : ‖p.eval z‖ ^ 2 ≤ r₁ ^ (2 * m) :=
        (pow_le_one₀ (norm_nonneg _) h1).trans (one_le_pow₀ hr₁.le)
      simp [Psi, hca _ h2]
    have hder : ∀ ζ ∈ exterior, HasDerivAt f (deriv f ζ) ζ := fun ζ hζ =>
      (hf.differentiableAt (isOpen_exterior.mem_nhds hζ)).hasDerivAt
    rw [← h0, ← him, integral_image_eq_integral_abs_det_fderiv_smul volume
      isOpen_exterior.measurableSet
      (fun ζ hζ => ((hder ζ hζ).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj]
    refine setIntegral_congr_fun isOpen_exterior.measurableSet fun ζ hζ => ?_
    have h3 : deriv G ζ = F.derivative.eval (f ζ) * deriv f ζ :=
      ((F.hasDerivAt (f ζ)).comp ζ (hder ζ hζ)).deriv
    have h4 : p.derivative.eval (f ζ) * deriv f ζ = m * ζ ^ (m - 1) := by
      have h5 := (p.hasDerivAt (f ζ)).comp ζ (hder ζ hζ)
      have h6 : HasDerivAt (fun ζ => p.eval (f ζ)) (m * ζ ^ (m - 1)) ζ :=
        (hasDerivAt_pow m ζ).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_exterior.mem_nhds hζ) fun w hw => hpf w hw)
      exact h5.unique h6
    simp only [det_smul, Psi, hH, abs_of_nonneg (sq_nonneg ‖deriv f ζ‖), Complex.real_smul]
    rw [hpf ζ hζ, norm_pow, ← pow_mul, mul_comm m 2, h3]
    have h7 : ((‖deriv f ζ‖ ^ 2 : ℝ) : ℂ) = conj (deriv f ζ) * deriv f ζ := by
      push_cast; exact (Complex.conj_mul' _).symm
    have h8 : ((‖ζ‖ ^ (2 * (m - 1)) : ℝ) : ℂ) = conj ζ ^ (m - 1) * ζ ^ (m - 1) := by
      rw [pow_mul, ← mul_pow, Complex.conj_mul']; push_cast; rfl
    have h9 := congrArg conj h4
    simp only [map_mul, map_pow, map_natCast] at h9
    have h10 : ζ ^ m = ζ ^ (m - 1) * ζ := by rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [h7, h10, Complex.ofReal_mul, Complex.ofReal_mul, h8]
    push_cast
    linear_combination ((deriv c (‖ζ‖ ^ (2 * m)) : ℝ) : ℂ) * ζ ^ (m - 1) * ζ *
      conj (F.eval (f ζ)) * F.derivative.eval (f ζ) * deriv f ζ * h9
  -- polar coordinates
  have hpolar : ∀ r θ : ℝ, Complex.polarCoord.symm (r, θ) = r * Complex.exp (θ * Complex.I) := by
    intro r θ
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    push_cast; rfl
  have hnorm : ∀ r θ : ℝ, 0 < r → ‖(r * Complex.exp (θ * Complex.I) : ℂ)‖ = r := by
    intro r θ hr
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hval : ∀ r θ : ℝ, 0 < r →
      (r : ℝ) • H (r * Complex.exp (θ * Complex.I)) = (w r : ℂ) * K r θ := by
    intro r θ hr
    simp only [hH, w, K, hnorm r θ hr, Complex.real_smul]
    have : r ^ (2 * m - 1) = r * r ^ (2 * (m - 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]
    push_cast
    ring
  have hr₁0 : 0 < r₁ := one_pos.trans hr₁
  have hwz : ∀ r : ℝ, 0 < r → r ∉ Set.Ioc r₁ r₂ → w r = 0 := by
    intro r hr0 hr
    have hz : deriv c (r ^ (2 * m)) = 0 := by
      by_cases h1 : r ≤ r₁
      · exact hca _ (pow_le_pow_left₀ hr0.le h1 _)
      · have h2 : ¬ r ≤ r₂ := fun h2 => hr ⟨not_le.1 h1, h2⟩
        exact hcb _ (pow_le_pow_left₀ hr₂0 (not_le.1 h2).le _)
    simp [w, hz]
  have hstep2 : ∫ ζ in exterior, H ζ =
      ∫ q in Set.Ioc r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi, (w q.1 : ℂ) * K q.1 q.2 := by
    rw [← integral_indicator isOpen_exterior.measurableSet, ← Complex.integral_comp_polarCoord_symm]
    have hsub : Set.Ioc r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      exact ⟨hr₁0.trans hr.1, hθ⟩
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet hsub]
    · refine setIntegral_congr_fun polarCoord.open_target.measurableSet ?_
      rintro ⟨r, θ⟩ ⟨hr0, hθ⟩
      simp only [hpolar]
      by_cases hmem : (r * Complex.exp (θ * Complex.I) : ℂ) ∈ exterior
      · rw [Set.indicator_of_mem hmem, hval r θ hr0]
      · have hr1 : r ≤ 1 := by
          have := not_lt.1 (show ¬ 1 < ‖_‖ from hmem)
          rwa [hnorm r θ hr0] at this
        rw [Set.indicator_of_notMem hmem, smul_zero,
          hwz r hr0 fun h => absurd (hr₁.trans h.1) (not_lt.2 hr1), Complex.ofReal_zero, zero_mul]
    · rintro ⟨r, θ⟩ ⟨hq, hnot⟩
      simp only
      rw [hwz r hq.1 fun h => hnot ⟨h, hq.2⟩, Complex.ofReal_zero, zero_mul]
  have hint : IntegrableOn (fun q : ℝ × ℝ => (w q.1 : ℂ) * K q.1 q.2)
      (Set.Ioc r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    have hcont : ContinuousOn (fun q : ℝ × ℝ => (w q.1 : ℂ) * K q.1 q.2)
        (Set.Icc r₁ r₂ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
      have h1 : ContinuousOn (fun q : ℝ × ℝ => q.1 • H (q.1 * Complex.exp (q.2 * Complex.I)))
          (Set.Icc r₁ r₂ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
        refine continuousOn_fst.smul (hHc.comp (Continuous.continuousOn (by fun_prop)) ?_)
        rintro ⟨r, θ⟩ ⟨hr, -⟩
        change 1 < ‖_‖
        rw [hnorm r θ (hr₁0.trans_le hr.1)]; exact hr₁.trans_le hr.1
      refine h1.congr ?_
      rintro ⟨r, θ⟩ ⟨hr, -⟩
      exact (hval r θ (hr₁0.trans_le hr.1)).symm
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hinner : ∀ r : ℝ, ∫ θ in Set.Ioo (-Real.pi) Real.pi, (w r : ℂ) * K r θ =
      (w r : ℂ) * ∫ θ in Set.Ioo (-Real.pi) Real.pi, K r θ := fun r => integral_const_mul _ _
  constructor
  · have h := hint
    rw [IntegrableOn, ← Measure.prod_restrict] at h
    simpa only [hinner, IntegrableOn] using h.integral_prod_left
  · rw [hstep1, hstep2, Measure.volume_eq_prod, setIntegral_prod _ hint]
    simp only [hinner]

/-- **The area inequality.** Let `f` be the exterior map of the lemniscate `|p| ≤ 1`, and let `F`
be a polynomial such that `F (f ζ) = ζ ^ k + E (ζ⁻¹)` with `E` analytic in the unit disc and
`E 0 = 0`. Then the coefficients `β_l` in `F (f ζ) = ζ ^ k + ∑_l β_l ζ ^ (-(l+1))` satisfy
`∑_l (l+1) |β_l| ^ 2 ≤ k`. -/
theorem area_inequality {m : ℕ} (hm : 1 ≤ m) {p : Polynomial ℂ} (hpd : p.natDegree = m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f exterior) (hinj : Set.InjOn f exterior)
    (him : f '' exterior = outside p) (hpf : ∀ ζ ∈ exterior, p.eval (f ζ) = ζ ^ m)
    (F : Polynomial ℂ) {E : ℂ → ℂ} {k : ℕ} (hE : DifferentiableOn ℂ E (Metric.ball 0 1))
    (hE0 : E 0 = 0) (hF : ∀ ζ ∈ exterior, F.eval (f ζ) = ζ ^ k + E ζ⁻¹) :
    ∃ β : ℕ → ℂ,
      (∀ ζ ∈ exterior, HasSum (fun l => β l * ζ⁻¹ ^ (l + 1)) (F.eval (f ζ) - ζ ^ k)) ∧
      ∀ L : ℕ, ∑ l ∈ range L, (l + 1) * ‖β l‖ ^ 2 ≤ (k : ℝ) := by
  obtain ⟨β, hβ, hbound⟩ := circle_bound (G := fun ζ => F.eval (f ζ)) hE hE0 hF
  refine ⟨β, hβ, fun L => ?_⟩
  by_contra hcon
  push Not at hcon
  set q : ℝ → ℝ := fun r =>
    k * r ^ (2 * k) - ∑ l ∈ range L, (l + 1) * (‖β l‖ ^ 2 * r⁻¹ ^ (2 * (l + 1))) with hq
  have hq1 : q 1 < 0 := by simpa [hq] using hcon
  have hqc : ContinuousAt q 1 := by
    have : ContinuousAt (fun r : ℝ => r⁻¹) 1 := continuousAt_inv₀ one_ne_zero
    fun_prop
  obtain ⟨r₂, hr₂, hqr₂⟩ : ∃ r₂ : ℝ, 1 < r₂ ∧ q r₂ < 0 := by
    have h1 : ∀ᶠ r in 𝓝[>] (1 : ℝ), q r < 0 :=
      (hqc.eventually_lt_const hq1).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, h, h'⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, h', h⟩
  have hqmono : ∀ r, 1 < r → r ≤ r₂ → q r ≤ q r₂ := by
    intro r hr hrr
    have hr0 : 0 < r := by linarith
    refine sub_le_sub (by gcongr) (Finset.sum_le_sum fun l _ => ?_)
    have : r₂⁻¹ ≤ r⁻¹ := inv_anti₀ hr0 hrr
    have h2 : 0 ≤ r₂⁻¹ := by positivity
    gcongr
  set r₁ := (1 + r₂) / 2 with hr₁def
  have hr₁ : 1 < r₁ := by rw [hr₁def]; linarith
  have hr₁₂ : r₁ < r₂ := by rw [hr₁def]; linarith
  set a := r₁ ^ (2 * m) with ha
  set b := r₂ ^ (2 * m) with hb
  have hab : a < b := pow_lt_pow_left₀ hr₁₂ (by linarith) (by omega)
  -- the cutoff
  set c : ℝ → ℝ := fun t => Real.smoothTransition ((b - t) / (b - a)) with hcdef
  have hc : ContDiff ℝ 1 c := by
    have : ContDiff ℝ 1 fun t : ℝ => (b - t) / (b - a) := by fun_prop
    exact (Real.smoothTransition.contDiff (n := 1)).comp this
  have hca : ∀ t ≤ a, c t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by linarith)]; linarith)
  have hcb : ∀ t, b ≤ t → c t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hda : ∀ t ≤ a, deriv c t = 0 := fun t ht => IsLocalMax.deriv_eq_zero
    (Filter.Eventually.of_forall fun s => by rw [hca t ht]; exact Real.smoothTransition.le_one _)
  have hdb : ∀ t, b ≤ t → deriv c t = 0 := fun t ht => IsLocalMin.deriv_eq_zero
    (Filter.Eventually.of_forall fun s => by rw [hcb t ht]; exact Real.smoothTransition.nonneg _)
  have hanti : Antitone c := fun s t hst => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  obtain ⟨hint, heq⟩ := integral_Psi_eq hm hf hinj him hpf F hc hr₁ (by linarith) hda hdb
  have hnonpos := integral_Psi_re_nonpos hc (fun _ => Real.smoothTransition.nonneg _) hcb
    (p := p) (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)) F
  rw [heq] at hnonpos
  set w : ℝ → ℝ := fun r => deriv c (r ^ (2 * m)) * (m * r ^ (2 * m - 1)) with hw
  have hdc : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hwc : Continuous w := by fun_prop
  -- the integral of the weight
  have hwint : ∫ r in Set.Ioc r₁ r₂, w r = -(1 / 2) := by
    rw [← intervalIntegral.integral_of_le hr₁₂.le]
    have hder : ∀ r ∈ Set.uIcc r₁ r₂, HasDerivAt (fun r => 1 / 2 * c (r ^ (2 * m))) (w r) r := by
      intro r _
      have h1 := ((hc.differentiable one_ne_zero (r ^ (2 * m))).hasDerivAt.comp r
        (hasDerivAt_pow (2 * m) r)).const_mul (1 / 2)
      refine h1.congr_deriv ?_
      rw [hw]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hwc.intervalIntegrable _ _),
      ← ha, ← hb, hca a le_rfl, hcb b le_rfl]
    norm_num
  have hre := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [← hre] at hnonpos
  have hlow : ∫ r in Set.Ioc r₁ r₂, w r * (2 * Real.pi * q r₂) ≤ 0 := by
    refine le_trans (setIntegral_mono_on
      ((hwc.mul continuous_const).integrableOn_Ioc) ?_ measurableSet_Ioc ?_) hnonpos
    · exact Complex.reCLM.integrable_comp hint
    · intro r hr
      have hr1 : 1 < r := hr₁.trans hr.1
      rw [Complex.re_ofReal_mul]
      refine mul_le_mul_of_nonpos_left ?_ ?_
      · refine (hbound L r hr1).trans ?_
        have := hqmono r hr1 hr.2
        have := Real.pi_pos
        gcongr
      · have hr0 : 0 < r := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg hanti.deriv_nonpos (by positivity)
  rw [integral_mul_const, hwint] at hlow
  have := Real.pi_pos
  nlinarith [mul_pos this (neg_pos.2 hqr₂)]

end

end DiscriminantsAndCapacity
