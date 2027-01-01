import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Plurisubharmonic functions

The definition on a finite-dimensional complex space, local integrability, and positivity of the
complex Hessian in the sense of distributions.
-/

open MeasureTheory Set Filter Metric Topology Real Function

namespace BerndtssonZeros

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A plurisubharmonic function on `Ω`, with values in `[-∞, ∞)`: it is upper semicontinuous, and on
every closed complex disc in `Ω` its value at the centre is at most its mean over the boundary
circle. (If the value at the centre is not `-∞`, this mean is that of an integrable function.) -/
structure PSH (u : E → EReal) (Ω : Set E) : Prop where
  usc : UpperSemicontinuousOn u Ω
  lt_top : ∀ z ∈ Ω, u z < ⊤
  submean : ∀ a w : E, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • w ∈ Ω) → u a = ⊥ ∨
    (∀ᵐ θ : ℝ, u (a + circleMap 0 1 θ • w) ≠ ⊥) ∧
    CircleIntegrable (fun ζ => (u (a + ζ • w)).toReal) 0 1 ∧
    (u a).toReal ≤ circleAverage (fun ζ => (u (a + ζ • w)).toReal) 0 1

/-- The complex Hessian (Levi form) in the direction `w`, that is, the Laplacian of
`ζ ↦ φ (z + ζ w)` at `0`. -/
noncomputable def levi [NormedSpace ℝ E] (φ : E → ℝ) (z w : E) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) z w w + fderiv ℝ (fderiv ℝ φ) z (Complex.I • w) (Complex.I • w)

section taylor

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A second order Taylor formula that is uniform in the base point. -/
lemma uniform_taylor {φ : F → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ a v : F, ‖v‖ ≤ δ →
      |φ (a + v) - φ a - fderiv ℝ φ a v - fderiv ℝ (fderiv ℝ φ) a v v / 2| ≤ ε * ‖v‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := h1.continuous_fderiv one_ne_zero
  have h3 : UniformContinuous (fderiv ℝ (fderiv ℝ φ)) :=
    h2.uniformContinuous_of_tendsto_cocompact
      (((hc.fderiv ℝ).fderiv ℝ).is_zero_at_infty)
  obtain ⟨δ, hδ, h⟩ := (Metric.uniformContinuous_iff (α := F)
    (β := F →L[ℝ] F →L[ℝ] ℝ) (f := fderiv ℝ (fderiv ℝ φ))).1 h3 ε hε
  refine ⟨δ / 2, by positivity, fun a v hv => ?_⟩
  have hd : ∀ x, HasFDerivAt φ (fderiv ℝ φ x) x := fun x =>
    (hφ.differentiable (by norm_num) x).hasFDerivAt
  have hdd : ∀ x, HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x := fun x =>
    (h1.differentiable one_ne_zero x).hasFDerivAt
  have hball : ∀ x ∈ closedBall a ‖v‖, dist x a < δ := fun x hx => by
    have := mem_closedBall.1 hx
    linarith
  have hav : a + v ∈ closedBall a ‖v‖ := by simp
  have haa : a ∈ closedBall a ‖v‖ := by simp
  have s1 : ∀ x ∈ closedBall a ‖v‖,
      ‖fderiv ℝ φ x - fderiv ℝ φ a - fderiv ℝ (fderiv ℝ φ) a (x - a)‖ ≤ ε * ‖v‖ := fun x hx => by
    refine ((convex_closedBall a ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun y _ => (hdd y).hasFDerivWithinAt) (C := ε) (fun y hy => ?_) haa hx).trans ?_
    · rw [← dist_eq_norm]; exact (h (hball y hy)).le
    · have := mem_closedBall.1 hx
      rw [dist_eq_norm] at this
      gcongr
  have hsymm : ∀ x y, fderiv ℝ (fderiv ℝ φ) a x y = fderiv ℝ (fderiv ℝ φ) a y x := fun x y =>
    (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq x y
  set B := fderiv ℝ (fderiv ℝ φ) a
  have hg : ∀ x, HasFDerivAt (fun x => φ x - fderiv ℝ φ a (x - a) - B (x - a) (x - a) / 2)
      (fderiv ℝ φ x - fderiv ℝ φ a - B (x - a)) x := fun x => by
    have e0 : HasFDerivAt (fun x : F => x - a) (ContinuousLinearMap.id ℝ F) x :=
      (hasFDerivAt_id x).sub_const a
    have e1 := (fderiv ℝ φ a).hasFDerivAt.comp x e0
    have e2 := ((B.hasFDerivAt.comp x e0).clm_apply e0).mul_const (1/2 : ℝ)
    convert! ((hd x).sub e1).sub e2 using 1
    · ext y; simp; ring
    · ext y
      simp
      linarith [hsymm y x, hsymm y a]
  have := (convex_closedBall a ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => (hg y).hasFDerivWithinAt) (C := ε * ‖v‖) s1 haa hav
  simp only [add_sub_cancel_left, sub_self, map_zero,
    zero_div, sub_zero, Real.norm_eq_abs] at this
  calc _ = |φ (a + v) - fderiv ℝ φ a v - B v v / 2 - φ a| := by congr 1; ring
    _ ≤ _ := this
    _ = _ := by ring

end taylor

section circle

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

lemma circle_smul (θ : ℝ) (w : E) :
    circleMap 0 1 θ • w = Real.cos θ • w + Real.sin θ • (Complex.I • w) := by
  rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_mul_I, add_smul,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_smul, ← Complex.coe_algebraMap,
    IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]

/-- The mean of a quadratic function over a circle. -/
lemma circle_quadratic (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (w : E) :
    ∫ θ in (0 : ℝ)..2 * π, (L (circleMap 0 1 θ • w) +
      B (circleMap 0 1 θ • w) (circleMap 0 1 θ • w) / 2) =
      (π / 2) * (B w w + B (Complex.I • w) (Complex.I • w)) := by
  have e : ∀ θ : ℝ, L (circleMap 0 1 θ • w) +
      B (circleMap 0 1 θ • w) (circleMap 0 1 θ • w) / 2 =
      Real.cos θ * L w + Real.sin θ * L (Complex.I • w) + (Real.cos θ ^ 2 * (B w w / 2) +
      Real.sin θ * Real.cos θ * ((B w (Complex.I • w) + B (Complex.I • w) w) / 2) +
      Real.sin θ ^ 2 * (B (Complex.I • w) (Complex.I • w) / 2)) := fun θ => by
    rw [circle_smul]
    simp only [map_add, map_smul, _root_.add_apply, smul_eq_mul,
      _root_.smul_apply]
    ring
  simp_rw [e]
  have i : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 (2 * π) :=
    fun h => h.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop)),
    intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop)),
    intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop)),
    intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop))]
  simp only [intervalIntegral.integral_mul_const, integral_cos, integral_sin, integral_cos_sq,
    integral_sin_sq, integral_sin_mul_cos₁]
  simp
  ring

end circle

section positivity

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

lemma levi_smul (φ : E → ℝ) (z w : E) (r : ℝ) : levi φ z (r • w) = r ^ 2 * levi φ z w := by
  have : Complex.I • (r • w) = r • (Complex.I • w) := smul_comm _ _ _
  rw [levi, levi, this]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

omit [IsScalarTower ℝ ℂ E] in
lemma continuous_levi {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (w : E) :
    Continuous fun z => levi φ z w := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := h1.continuous_fderiv one_ne_zero
  exact ((h2.clm_apply continuous_const).clm_apply continuous_const).add
    ((h2.clm_apply continuous_const).clm_apply continuous_const)

omit [IsScalarTower ℝ ℂ E] in
lemma levi_eq_zero {φ : E → ℝ} {z : E} (h : z ∉ tsupport φ) (w : E) : levi φ z w = 0 := by
  have h1 : φ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h
  have h2 : fderiv ℝ (fderiv ℝ φ) z = 0 := by
    have h3 : fderiv ℝ φ =ᶠ[𝓝 z] fun _ => 0 := h1.fderiv.trans (by simp; rfl)
    rw [h3.fderiv_eq]; simp
  simp [levi, h2]

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
lemma circle_levi {φ : E → ℝ} {ε : ℝ} {a w : E} (hφ : ContDiff ℝ 2 φ)
    (hT : ∀ v : E, ‖v‖ ≤ ‖w‖ →
      |φ (a + v) - φ a - fderiv ℝ φ a v - fderiv ℝ (fderiv ℝ φ) a v v / 2| ≤ ε * ‖v‖ ^ 2) :
    |(∫ θ in (0 : ℝ)..2 * π, φ (a + circleMap 0 1 θ • w)) - 2 * π * φ a - π / 2 * levi φ a w| ≤
      2 * π * (ε * ‖w‖ ^ 2) := by
  have hcm : Continuous fun θ : ℝ => circleMap 0 1 θ • w :=
    (continuous_circleMap 0 1).smul continuous_const
  have hcφ := hφ.continuous
  rw [levi, ← circle_quadratic (fderiv ℝ φ a)]
  have e : 2 * π * φ a = ∫ _ in (0 : ℝ)..2 * π, φ a := by simp
  have i1 : IntervalIntegrable (fun θ : ℝ => φ (a + circleMap 0 1 θ • w)) volume 0 (2 * π) :=
    (hcφ.comp (continuous_const.add hcm)).intervalIntegrable _ _
  rw [e, ← intervalIntegral.integral_sub i1 (by simp), ← intervalIntegral.integral_sub
    (i1.sub (by simp)) (by apply Continuous.intervalIntegrable; fun_prop)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 2 * π)
    (f := fun θ : ℝ => φ (a + circleMap 0 1 θ • w) - φ a - (fderiv ℝ φ a (circleMap 0 1 θ • w) +
      fderiv ℝ (fderiv ℝ φ) a (circleMap 0 1 θ • w) (circleMap 0 1 θ • w) / 2))
    (C := ε * ‖w‖ ^ 2) (fun θ _ => by
      have hn : ‖circleMap 0 1 θ • w‖ = ‖w‖ := by rw [norm_smul]; simp
      have := hT (circleMap 0 1 θ • w) hn.le
      rw [hn] at this
      rwa [Real.norm_eq_abs, ← sub_sub])
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos two_pi_pos] at this
  linarith

/-- The complex Hessian of a function with the sub-mean value property is a positive
distribution. -/
theorem levi_integral_nonneg {v : E → ℝ} (hvm : Measurable v) {Ω : Set E} (hΩ : IsOpen Ω)
    (hv : LocallyIntegrableOn v Ω μ)
    (hsub : ∀ᵐ a ∂μ, a ∈ Ω → ∀ w : E, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • w ∈ Ω) →
      CircleIntegrable (fun ζ => v (a + ζ • w)) 0 1 ∧
        v a ≤ circleAverage (fun ζ => v (a + ζ • w)) 0 1)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (h0 : ∀ z, 0 ≤ φ z) (w : E) : 0 ≤ ∫ z, v z * levi φ z w ∂μ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨ρ, hρ, hρΩ⟩ := IsCompact.exists_cthickening_subset_open hc hΩ hs
  set K := cthickening ρ (tsupport φ)
  have hK : IsCompact K := hc.cthickening
  have hKs : tsupport φ ⊆ K := self_subset_cthickening _
  set V := K.indicator v
  have hVm : Measurable V := hvm.indicator hK.measurableSet
  have hVi : Integrable V μ :=
    (hv.integrableOn_compact_subset hρΩ hK).integrable_indicator hK.measurableSet
  have hcφ := hφ.continuous
  obtain ⟨Cφ, hCφ⟩ := hcφ.bounded_above_of_compact_support hc
  have hVv : ∫ z, v z * levi φ z w ∂μ = ∫ z, V z * levi φ z w ∂μ := by
    congr 1; ext z
    by_cases hz : z ∈ K
    · simp [V, hz]
    · rw [levi_eq_zero (fun h => hz (hKs h)), mul_zero, mul_zero]
  rw [hVv]
  have hcl := continuous_levi hφ w
  have hlb : ∃ C, ∀ z, ‖levi φ z w‖ ≤ C :=
    hcl.bounded_above_of_compact_support (HasCompactSupport.intro hc fun z hz => levi_eq_zero hz w)
  have hVl : Integrable (fun z => V z * levi φ z w) μ :=
    hVi.mul_bdd (c := hlb.choose) hcl.aestronglyMeasurable (Eventually.of_forall hlb.choose_spec)
  -- main estimate
  suffices H : ∀ ε > 0, 0 ≤ (∫ z, V z * levi φ z w ∂μ) + 4 * ε * ‖w‖ ^ 2 * ∫ z, |V z| ∂μ by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hA : 0 ≤ ‖w‖ ^ 2 * ∫ z, |V z| ∂μ :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
    refine (H (ε / (4 * (‖w‖ ^ 2 * (∫ z, |V z| ∂μ) + 1))) (by positivity)).trans ?_
    gcongr
    have : 4 * (ε / (4 * (‖w‖ ^ 2 * (∫ z, |V z| ∂μ) + 1))) * ‖w‖ ^ 2 * ∫ z, |V z| ∂μ =
      ε * ((‖w‖ ^ 2 * ∫ z, |V z| ∂μ) / (‖w‖ ^ 2 * (∫ z, |V z| ∂μ) + 1)) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right hε.le (div_le_one_of_le₀ (by linarith) (by positivity))
  intro ε hε
  obtain ⟨δ, hδ, hT⟩ := uniform_taylor hφ hc hε
  obtain ⟨r, hr, hrw⟩ : ∃ r : ℝ, 0 < r ∧ r * ‖w‖ ≤ min δ ρ := by
    have hm : 0 < min δ ρ := lt_min hδ hρ
    refine ⟨min δ ρ / (‖w‖ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  set c : ℝ → E := fun θ => circleMap 0 1 θ • (r • w) with hcdef
  have hcn : ∀ θ, ‖c θ‖ = r * ‖w‖ := fun θ => by
    simp only [hcdef]
    rw [norm_smul, ← IsScalarTower.algebraMap_smul ℂ r w, norm_smul]
    simp [abs_of_pos hr]
  have hccont : Continuous c := (continuous_circleMap 0 1).smul continuous_const
  have hnrw : ‖r • w‖ = r * ‖w‖ := by
    rw [← IsScalarTower.algebraMap_smul ℂ r w, norm_smul]; simp [abs_of_pos hr]
  have hint : Integrable (uncurry fun (a : E) (θ : ℝ) => φ a * V (a + c θ))
      (μ.prod (volume.restrict (Ioc 0 (2 * π)))) := by
    have hm : Measurable (uncurry fun (a : E) (θ : ℝ) => φ a * V (a + c θ)) := by
      refine (hcφ.measurable.comp measurable_fst).mul (hVm.comp ?_)
      exact measurable_fst.add (hccont.measurable.comp measurable_snd)
    have i1 : ∀ θ, Integrable (fun a => φ a * V (a + c θ)) μ := fun θ =>
      (hVi.comp_add_right (c θ)).bdd_mul hcφ.aestronglyMeasurable (Eventually.of_forall hCφ)
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall i1, ?_⟩
    refine Integrable.mono' (g := fun _ => Cφ * ∫ a, ‖V a‖ ∂μ) (integrable_const _)
      (hm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
      (Eventually.of_forall fun θ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      ← integral_add_right_eq_self (fun a => ‖V a‖) (c θ), ← integral_const_mul]
    refine integral_mono (i1 θ).norm ((hVi.comp_add_right (c θ)).norm.const_mul _) fun a => ?_
    simp only [uncurry, norm_mul]
    exact mul_le_mul_of_nonneg_right (hCφ a) (norm_nonneg _)
  have h2π : (0:ℝ) ≤ 2 * π := two_pi_pos.le
  have J1 : 2 * π * ∫ a, φ a * V a ∂μ ≤ ∫ a, (∫ θ in (0:ℝ)..2 * π, φ a * V (a + c θ)) ∂μ := by
    rw [← integral_const_mul]
    simp_rw [intervalIntegral.integral_of_le h2π]
    refine integral_mono_ae ?_ hint.integral_prod_left ?_
    · exact (hVi.bdd_mul hcφ.aestronglyMeasurable (Eventually.of_forall hCφ)).const_mul _
    filter_upwards [hsub] with a ha
    rw [← intervalIntegral.integral_of_le h2π]
    by_cases hz : a ∈ tsupport φ
    · have hd : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • (r • w) ∈ K := fun ζ hζ => by
        refine mem_cthickening_of_dist_le _ a _ _ hz ?_
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hnrw]
        calc _ ≤ 1 * (r * ‖w‖) := by gcongr
          _ ≤ ρ := by rw [one_mul]; exact hrw.trans (min_le_right _ _)
      have hVe : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → V (a + ζ • (r • w)) = v (a + ζ • (r • w)) := fun ζ hζ => by
        simp [V, hd ζ hζ]
      obtain ⟨-, h2⟩ := ha (hs hz) (r • w) fun ζ hζ => hρΩ (hd ζ hζ)
      rw [circleAverage, smul_eq_mul] at h2
      have h3 : ∀ θ, φ a * V (a + c θ) = φ a * v (a + circleMap 0 1 θ • (r • w)) := fun θ => by
        rw [hcdef]; dsimp only; rw [hVe _ (by simp)]
      simp_rw [h3, intervalIntegral.integral_const_mul]
      have h4 : V a = v a := by simp [V, hKs hz]
      rw [h4]
      calc 2 * π * (φ a * v a) ≤ 2 * π * (φ a * ((2 * π)⁻¹ *
            ∫ θ in (0:ℝ)..2 * π, v (a + circleMap 0 1 θ • (r • w)))) := by
            have := h0 a
            gcongr
        _ = _ := by field_simp
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have J2 : ∫ a, (∫ θ in (0:ℝ)..2 * π, φ a * V (a + c θ)) ∂μ =
      ∫ a, (V a * ∫ θ in (0:ℝ)..2 * π, φ (a - c θ)) ∂μ := by
    simp_rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h2π]
    rw [integral_integral_swap hint]
    have e1 : ∀ θ, ∫ a, φ a * V (a + c θ) ∂μ = ∫ a, V a * φ (a - c θ) ∂μ := fun θ => by
      rw [← integral_add_right_eq_self (fun a => V a * φ (a - c θ)) (c θ)]
      simp [mul_comm]
    simp_rw [e1]
    rw [integral_integral_swap]
    have hm3 : Integrable (fun p : E × ℝ => V p.1 * φ (p.1 - c p.2))
        (μ.prod (volume.restrict (Ioc 0 (2 * π)))) :=
      (hVi.comp_fst _).mul_bdd (c := Cφ) ((hcφ.comp (continuous_fst.sub
        (hccont.comp continuous_snd))).aestronglyMeasurable) (Eventually.of_forall fun p => hCφ _)
    exact hm3.swap
  set R : E → ℝ := fun a => (∫ θ in (0:ℝ)..2 * π, φ (a - c θ)) - 2 * π * φ a -
    π / 2 * (r ^ 2 * levi φ a w)
  have hR : ∀ a, |R a| ≤ 2 * π * (ε * (r * ‖w‖) ^ 2) := fun a => by
    have := circle_levi (a := a) (w := (-r) • w) (ε := ε) hφ fun v hv => hT a v (by
      refine hv.trans ?_
      rw [neg_smul, norm_neg, hnrw]
      exact hrw.trans (min_le_left _ _))
    rw [levi_smul, neg_sq, neg_smul, norm_neg, hnrw] at this
    simpa only [smul_neg, ← sub_eq_add_neg] using! this
  have hRm : Continuous R := by
    have : Continuous fun a => ∫ θ in (0:ℝ)..2 * π, φ (a - c θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun a θ => φ (a - c θ)) (by
        exact hcφ.comp (continuous_fst.sub (hccont.comp continuous_snd))) _ _
    exact (this.sub (continuous_const.mul hcφ)).sub (continuous_const.mul (continuous_const.mul hcl))
  have iR : Integrable (fun a => V a * R a) μ :=
    hVi.mul_bdd hRm.aestronglyMeasurable (Eventually.of_forall hR)
  have iφ : Integrable (fun a => φ a * V a) μ :=
    hVi.bdd_mul hcφ.aestronglyMeasurable (Eventually.of_forall hCφ)
  have J3 : ∫ a, (V a * ∫ θ in (0:ℝ)..2 * π, φ (a - c θ)) ∂μ = (∫ a, V a * R a ∂μ) +
      2 * π * (∫ a, φ a * V a ∂μ) + π / 2 * r ^ 2 * ∫ a, V a * levi φ a w ∂μ := by
    have e : ∀ a, (V a * ∫ θ in (0:ℝ)..2 * π, φ (a - c θ)) =
        V a * R a + 2 * π * (φ a * V a) + π / 2 * r ^ 2 * (V a * levi φ a w) := fun a => by
      simp only [R]; ring
    simp_rw [e]
    rw [integral_add (show Integrable (fun a => V a * R a + 2 * π * (φ a * V a)) μ from
        iR.add (iφ.const_mul _)) (hVl.const_mul _),
      integral_add iR (iφ.const_mul _), integral_const_mul, integral_const_mul]
  have J4 : ∫ a, V a * R a ∂μ ≤ 2 * π * (ε * (r * ‖w‖) ^ 2) * ∫ a, |V a| ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono iR (hVi.abs.const_mul _) fun a => ?_
    calc V a * R a ≤ |V a| * |R a| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |V a| * (2 * π * (ε * (r * ‖w‖) ^ 2)) := by gcongr; exact hR a
      _ = _ := by ring
  have J5 : 0 ≤ π / 2 * r ^ 2 *
      ((∫ z, V z * levi φ z w ∂μ) + 4 * ε * ‖w‖ ^ 2 * ∫ z, |V z| ∂μ) := by
    nlinarith
  exact nonneg_of_mul_nonneg_right J5 (by positivity)

end positivity

section integrable

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

lemma rotation_measurePreserving {c : ℂ} (hc : ‖c‖ = 1) :
    MeasurePreserving (fun z : E => c • z) μ μ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  let L : E →ₗ[ℝ] E := (c • LinearMap.id : E →ₗ[ℂ] E).restrictScalars ℝ
  have hL : (L : E → E) = fun z => c • z := by ext z; simp [L]
  have hball : L '' ball 0 1 = ball 0 1 := by
    rw [hL]
    ext z
    simp only [mem_image, mem_ball_zero_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [norm_smul, hc, one_mul]
    · intro hz
      exact ⟨c⁻¹ • z, by rwa [norm_smul, norm_inv, hc, inv_one, one_mul], by simp [smul_smul, hc0]⟩
  have hdet : ENNReal.ofReal |LinearMap.det L| = 1 := by
    have := Measure.addHaar_image_linearMap μ L (ball 0 1)
    rw [hball] at this
    have h1 : μ (ball (0:E) 1) ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
    have h2 : μ (ball (0:E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    nth_rw 1 [← one_mul (μ (ball (0:E) 1))] at this
    exact ((ENNReal.mul_left_inj h1 h2).1 this).symm
  have hd : LinearMap.det L ≠ 0 := fun h => by simp [h] at hdet
  refine ⟨(continuous_const_smul c).measurable, ?_⟩
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hd
  rw [hL] at this
  have h3 : |LinearMap.det L| = 1 := by simpa using hdet
  rw [this, abs_inv, h3]; simp

omit [FiniteDimensional ℂ E] in
/-- The measurable extension of a function by `-∞` outside `Ω`. -/
lemma PSH.measurable_ext {u : E → EReal} {Ω : Set E} (hu : PSH u Ω) (hΩ : IsOpen Ω) :
    Measurable (open Classical in fun z => if z ∈ Ω then u z else ⊥) := by
  classical
  refine measurable_of_Iio fun c => ?_
  by_cases hc : c = ⊥
  · simp [hc, preimage]
  have e : (fun z => if z ∈ Ω then u z else ⊥) ⁻¹' Iio c = (Ω ∩ u ⁻¹' Iio c) ∪ Ωᶜ := by
    ext z
    by_cases hz : z ∈ Ω <;> simp [hz, bot_lt_iff_ne_bot, hc]
  rw [e]
  refine MeasurableSet.union (IsOpen.measurableSet ?_) hΩ.measurableSet.compl
  obtain ⟨O, hO, h⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 hu.usc c
  rw [h]; exact hΩ.inter hO

lemma PSH.good_ball {u : E → EReal} {Ω : Set E} (hu : PSH u Ω) (hΩ : IsOpen Ω) {a : E} {r C : ℝ}
    (hr : closedBall a r ⊆ Ω) (ha : u a ≠ ⊥) (hr0 : 0 < r) (hC : ∀ z ∈ closedBall a r, u z ≤ C) :
    (∀ᵐ z ∂μ, z ∈ closedBall a r → u z ≠ ⊥) ∧
      IntegrableOn (fun z => (u z).toReal) (closedBall a r) μ := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  set u0 : E → EReal := fun z => if z ∈ Ω then u z else ⊥ with hu0
  have hm0 : Measurable u0 := hu.measurable_ext hΩ
  have hu0e : ∀ z ∈ closedBall a r, u0 z = u z := fun z hz => by simp [hu0, hr hz]
  set g : E → ENNReal := fun z => if u0 z = ⊥ then ⊤ else ENNReal.ofReal (C - (u0 z).toReal)
  have hgm : Measurable g := Measurable.ite (hm0 (measurableSet_singleton _)) measurable_const
    (measurable_const.sub hm0.ereal_toReal).ennreal_ofReal
  set B := closedBall (0:E) r
  have hB : ∀ w ∈ B, a + w ∈ closedBall a r := fun w hw => by simpa [B] using hw
  set G : E → ENNReal := B.indicator fun w => g (a + w)
  have hGm : Measurable G := (hgm.comp (measurable_const_add a)).indicator
    isClosed_closedBall.measurableSet
  have haB : a ∈ closedBall a r := by simp [hr0.le]
  have hga : g a ≠ ⊤ := by simp [g, hu0e a haB, ha]
  have key : ∀ w, ∫⁻ θ in Ioc 0 (2 * π), G (circleMap 0 1 θ • w) ≤
      B.indicator (fun _ => ENNReal.ofReal (2 * π) * g a) w := fun w => by
    have hnorm : ∀ θ : ℝ, circleMap 0 1 θ • w ∈ B ↔ w ∈ B := fun θ => by
      simp [B, norm_smul]
    by_cases hw : w ∈ B
    · have hd : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • w ∈ closedBall a r := fun ζ hζ => hB _ (by
        have := mem_closedBall_zero_iff.1 hw
        rw [mem_closedBall_zero_iff, norm_smul]
        nlinarith [norm_nonneg w, norm_nonneg ζ])
      obtain h | ⟨h1, h2, h3⟩ := hu.submean a w fun ζ hζ => hr (hd ζ hζ)
      · exact absurd h ha
      have hd' : ∀ θ : ℝ, a + circleMap 0 1 θ • w ∈ closedBall a r := fun θ => hd _ (by simp)
      rw [circleAverage, smul_eq_mul] at h3
      simp only [CircleIntegrable] at h2
      have h2' : IntegrableOn (fun θ : ℝ => C - (u (a + circleMap 0 1 θ • w)).toReal)
          (Ioc 0 (2 * π)) := by
        have := (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1 h2
        exact (integrableOn_const measure_Ioc_lt_top.ne).sub this
      have e1 : ∫⁻ θ in Ioc 0 (2 * π), G (circleMap 0 1 θ • w) =
          ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (C - (u (a + circleMap 0 1 θ • w)).toReal) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae h1] with θ hθ
        simp [G, (hnorm θ).2 hw, g, hu0e _ (hd' θ), hθ]
      rw [e1, ← ofReal_integral_eq_lintegral_ofReal h2']
      · rw [indicator_of_mem hw]
        have : g a = ENNReal.ofReal (C - (u a).toReal) := by simp [g, hu0e a haB, ha]
        rw [this, ← ENNReal.ofReal_mul two_pi_pos.le]
        apply ENNReal.ofReal_le_ofReal
        rw [← intervalIntegral.integral_of_le two_pi_pos.le,
          intervalIntegral.integral_sub (by simp) h2, intervalIntegral.integral_const, sub_zero,
          smul_eq_mul, mul_sub]
        have := mul_le_mul_of_nonneg_left h3 two_pi_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ two_pi_pos.ne', one_mul] at this
        linarith
      · filter_upwards [ae_restrict_of_ae h1] with θ hθ
        have := hC _ (hd' θ)
        rw [← EReal.coe_toReal (hu.lt_top _ (hr (hd' θ))).ne hθ] at this
        simpa using EReal.coe_le_coe_iff.1 this
    · simp [G, hnorm, hw]
  have hfin : ∫⁻ z in closedBall a r, g z ∂μ ≠ ⊤ := by
    have e1 : ∫⁻ z in closedBall a r, g z ∂μ = ∫⁻ w, G w ∂μ := by
      rw [← lintegral_indicator isClosed_closedBall.measurableSet,
        ← lintegral_add_left_eq_self _ a]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ B
      · simp [G, hw, hB w hw]
      · have : a + w ∉ closedBall a r := by simpa [B] using hw
        simp only [G, indicator_of_notMem hw, indicator_of_notMem this]
    have e2 : ENNReal.ofReal (2 * π) * ∫⁻ w, G w ∂μ =
        ∫⁻ w, ∫⁻ θ in Ioc 0 (2 * π), G (circleMap 0 1 θ • w) ∂volume ∂μ := by
      rw [lintegral_lintegral_swap]
      · have : ∀ θ : ℝ, ∫⁻ w, G (circleMap 0 1 θ • w) ∂μ = ∫⁻ w, G w ∂μ := fun θ =>
          (rotation_measurePreserving (by simp)).lintegral_comp hGm
        simp_rw [this]
        simp [mul_comm]
      · refine (hGm.comp ?_).aemeasurable
        exact ((continuous_circleMap 0 1).comp continuous_snd).smul continuous_fst |>.measurable
    have e3 : ENNReal.ofReal (2 * π) * ∫⁻ w, G w ∂μ < ⊤ := by
      rw [e2]
      refine (lintegral_mono key).trans_lt ?_
      rw [lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hga.lt_top)
        measure_closedBall_lt_top
    rw [e1]
    exact fun h => by
      rw [h, ENNReal.mul_top (by simp [pi_pos])] at e3; exact lt_irrefl _ e3
  have hae := ae_lt_top hgm hfin
  have hbot : ∀ᵐ z ∂μ.restrict (closedBall a r), u z ≠ ⊥ := by
    filter_upwards [hae, ae_restrict_mem isClosed_closedBall.measurableSet] with z hz hzb h
    simp [g, hu0e z hzb, h] at hz
  refine ⟨(ae_restrict_iff' isClosed_closedBall.measurableSet).1 hbot, ?_⟩
  have hi : IntegrableOn (fun z => (g z).toReal) (closedBall a r) μ :=
    integrable_toReal_of_lintegral_ne_top hgm.aemeasurable hfin
  have hi2 : IntegrableOn (fun z => C - (g z).toReal) (closedBall a r) μ :=
    (integrableOn_const measure_closedBall_lt_top.ne).sub hi
  refine hi2.congr ?_
  filter_upwards [hbot, ae_restrict_mem isClosed_closedBall.measurableSet] with z hz hzb
  have h5 := hC z hzb
  rw [← EReal.coe_toReal (hu.lt_top _ (hr hzb)).ne hz] at h5
  have h6 : 0 ≤ C - (u z).toReal := by simpa using EReal.coe_le_coe_iff.1 h5
  simp [g, hu0e z hzb, hz, ENNReal.toReal_ofReal h6]

/-- A plurisubharmonic function `≢ -∞` on a connected open set is finite almost everywhere and
locally integrable. -/
theorem PSH.locallyIntegrable {u : E → EReal} {Ω : Set E} (hu : PSH u Ω) (hΩ : IsOpen Ω)
    (hpre : IsPreconnected Ω) (hne : ∃ z ∈ Ω, u z ≠ ⊥) :
    (∀ᵐ z ∂μ, z ∈ Ω → u z ≠ ⊥) ∧ LocallyIntegrableOn (fun z => (u z).toReal) Ω μ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hbd : ∀ (a : E) (r : ℝ), closedBall a r ⊆ Ω → ∃ C : ℝ, ∀ z ∈ closedBall a r, u z ≤ C := by
    intro a r h
    obtain hemp | hne := (closedBall a r).eq_empty_or_nonempty
    · exact ⟨0, by simp [hemp]⟩
    obtain ⟨z, hz, hm⟩ := (hu.usc.mono h).exists_isMaxOn hne (isCompact_closedBall a r)
    obtain ⟨C, hC, -⟩ := EReal.lt_iff_exists_real_btwn.1 (hu.lt_top z (h hz))
    exact ⟨C, fun y hy => (hm hy).trans hC.le⟩
  set S : Set E := {a | ∃ r > 0, closedBall a r ⊆ Ω ∧ (∀ᵐ z ∂μ, z ∈ closedBall a r → u z ≠ ⊥) ∧
      IntegrableOn (fun z => (u z).toReal) (closedBall a r) μ}
  have hgood : ∀ a r, 0 < r → closedBall a r ⊆ Ω → u a ≠ ⊥ → (∀ᵐ z ∂μ, z ∈ closedBall a r →
      u z ≠ ⊥) ∧ IntegrableOn (fun z => (u z).toReal) (closedBall a r) μ := fun a r h0 h ha => by
    obtain ⟨C, hC⟩ := hbd a r h
    exact hu.good_ball hΩ h ha h0 hC
  have hsub : ∀ {a b : E} {r s : ℝ}, dist a b + s ≤ r → closedBall a s ⊆ closedBall b r :=
    fun h => closedBall_subset_closedBall' (by linarith)
  have hS : Ω ⊆ S := by
    refine hpre.subset_of_closure_inter_subset ?_ ?_ ?_
    · refine Metric.isOpen_iff.2 fun a ⟨r, hr, h1, h2, h3⟩ => ⟨r / 2, by positivity, fun b hb => ?_⟩
      have h4 : closedBall b (r / 2) ⊆ closedBall a r := hsub (by linarith [mem_ball.1 hb])
      exact ⟨r / 2, by positivity, h4.trans h1, h2.mono fun z hz h => hz (h4 h), h3.mono_set h4⟩
    · obtain ⟨z, hz, h⟩ := hne
      obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hz)
      exact ⟨z, hz, r, hr, hrΩ, hgood z r hr hrΩ h⟩
    · rintro a ⟨hac, ha⟩
      obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds ha)
      obtain ⟨z, ⟨s, hs, -, h2, -⟩, hz⟩ := Metric.mem_closure_iff.1 hac (r / 8) (by positivity)
      obtain ⟨b, hb, hb'⟩ : ∃ b ∈ closedBall z (min s (r / 8)), u b ≠ ⊥ := by
        by_contra! hcon
        have h0 : μ (closedBall z (min s (r / 8))) = 0 := by
          refine measure_eq_zero_iff_ae_notMem.2 (h2.mono fun y hy hyb => ?_)
          exact hy (closedBall_subset_closedBall (min_le_left _ _) hyb) (hcon y hyb)
        exact (measure_closedBall_pos μ z (by positivity)).ne' h0
      have hab : dist b a ≤ r / 4 := by
        have h3 := (mem_closedBall.1 hb).trans (min_le_right _ _)
        have := dist_triangle b z a
        rw [dist_comm] at hz
        linarith
      obtain ⟨h4, h5⟩ := hgood b (r / 2) (by positivity) ((hsub (by linarith)).trans hrΩ) hb'
      have h6 : closedBall a (r / 4) ⊆ closedBall b (r / 2) :=
        hsub (by rw [dist_comm]; linarith)
      exact ⟨r / 4, by positivity, (closedBall_subset_closedBall (by linarith)).trans hrΩ,
        h4.mono fun z hz h => hz (h6 h), h5.mono_set h6⟩
  constructor
  · have : μ {z | z ∈ Ω ∧ u z = ⊥} = 0 := by
      refine measure_null_of_locally_null _ fun z hz => ?_
      obtain ⟨r, hr, -, h2, -⟩ := hS hz.1
      refine ⟨closedBall z r ∩ {z | z ∈ Ω ∧ u z = ⊥},
        inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr)) self_mem_nhdsWithin, ?_⟩
      exact measure_eq_zero_iff_ae_notMem.2 (h2.mono fun y hy hyb => hy hyb.1 hyb.2.2)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with z hz h1 h2
    exact hz ⟨h1, h2⟩
  · intro z hz
    obtain ⟨r, hr, -, -, h3⟩ := hS hz
    exact ⟨closedBall z r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr), h3⟩

/-- Positivity of the complex Hessian of a plurisubharmonic function. -/
theorem PSH.levi_integral_nonneg [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {u : E → EReal}
    {Ω : Set E} (hu : PSH u Ω) (hΩ : IsOpen Ω) (hpre : IsPreconnected Ω) (hne : ∃ z ∈ Ω, u z ≠ ⊥)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (h0 : ∀ z, 0 ≤ φ z) (w : E) : 0 ≤ ∫ z, (u z).toReal * levi φ z w ∂μ := by
  classical
  obtain ⟨h1, h2⟩ := hu.locallyIntegrable (μ := μ) hΩ hpre hne
  set v : E → ℝ := fun z => (if z ∈ Ω then u z else ⊥ : EReal).toReal with hv
  have hve : ∀ z ∈ Ω, v z = (u z).toReal := fun z hz => by simp [hv, hz]
  have hm : Measurable v := (hu.measurable_ext hΩ).ereal_toReal
  have h3 : LocallyIntegrableOn v Ω μ := fun z hz => by
    obtain ⟨s, hs, hi⟩ := h2 z hz
    refine ⟨s ∩ Ω, inter_mem hs self_mem_nhdsWithin, ?_⟩
    refine (hi.mono_set inter_subset_left).congr ?_
    have : ∀ᵐ x ∂μ.restrict (s ∩ Ω), x ∈ Ω :=
      (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)) (ae_restrict_mem hΩ.measurableSet)
    filter_upwards [this] with x hx
    rw [hve x hx]
  have := BerndtssonZeros.levi_integral_nonneg hm hΩ h3 (by
    filter_upwards [h1] with a ha haΩ w hw
    obtain h | ⟨-, h4, h5⟩ := hu.submean a w hw
    · exact absurd h (ha haΩ)
    have e : ∀ ζ : ℂ, ζ ∈ sphere (0:ℂ) |1| → v (a + ζ • w) = (u (a + ζ • w)).toReal :=
      fun ζ hζ => hve _ (hw ζ (by simpa using (mem_sphere_zero_iff_norm.1 hζ).le))
    rw [hve a haΩ, circleAverage_congr_sphere (f₂ := fun ζ => (u (a + ζ • w)).toReal) e]
    refine ⟨h4.congr fun θ _ => ?_, h5⟩
    exact (e _ (by simp)).symm) hφ hc hs h0 w
  refine this.trans_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
  by_cases hz : z ∈ tsupport φ
  · simp only [hve z (hs hz)]
  · simp [levi_eq_zero hz]

end integrable

end BerndtssonZeros
