import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Group.Integral

/-!
# Differences of random points on a circle

The difference of two independent uniform points on an arc of the unit circle has a density in the
plane. Translation is continuous in `L¹`, so averages of bounded functions over such differences
hardly change under small shifts, uniformly in the function.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace BukhRate

/-- The uniform measure on the angles between zero and one. -/
def arc : Measure ℝ := volume.restrict (Set.Ioo 0 1)

instance : IsProbabilityMeasure arc := ⟨by simp [arc]⟩

/-- The point of the circle at an angle. -/
def ex (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

theorem continuous_ex : Continuous ex := by unfold ex; fun_prop

theorem norm_ex (t : ℝ) : ‖ex t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

/-- The preimage of a null set under a map with invertible derivatives is null. -/
theorem null_preimage {f : ℂ → ℂ} (hc : Continuous f) {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ x ∈ U, ∃ f' : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt f (f' : ℂ →L[ℝ] ℂ) x)
    {A : Set ℂ} (hA : volume A = 0) : volume (U ∩ f ⁻¹' A) = 0 := by
  let A' := toMeasurable volume A
  have hA' : volume A' = 0 := (measure_toMeasurable A).trans hA
  refine measure_mono_null (Set.inter_subset_inter_right U
    (Set.preimage_mono (subset_toMeasurable volume A))) ?_
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨f', hf'⟩ := hf x hx.1
  obtain ⟨V, hxV, hVo, hV⟩ := hf'.approximates_deriv_on_open_nhds
  have hinj : Set.InjOn f V := hV.injOn (by
    rcases f'.subsingleton_or_nnnorm_symm_pos with h | h
    · exact Or.inl h
    · exact Or.inr (NNReal.half_lt_self (inv_pos.mpr h).ne'))
  refine ⟨V ∩ (U ∩ f ⁻¹' A'), ?_, ?_⟩
  · exact inter_mem (mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hxV)) self_mem_nhdsWithin
  · have hms : MeasurableSet (V ∩ (U ∩ f ⁻¹' A')) :=
      hVo.measurableSet.inter (hU.measurableSet.inter
        (hc.measurable (measurableSet_toMeasurable _ _)))
    have h1 := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure ℂ) hms
      (f := f) (f' := fderiv ℝ f) (fun y hy => by
        obtain ⟨g, hg⟩ := hf y hy.2.1
        exact hg.hasFDerivAt.differentiableAt.hasFDerivAt.hasFDerivWithinAt)
      (hinj.mono Set.inter_subset_left)
    have h2 : volume (f '' (V ∩ (U ∩ f ⁻¹' A'))) = 0 :=
      measure_mono_null (by rintro _ ⟨y, hy, rfl⟩; exact hy.2.2) hA'
    have h5 : Measurable fun y => (fderiv ℝ f y).det :=
      ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ f)
    have h6 : Measurable fun y => ENNReal.ofReal |(fderiv ℝ f y).det| :=
      (continuous_abs.measurable.comp h5).ennreal_ofReal
    rw [h2, lintegral_eq_zero_iff h6, EventuallyEq, ae_restrict_iff' hms] at h1
    refine measure_mono_null (fun y hy => ?_) (ae_iff.mp h1)
    intro h3
    obtain ⟨g, hg⟩ := hf y hy.2.1
    have h4 := h3 hy
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, abs_nonpos_iff] at h4
    rw [hg.hasFDerivAt.fderiv] at h4
    exact (LinearEquiv.isUnit_det' g.toLinearEquiv).ne_zero h4

/-- The difference of two points of the circle, with the two angles as coordinates. -/
def chord (z : ℂ) : ℂ := ex z.re - ex z.im

theorem continuous_chord : Continuous chord :=
  (continuous_ex.comp Complex.continuous_re).sub (continuous_ex.comp Complex.continuous_im)

theorem chord_deriv (z : ℂ) : HasStrictFDerivAt chord
    ((ex z.re * Complex.I) • (Complex.ofRealCLM.comp Complex.reCLM) -
      (ex z.im * Complex.I) • (Complex.ofRealCLM.comp Complex.imCLM)) z := by
  have h1 (L : ℂ →L[ℝ] ℝ) : HasStrictFDerivAt (fun w : ℂ => ex (L w))
      ((ex (L z) * Complex.I) • (Complex.ofRealCLM.comp L)) z := by
    have h2 : HasStrictFDerivAt (fun w : ℂ => ((L w : ℝ) : ℂ) * Complex.I)
        (Complex.I • (Complex.ofRealCLM.comp L)) z :=
      (Complex.ofRealCLM.comp L).hasStrictFDerivAt.mul_const' Complex.I |>.congr_fderiv (by
        ext v
        simp)
    exact h2.cexp.congr_fderiv (by rw [smul_smul]; rfl)
  exact (h1 Complex.reCLM).sub (h1 Complex.imCLM)

/-- The angles used: two different angles between zero and one. -/
def square : Set ℂ := {z | z.re ∈ Set.Ioo 0 1 ∧ z.im ∈ Set.Ioo 0 1 ∧ z.re ≠ z.im}

theorem isOpen_square : IsOpen square :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter ((isOpen_Ioo.preimage Complex.continuous_im).inter
    (isOpen_ne_fun Complex.continuous_re Complex.continuous_im))

theorem sin_ne_zero {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hab : a ≠ b) : Real.sin (a - b) ≠ 0 := by
  have hpi := Real.two_le_pi
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨b0, b1⟩ := hb
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hab) with h | h
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith)).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi h (by linarith)).ne'

theorem chord_equiv (z : ℂ) (hz : z ∈ square) :
    ∃ f' : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt chord (f' : ℂ →L[ℝ] ℂ) z := by
  let L : ℂ →L[ℝ] ℂ := (ex z.re * Complex.I) • (Complex.ofRealCLM.comp Complex.reCLM) -
      (ex z.im * Complex.I) • (Complex.ofRealCLM.comp Complex.imCLM)
  have hinj : Function.Injective (L : ℂ →ₗ[ℝ] ℂ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : ex z.re * Complex.I * (v.re : ℂ) - ex z.im * Complex.I * (v.im : ℂ) = 0 := hv
    have h2 : ex (z.re - z.im) * (v.re : ℂ) = v.im := by
      have h3 : ex (z.re - z.im) * ex z.im = ex z.re := by
        rw [ex, ex, ex, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have h4 : ex z.im ≠ 0 := Complex.exp_ne_zero _
      apply mul_left_cancel₀ (mul_ne_zero h4 Complex.I_ne_zero)
      rw [← h3] at h1
      linear_combination h1
    have h5 := congrArg Complex.im h2
    rw [Complex.im_mul_ofReal, Complex.ofReal_im, ex, Complex.exp_ofReal_mul_I_im] at h5
    have h6 : v.re = 0 := (mul_eq_zero.mp h5).resolve_left (sin_ne_zero hz.1 hz.2.1 hz.2.2)
    rw [h6, Complex.ofReal_zero, mul_zero] at h2
    exact Complex.ext h6 (Complex.ofReal_injective h2.symm)
  refine ⟨(LinearEquiv.ofInjectiveEndo (L : ℂ →ₗ[ℝ] ℂ) hinj).toContinuousLinearEquiv, ?_⟩
  refine (chord_deriv z).congr_fderiv ?_
  ext v
  rfl

/-- The law of the difference of two independent points. -/
def chordLaw : Measure ℂ := (arc.prod arc).map fun p => ex p.1 - ex p.2

theorem measurable_chord : Measurable fun p : ℝ × ℝ => ex p.1 - ex p.2 :=
  ((continuous_ex.comp continuous_fst).sub (continuous_ex.comp continuous_snd)).measurable

instance : IsProbabilityMeasure chordLaw :=
  ⟨by rw [chordLaw, Measure.map_apply measurable_chord .univ, Set.preimage_univ, measure_univ]⟩

theorem chordLaw_ac : chordLaw ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [chordLaw, Measure.map_apply measurable_chord hA, arc, Measure.prod_restrict,
    Measure.restrict_apply (measurable_chord hA)]
  have hdiag : (volume.prod volume : Measure (ℝ × ℝ)) {p | p.1 = p.2} = 0 := by
    rw [Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)]
    refine .of_forall fun x => ?_
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    simp [this]
  have hmain : (volume.prod volume : Measure (ℝ × ℝ))
      (Complex.measurableEquivRealProd.symm ⁻¹' (square ∩ chord ⁻¹' A)) = 0 := by
    have h1 := (Complex.volume_preserving_equiv_real_prod.symm _).measure_preimage
      (isOpen_square.measurableSet.inter (continuous_chord.measurable hA)).nullMeasurableSet
    rw [null_preimage continuous_chord isOpen_square chord_equiv h0] at h1
    exact h1
  refine measure_mono_null (fun p hp => ?_) (measure_union_null hdiag hmain)
  by_cases h : p.1 = p.2
  · exact Or.inl h
  · exact Or.inr ⟨⟨hp.2.1, hp.2.2, h⟩, hp.1⟩

open DomAddAct in
/-- **Small shifts of random chords.** Averages of a function bounded by one over the differences
of two random points of the circle change little under a shift, uniformly in the function. -/
theorem exists_chord_modulus : ∃ Ψ : ℂ → ℝ, Continuous Ψ ∧ Ψ 0 = 0 ∧ (∀ δ, 0 ≤ Ψ δ) ∧
    (∃ C, ∀ δ, Ψ δ ≤ C) ∧
    ∀ Φ : ℂ → ℝ, Continuous Φ → (∀ y, |Φ y| ≤ 1) → ∀ δ,
      |∫ p, (Φ (ex p.1 - ex p.2 + δ) - Φ (ex p.1 - ex p.2)) ∂arc.prod arc| ≤ Ψ δ := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let h : ℂ → ℝ := fun y => (chordLaw.rnDeriv volume y).toReal
  have hi : Integrable h := 
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top chordLaw volume).ne
  let H : Lp ℝ 1 (volume : Measure ℂ) := hi.toL1 h
  have hH : H =ᵐ[volume] h := hi.coeFn_toL1
  let Ψ : ℂ → ℝ := fun δ => ‖(mk (-δ) +ᵥ H) - H‖
  refine ⟨Ψ, ?_, ?_, fun δ => norm_nonneg _, ⟨‖H‖ + ‖H‖, fun δ => ?_⟩, ?_⟩
  · exact (((continuous_mk.comp continuous_neg).vadd continuous_const).sub continuous_const).norm
  · simp [Ψ]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_vadd_Lp]
  · intro Φ hΦ hb δ
    have hint (g : ℂ → ℝ) (hg : Continuous g) : ∫ p, g (ex p.1 - ex p.2) ∂arc.prod arc =
        ∫ y, h y * g y := by
      have h1 := integral_rnDeriv_smul (f := g) chordLaw_ac
      rw [chordLaw, integral_map measurable_chord.aemeasurable hg.aestronglyMeasurable] at h1
      exact h1.symm
    have hbd (g : ℂ → ℝ) (hg : Continuous g) (hg1 : ∀ y, |g y| ≤ 1) :
        Integrable fun y => h y * g y :=
      hi.mul_bdd (c := 1) hg.aestronglyMeasurable (.of_forall fun y => hg1 y)
    have hsh : Continuous fun y => Φ (y + δ) := hΦ.comp (continuous_id.add continuous_const)
    have h2 := hint (fun y => Φ (y + δ) - Φ y) (hsh.sub hΦ)
    rw [h2]
    have h3 : ∫ y, h y * (Φ (y + δ) - Φ y) = ∫ y, (h (-δ + y) - h y) * Φ y := by
      have h4 : ∫ y, h y * Φ (y + δ) = ∫ y, h (-δ + y) * Φ y := by
        rw [← integral_add_left_eq_self (fun y => h y * Φ (y + δ)) (-δ)]
        simp
      have h5 : Integrable fun y => h (-δ + y) * Φ y :=
        (hi.comp_add_left (-δ)).mul_bdd (c := 1) hΦ.aestronglyMeasurable (.of_forall fun y => hb y)
      simp only [mul_sub, sub_mul]
      rw [integral_sub (hbd _ hsh fun y => hb _) (hbd _ hΦ hb), integral_sub h5 (hbd _ hΦ hb), h4]
    rw [h3]
    have h6 : (fun y => ‖((mk (-δ) +ᵥ H) - H : Lp ℝ 1 volume) y‖) =ᵐ[volume]
        fun y => |h (-δ + y) - h y| := by
      have h7 : (fun y => H (-δ + y)) =ᵐ[volume] fun y => h (-δ + y) :=
        (measurePreserving_add_left volume (-δ)).quasiMeasurePreserving.ae_eq_comp hH
      filter_upwards [Lp.coeFn_sub (mk (-δ) +ᵥ H) H, vadd_Lp_ae_eq (mk (-δ)) H, h7, hH]
        with y a1 a2 a3 a4
      rw [a1, Pi.sub_apply, a2, a4, Real.norm_eq_abs]
      simp only [Equiv.symm_apply_apply, vadd_eq_add]
      rw [a3]
    calc |∫ y, (h (-δ + y) - h y) * Φ y| ≤ ∫ y, |(h (-δ + y) - h y) * Φ y| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, |h (-δ + y) - h y| := by
          refine integral_mono_of_nonneg (.of_forall fun y => abs_nonneg _)
            ((hi.comp_add_left (-δ)).sub hi).abs (.of_forall fun y => ?_)
          simp only [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hb y)
      _ = Ψ δ := by
          rw [← integral_congr_ae h6]
          exact (L1.norm_eq_integral_norm _).symm

end BukhRate
