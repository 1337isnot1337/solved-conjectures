import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Null sets pull back under maps with injective derivative
-/

open MeasureTheory Set Topology Module

namespace SphereFive

/-- If the derivative is injective on an open set of full measure, the preimage of a
null set is null. -/
theorem null_preimage_endo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → E} {f' : E → E →L[ℝ] E} {U : Set E} (hU : IsOpen U)
    (hU0 : μ Uᶜ = 0) (hm : Measurable f) (hf : ∀ x ∈ U, HasStrictFDerivAt f (f' x) x)
    (hi : ∀ x ∈ U, Function.Injective (f' x)) {N : Set E} (hN : μ N = 0) :
    μ (f ⁻¹' N) = 0 := by
  set M := toMeasurable μ N
  have hM : MeasurableSet M := measurableSet_toMeasurable μ N
  have hM0 : μ M = 0 := (measure_toMeasurable N).trans hN
  have key : μ (f ⁻¹' M ∩ U) = 0 := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    let e : E ≃L[ℝ] E :=
      (LinearEquiv.ofInjectiveEndo (f' x : E →ₗ[ℝ] E) (hi x hx.2)).toContinuousLinearEquiv
    have he : HasStrictFDerivAt f (e : E →L[ℝ] E) x := by
      have : (e : E →L[ℝ] E) = f' x := by ext y; rfl
      rw [this]; exact hf x hx.2
    let O := (he.toOpenPartialHomeomorph f).source ∩ U
    have hO : IsOpen O := (he.toOpenPartialHomeomorph f).open_source.inter hU
    have hxO : x ∈ O := ⟨he.mem_toOpenPartialHomeomorph_source, hx.2⟩
    have hinj : InjOn f O := (he.toOpenPartialHomeomorph f).injOn.mono inter_subset_left
    refine ⟨f ⁻¹' M ∩ U ∩ O, inter_mem_nhdsWithin _ (hO.mem_nhds hxO), ?_⟩
    have hS : MeasurableSet (f ⁻¹' M ∩ O) := (hm hM).inter hO.measurableSet
    have hd : ∀ y ∈ f ⁻¹' M ∩ O, HasFDerivWithinAt f (f' y) (f ⁻¹' M ∩ O) y :=
      fun y hy => (hf y hy.2.2).hasFDerivAt.hasFDerivWithinAt
    have h1 := lintegral_abs_det_fderiv_eq_addHaar_image μ hS hd (hinj.mono inter_subset_right)
    rw [measure_mono_null (by rintro _ ⟨y, hy, rfl⟩; exact hy.1) hM0,
      lintegral_eq_zero_iff' (aemeasurable_ofReal_abs_det_fderivWithin μ hS hd),
      Filter.EventuallyEq, ae_restrict_iff' hS] at h1
    refine measure_mono_null ?_ h1
    rintro y ⟨⟨hy, -⟩, hy2⟩ h7
    have h3 : IsUnit (LinearMap.det (f' y : E →ₗ[ℝ] E)) :=
      LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo (f' y : E →ₗ[ℝ] E) (hi y hy2.2))
    have h4 : (f' y).det ≠ 0 := h3.ne_zero
    exact h4 (by simpa using h7 ⟨hy, hy2⟩)
  refine measure_mono_null ?_ (measure_union_null key hU0)
  intro x hx
  by_cases h : x ∈ U
  · exact Or.inl ⟨subset_toMeasurable μ N hx, h⟩
  · exact Or.inr h

/-- The version between different spaces of the same dimension. -/
theorem null_preimage {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    (hd : finrank ℝ E = finrank ℝ F) {f : E → F} {f' : E → E →L[ℝ] F} {U : Set E} (hU : IsOpen U)
    (hU0 : μ Uᶜ = 0) (hm : Measurable f) (hf : ∀ x ∈ U, HasStrictFDerivAt f (f' x) x)
    (hi : ∀ x ∈ U, Function.Injective (f' x)) {N : Set F} (hN : ν N = 0) :
    μ (f ⁻¹' N) = 0 := by
  let L : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hd.symm
  have h1 : μ (L.symm ⁻¹' N) = 0 := by
    have h2 : (ν.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map ν
    have h3 : (ν.map L.toHomeomorph.toMeasurableEquiv) (L.symm ⁻¹' N) = 0 := by
      rw [MeasurableEquiv.map_apply]
      refine measure_mono_null ?_ hN
      intro x hx
      simpa using hx
    exact Measure.absolutelyContinuous_isAddHaarMeasure μ (ν.map L) h3
  have h := null_preimage_endo μ (f := fun x => L (f x))
    (f' := fun x => (L : F →L[ℝ] E).comp (f' x))
    hU hU0 (L.continuous.measurable.comp hm)
    (fun x hx => HasStrictFDerivAt.comp x (L : F →L[ℝ] E).hasStrictFDerivAt (hf x hx))
    (fun x hx => L.injective.comp (hi x hx)) h1
  simpa [preimage, L.symm_apply_apply] using h

/-- The one-dimensional case. -/
theorem null_preimage_real {f f' : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hU0 : volume Uᶜ = 0)
    (hm : Measurable f) (hf : ∀ x ∈ U, HasStrictDerivAt f (f' x) x) (hi : ∀ x ∈ U, f' x ≠ 0)
    {N : Set ℝ} (hN : volume N = 0) : volume (f ⁻¹' N) = 0 :=
  null_preimage_endo volume hU hU0 hm (fun x hx => (hf x hx).hasStrictFDerivAt)
    (fun x hx a b h => mul_right_cancel₀ (hi x hx) (by simpa using h)) hN

end SphereFive
