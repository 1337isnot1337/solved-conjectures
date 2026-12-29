import Conjectures.NormalityBeyondPisot.Spectral
import Conjectures.NormalityBeyondPisot.SceneryMain

/-!
# The spectral form of the scenery theorem

The scaling flow is a jointly measurable semiflow, so the ergodicity hypothesis of the scenery
theorem can be replaced by a condition on the eigenvalues.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal BoundedContinuousFunction

namespace NormalityBeyondPisot

/-- The scenery depends measurably on the measure, the point and the time. -/
lemma measurable_scene_kernel {A : Type*} [MeasurableSpace A] (κ : Kernel A ℝ) [IsSFiniteKernel κ] :
    Measurable fun r : A × ℝ × ℝ => scene (κ r.1) r.2.1 r.2.2 := by
  refine measurable_normLaw _ (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
  have hS : MeasurableSet {r : (A × ℝ × ℝ) × ℝ |
      |exp r.1.2.2 * (r.2 - r.1.2.1)| ≤ 1 ∧ exp r.1.2.2 * (r.2 - r.1.2.1) ∈ s} := by
    have hm : Measurable fun r : (A × ℝ × ℝ) × ℝ => exp r.1.2.2 * (r.2 - r.1.2.1) := by fun_prop
    exact (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const).inter (hm hs)
  have h := Kernel.measurable_kernel_prodMk_left
    (κ := Kernel.comap κ (Prod.fst : A × ℝ × ℝ → A) measurable_fst) hS
  have e : ∀ r : A × ℝ × ℝ, (((κ r.1).restrict (ball r.2.1 r.2.2)).map fun v => exp r.2.2 * (v - r.2.1)) s
      = κ r.1 (Prod.mk r ⁻¹' {r : (A × ℝ × ℝ) × ℝ |
          |exp r.1.2.2 * (r.2 - r.1.2.1)| ≤ 1 ∧ exp r.1.2.2 * (r.2 - r.1.2.1) ∈ s}) := by
    intro r
    have hm : Measurable fun v : ℝ => exp r.2.2 * (v - r.2.1) := by fun_prop
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), inter_comm]
    congr 1
    ext v
    exact and_congr mem_ball Iff.rfl
  simp only [e]
  exact h

lemma measurable_zoom_joint : Measurable fun r : Scene × ℝ => zoom r.2 r.1 :=
  (measurable_scene_kernel (onLine : Kernel Scene ℝ)).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- The semigroup law of the scaling flow. -/
lemma zoom_zoom {u w : ℝ} (hu : 0 ≤ u) (θ : Scene) : zoom u (zoom w θ) = zoom (w + u) θ := by
  by_cases h0 : onLine θ (ball 0 (w + u)) = 0
  · have h1 : zoom (w + u) θ = pointScene := scene_of_null h0
    rw [h1]
    by_cases h2 : onLine θ (ball 0 w) = 0
    · have h3 : zoom w θ = pointScene := scene_of_null h2
      rw [h3, zoom_pointScene]
    · refine scene_of_null ?_
      rw [zoom, scene_ball hu h2 (measure_ne_top _ _), h0, mul_zero]
  · exact zoom_scene hu h0 (measure_ne_top _ _)

/-- **The spectral condition.** For an ergodic distribution of the scaling flow the magnification by
`b` acts ergodically if and only if no nonzero integer multiple of `1 / log b` is an eigenvalue. -/
theorem ergodic_zoom_iff {b : ℝ} (hb : 1 < b) {Q : Measure Scene} [IsProbabilityMeasure Q]
    (hinv : ∀ u, 0 ≤ u → MeasurePreserving (zoom u) Q Q) (herg : FlowErgodic zoom Q) :
    Ergodic (zoom (log b)) Q ↔ ∀ n : ℤ, n ≠ 0 → ¬ IsEigenvalue zoom Q (n / log b) :=
  ergodic_iff_no_eigenvalue measurable_zoom_joint hinv (fun _ _ hu _ θ => zoom_zoom hu θ) herg (log_pos hb)

/-- **The scenery theorem with the spectral condition.** -/
theorem scenery_equidistribution_of_spectrum {b : ℝ} (hb : 1 < b) {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {Q : Measure Scene} [IsProbabilityMeasure Q] (hgen : Generates μ Q)
    (hinv : ∀ u, 0 ≤ u → MeasurePreserving (zoom u) Q Q) (herg : FlowErgodic zoom Q)
    (hspec : ∀ n : ℤ, n ≠ 0 → ¬ IsEigenvalue zoom Q (n / log b))
    (hQ : Q ≠ Measure.dirac pointScene) {f : ℝ ≃ ℝ} (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 f.symm) :
    ∀ᵐ x ∂μ, Equidistributes (fun k => (greedy b)^[k] (f x)) (parry b) :=
  scenery_equidistribution hb hgen hinv ((ergodic_zoom_iff hb hinv herg).2 hspec) hQ hf hf'

end NormalityBeyondPisot
