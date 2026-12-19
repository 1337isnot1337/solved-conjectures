import Conjectures.JointWordLateInputs

/-! The bounded real case gives convergence of expectations.
Clip at the common bound before applying weak convergence. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [OpensMeasurableSpace X]
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    {x : ∀ n, Ω n → X} {y : ∀ n, Ω n → ℝ} {μ : ProbabilityMeasure X}
    {M : ℝ} {F : X → ℝ}

theorem follows_expectation (hw : Tendsto (fun n => finiteLaw (x n)) atTop (𝓝 μ))
    (hF : Measurable F) (he : ∀ᵐ z ∂(μ : Measure X), FollowsAt x y F z)
    (hM : 0 ≤ M) (hy : ∀ n w, |y n w| ≤ M) (hb : ∀ᵐ z ∂(μ : Measure X), |F z| ≤ M) :
    Tendsto (fun n => uniformMean (y n)) atTop (𝓝 (∫ z, F z ∂(μ : Measure X))) := by
  let c := fun t => max (-M) (min M t)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have b (t) : ‖c t‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  let g := BoundedContinuousFunction.ofNormedAddCommGroup c hc M b
  have eq (t) (ht : |t| ≤ M) : g t = t := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht
    exact (congrArg (max (-M)) (min_eq_right h₂)).trans (max_eq_right h₁)
  have hl := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (follows_law hw hF he) g
  rw [ProbabilityMeasure.toMeasure_map,integral_map hF.aemeasurable
    g.continuous.aestronglyMeasurable] at hl
  have eh : (fun z => g (F z)) =ᵐ[(μ : Measure X)] F := hb.mono fun z h => eq _ h
  rw [integral_congr_ae eh] at hl
  refine hl.congr fun n => ?_
  rw [finiteLaw_mean]
  exact congrArg uniformMean (funext fun w => eq _ (hy n w))


end
end FerayNonpower.Joint
