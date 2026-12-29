import Conjectures.NormalityBeyondPisot.SpectralScenery

/-!
# Countably many tests for generation

The convergence of the time averages at a point can be tested on countably many functions and on
integer times, so that it is a measurable condition on the point.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open scoped ENNReal BoundedContinuousFunction

namespace NormalityBeyondPisot

section averages

variable {F : ℝ → ℝ} (hF : Measurable F) {C a : ℝ} (hC : ∀ u, |F u| ≤ C)
include hF hC

lemma intervalIntegrable_of_abs_le (x y : ℝ) : IntervalIntegrable F volume x y :=
  (intervalIntegrable_const (c := C)).mono_fun hF.aestronglyMeasurable (Eventually.of_forall fun h => by
    simp only [Real.norm_eq_abs]; exact (hC _).trans (le_abs_self C))

omit hF in
lemma abs_interval_le (x y : ℝ) : |∫ u in x..y, F u| ≤ C * |y - x| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := C) (f := F) fun h _ => hC h
  rwa [Real.norm_eq_abs] at this

/-- The starting time does not matter. -/
lemma tendsto_average_of_shift {c : ℝ}
    (h : Tendsto (fun T : ℝ => T⁻¹ * ∫ u in (0 : ℝ)..T, F (c + u)) atTop (𝓝 a)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ u in (0 : ℝ)..T, F u) atTop (𝓝 a) := by
  have hi := intervalIntegrable_of_abs_le hF hC
  have h1 : Tendsto (fun T : ℝ => T⁻¹ * ((∫ u in (0 : ℝ)..c, F u) - ∫ u in T..T + c, F u)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T : ℝ => T⁻¹ * (2 * (C * |c|))) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT
      rw [norm_mul, norm_inv, Real.norm_of_nonneg hT.le, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT.le)
      have h2 := abs_interval_le hC 0 c
      have h3 := abs_interval_le hC T (T + c)
      rw [sub_zero] at h2
      rw [add_sub_cancel_left] at h3
      exact (abs_sub _ _).trans (by linarith)
    · simpa using tendsto_inv_atTop_zero.mul_const (2 * (C * |c|))
  have h2 := h.add h1
  rw [add_zero] at h2
  refine h2.congr fun T => ?_
  have h3 : ∫ u in (0 : ℝ)..T, F (c + u) = ∫ u in c..T + c, F u := by
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := T) F c
    rwa [add_zero, add_comm c T] at this
  have h4 := intervalIntegral.integral_add_adjacent_intervals (hi 0 c) (hi c (T + c))
  have h5 := intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (T + c))
  rw [h3, ← mul_add]
  congr 1
  linarith

/-- Integer times suffice. -/
lemma tendsto_average_of_nat
    (h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ u in (0 : ℝ)..N, F u) atTop (𝓝 a)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ u in (0 : ℝ)..T, F u) atTop (𝓝 a) := by
  have hi := intervalIntegrable_of_abs_le hF hC
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h1 : Tendsto (fun T : ℝ => T⁻¹ * ∫ u in (⌊T⌋₊ : ℝ)..T, F u) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T : ℝ => T⁻¹ * C) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT
      rw [norm_mul, norm_inv, Real.norm_of_nonneg hT.le, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((abs_interval_le hC _ _).trans ?_) (inv_nonneg.2 hT.le)
      have h2 := Nat.floor_le hT.le
      have h3 := Nat.lt_floor_add_one T
      rw [abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right hC0 (by linarith)
    · simpa using tendsto_inv_atTop_zero.mul_const C
  have h2 := (((tendsto_nat_floor_div_atTop (R := ℝ)).mul (h.comp tendsto_nat_floor_atTop))).add h1
  rw [one_mul, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hf : (⌊T⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (Nat.floor_pos.2 hT).ne'
  have hT0 : T ≠ 0 := by linarith
  have h5 := intervalIntegral.integral_add_adjacent_intervals (hi 0 ⌊T⌋₊) (hi ⌊T⌋₊ T)
  simp only [Function.comp_apply]
  rw [← h5]; field_simp

end averages

/-- **Countably many tests.** -/
theorem exists_scene_tests : ∃ g : ℕ → Scene →ᵇ ℝ, ∀ (θ : ℝ → Scene), Measurable θ → ∀ (Q : Measure Scene),
    IsProbabilityMeasure Q →
    (∀ i, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ u in (0 : ℝ)..N, g i (θ u)) atTop (𝓝 (∫ η, g i η ∂Q))) →
    ∀ g : Scene →ᵇ ℝ, Tendsto (fun T : ℝ => T⁻¹ * ∫ u in (0 : ℝ)..T, g (θ u)) atTop (𝓝 (∫ η, g η ∂Q)) := by
  let d : ℕ → C(Scene, ℝ) := TopologicalSpace.denseSeq _
  refine ⟨fun i => BoundedContinuousFunction.mkOfCompact (d i), fun θ hθ Q hQ h f => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.1
    (TopologicalSpace.denseRange_denseSeq C(Scene, ℝ) f.toContinuousMap) (ε / 3) (by positivity)
  set g := BoundedContinuousFunction.mkOfCompact (d i) with hg
  have hfg : ∀ η, |f η - g η| ≤ ε / 3 := fun η => by
    have h1 := ContinuousMap.dist_apply_le_dist (f := f.toContinuousMap) (g := d i) η
    rw [Real.dist_eq] at h1
    exact h1.trans hi.le
  have hfm : Measurable fun u => f (θ u) := f.continuous.measurable.comp hθ
  have hgm : Measurable fun u => g (θ u) := g.continuous.measurable.comp hθ
  have hreal := tendsto_average_of_nat hgm (fun u => g.norm_coe_le_norm (θ u)) (h i)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.1 hreal (ε / 3) (by positivity)
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have hT0 : 0 < T := one_pos.trans_le ((le_max_right _ _).trans hT)
  have h1 : dist (T⁻¹ * ∫ u in (0 : ℝ)..T, f (θ u)) (T⁻¹ * ∫ u in (0 : ℝ)..T, g (θ u)) ≤ ε / 3 := by
    rw [Real.dist_eq, ← mul_sub, ← intervalIntegral.integral_sub
      (intervalIntegrable_of_abs_le hfm (fun u => f.norm_coe_le_norm (θ u)) _ _)
      (intervalIntegrable_of_abs_le hgm (fun u => g.norm_coe_le_norm (θ u)) _ _), abs_mul, abs_inv, abs_of_pos hT0,
      inv_mul_le_iff₀ hT0, mul_comm T]
    have := abs_interval_le (F := fun u => f (θ u) - g (θ u)) (fun u => hfg (θ u)) 0 T
    rwa [sub_zero, abs_of_pos hT0] at this
  have h2 : dist (∫ η, g η ∂Q) (∫ η, f η ∂Q) ≤ ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (g.integrable Q) (f.integrable Q)]
    refine (norm_integral_le_of_norm_le_const (C := ε / 3) (Eventually.of_forall fun η => ?_)).trans (by simp)
    rw [Real.norm_eq_abs, abs_sub_comm]; exact hfg η
  have h3 := hT₀ T ((le_max_left _ _).trans hT)
  calc dist (T⁻¹ * ∫ u in (0 : ℝ)..T, f (θ u)) (∫ η, f η ∂Q)
      ≤ _ := dist_triangle4 _ (T⁻¹ * ∫ u in (0 : ℝ)..T, g (θ u)) (∫ η, g η ∂Q) _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- The points that pass a test form a measurable set. -/
lemma measurableSet_test (μ : Measure ℝ) [SFinite μ] (g : Scene →ᵇ ℝ) (a : ℝ) :
    MeasurableSet {x | Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ u in (0 : ℝ)..N, g (scene μ x u)) atTop (𝓝 a)} := by
  refine measurableSet_tendsto_fun (fun N => ?_) measurable_const
  have h1 : Measurable fun r : ℝ × ℝ => g (scene μ r.1 r.2) := g.continuous.measurable.comp (measurable_scene μ)
  simp only [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
  exact h1.stronglyMeasurable.integral_prod_right'.measurable.const_mul _

end NormalityBeyondPisot
