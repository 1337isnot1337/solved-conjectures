import Conjectures.EffectiveSelfSimilarNormality.Sums
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Functions of class `C^{1,α}` near a compact set
-/

open Set Filter Topology
open scoped NNReal

namespace EffectiveSelfSimilarNormality

/-- `f` is of class `C^{1,α}` on a neighborhood of `S`: it is differentiable on an open set
containing `S`, and its derivative is Hölder continuous there with exponent `α`. -/
def HolderC1 (α : ℝ) (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ S ⊆ U ∧ (∀ x ∈ U, DifferentiableAt ℝ f x) ∧
    ∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U, |deriv f x - deriv f y| ≤ C * |x - y| ^ α

/-- The first order expansion on a compact set, with one constant for all pairs of points. -/
theorem HolderC1.expansion {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (hf : HolderC1 α f S) :
    ∃ G : ℝ, ∀ x ∈ S, ∀ z ∈ S, |f z - f x - deriv f x * (z - x)| ≤ G * |z - x| ^ (1 + α) := by
  obtain ⟨U, hU, hSU, hd, C, hC⟩ := hf
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_thickening_subset_open hU hSU
  have hcU : ContinuousOn (deriv f) U := by
    intro x hx
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun y => C * |y - x| ^ α) (𝓝[U] x) (𝓝 0) := by
      have h2 : Tendsto (fun y : ℝ => C * |y - x| ^ α) (𝓝 x) (𝓝 (C * |x - x| ^ α)) :=
        ((((continuous_id.sub continuous_const).abs).rpow_const fun _ => Or.inr hα.le).const_mul
          C).tendsto x
      rw [sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.dist_eq]; exact hC y hy x hx
  have hfc : ContinuousOn f S := fun x hx => (hd x (hSU hx)).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hfc
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn (hcU.mono hSU)
  simp only [Real.norm_eq_abs] at hM₀ hM₁
  set M := max M₀ 0
  set M' := max M₁ 0
  refine ⟨max C 0 + (2 * M / δ ^ (1 + α) + M' / δ ^ α), fun x hx z hz => ?_⟩
  have hr0 : 0 ≤ |z - x| ^ (1 + α) := by positivity
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  rcases lt_or_ge |z - x| δ with h | h
  · -- the mean value theorem on the segment
    have hseg : uIcc x z ⊆ U := fun y hy => hδU (Metric.mem_thickening_iff.2 ⟨x, hx, by
      rw [Real.dist_eq]; exact (abs_sub_left_of_mem_uIcc hy).trans_lt h⟩)
    have h1 := (convex_uIcc x z).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => f y - deriv f x * y) (f' := fun y => deriv f y - deriv f x)
      (C := max C 0 * |z - x| ^ α) (x := x) (y := z)
      (fun y hy => ((hd y (hseg hy)).hasDerivAt.sub
        ((hasDerivAt_id y).const_mul (deriv f x) |>.congr_deriv (mul_one _))).hasDerivWithinAt)
      (fun y hy => by
        rw [Real.norm_eq_abs]
        refine (hC y (hseg hy) x (hSU hx)).trans ?_
        have h2 : |y - x| ≤ |z - x| := abs_sub_left_of_mem_uIcc hy
        gcongr
        exact le_max_left _ _) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 : f z - deriv f x * z - (f x - deriv f x * x) = f z - f x - deriv f x * (z - x) := by ring
    rw [h2] at h1
    refine h1.trans ?_
    rcases eq_or_ne z x with rfl | hne
    · simp only [sub_self, abs_zero, mul_zero]
      positivity
    have h3 : |z - x| ^ (1 + α) = |z - x| ^ α * |z - x| := by
      rw [add_comm, Real.rpow_add (abs_pos.2 (sub_ne_zero.2 hne)), Real.rpow_one]
    rw [mul_assoc, ← h3]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · -- distant points
    have hz0 : 0 < |z - x| := hδ.trans_le h
    have h1 : |f z - f x - deriv f x * (z - x)| ≤ 2 * M + M' * |z - x| := by
      have e1 : |f z| ≤ M := (hM₀ z hz).trans (le_max_left _ _)
      have e2 : |f x| ≤ M := (hM₀ x hx).trans (le_max_left _ _)
      have e3 : |deriv f x * (z - x)| ≤ M' * |z - x| := by
        rw [abs_mul]; gcongr; exact (hM₁ x hx).trans (le_max_left _ _)
      calc _ ≤ |f z - f x| + |deriv f x * (z - x)| := abs_sub _ _
        _ ≤ |f z| + |f x| + |deriv f x * (z - x)| := by gcongr; exact abs_sub _ _
        _ ≤ _ := by linarith
    refine h1.trans ?_
    have h2 : δ ^ (1 + α) ≤ |z - x| ^ (1 + α) := by gcongr
    have h3 : δ ^ α ≤ |z - x| ^ α := by gcongr
    have h4 : 2 * M ≤ 2 * M / δ ^ (1 + α) * |z - x| ^ (1 + α) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; gcongr
    have h5 : M' * |z - x| ≤ M' / δ ^ α * |z - x| ^ (1 + α) := by
      rw [add_comm, Real.rpow_add hz0, Real.rpow_one, ← mul_assoc]
      gcongr
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; gcongr
    have h6 : 0 ≤ max C 0 * |z - x| ^ (1 + α) := by positivity
    linarith

/-- A function of class `C^{1,α}` near a compact set is Lipschitz on the set. -/
theorem HolderC1.lipschitz {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (hf : HolderC1 α f S) : ∃ Λ : ℝ, ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ Λ * |x - y| := by
  obtain ⟨G, hG⟩ := hf.expansion hα hS
  obtain ⟨U, hU, hSU, hd, C, hC⟩ := hf
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  have hR' : ∀ x ∈ S, |x| ≤ R := fun x hx => by simpa using hR hx
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => absurd hx (Set.notMem_empty x)⟩
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR' x₀ hx₀)
  refine ⟨max G 0 * (2 * R) ^ α + (|deriv f x₀| + max C 0 * (2 * R) ^ α), fun x hx y hy => ?_⟩
  have hdist : ∀ a ∈ S, ∀ b ∈ S, |a - b| ≤ 2 * R := fun a ha b hb =>
    (abs_sub _ _).trans (by linarith [hR' a ha, hR' b hb])
  have h1 := hG y hy x hx
  have h2 : |deriv f y| ≤ |deriv f x₀| + max C 0 * (2 * R) ^ α := by
    have h3 : |deriv f y - deriv f x₀| ≤ max C 0 * (2 * R) ^ α := by
      refine (hC y (hSU hy) x₀ (hSU hx₀)).trans ?_
      have := hdist y hy x₀ hx₀
      gcongr
      exact le_max_left _ _
    have h4 := abs_sub_abs_le_abs_sub (deriv f y) (deriv f x₀)
    linarith
  have h5 : |x - y| ^ (1 + α) ≤ (2 * R) ^ α * |x - y| := by
    rcases eq_or_ne x y with rfl | hne
    · rw [sub_self, abs_zero, Real.zero_rpow (by linarith), mul_zero]
    rw [add_comm, Real.rpow_add (abs_pos.2 (sub_ne_zero.2 hne)), Real.rpow_one]
    have := hdist x hx y hy
    gcongr
  calc |f x - f y| = |(f x - f y - deriv f y * (x - y)) + deriv f y * (x - y)| := by congr 1; ring
    _ ≤ |f x - f y - deriv f y * (x - y)| + |deriv f y * (x - y)| := abs_add_le _ _
    _ ≤ max G 0 * ((2 * R) ^ α * |x - y|)
        + (|deriv f x₀| + max C 0 * (2 * R) ^ α) * |x - y| := by
        rw [abs_mul]
        refine add_le_add (h1.trans ?_) (by gcongr)
        have h6 : 0 ≤ |x - y| ^ (1 + α) := by positivity
        calc _ ≤ max G 0 * |x - y| ^ (1 + α) := by gcongr; exact le_max_left _ _
          _ ≤ _ := by gcongr
    _ = _ := by ring

/-- A finite family of functions, each Lipschitz on `S`, agrees on `S` with functions that are
Lipschitz on the line with a common constant. -/
theorem exists_extend {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i, ∃ Λ : ℝ, ∀ x ∈ S, ∀ y ∈ S, |f i x - f i y| ≤ Λ * |x - y|) :
    ∃ (F : ι → ℝ → ℝ) (Λ : ℝ), (∀ i x y, |F i x - F i y| ≤ Λ * |x - y|) ∧ ∀ i, ∀ x ∈ S, F i x = f i x := by
  choose Λ hΛ using hf
  have h1 : ∀ i, ∃ g : ℝ → ℝ, LipschitzWith (Real.toNNReal (Λ i)) g ∧ EqOn (f i) g S := fun i => by
    refine LipschitzOnWith.extend_real (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    rw [Real.dist_eq, Real.dist_eq]
    exact (hΛ i x hx y hy).trans (by gcongr; exact Real.le_coe_toNNReal _)
  choose F hF hFS using h1
  refine ⟨F, ∑ i, (Real.toNNReal (Λ i) : ℝ), fun i x y => ?_, fun i x hx => (hFS i hx).symm⟩
  have h2 := (hF i).dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at h2
  refine h2.trans ?_
  gcongr
  exact Finset.single_le_sum (f := fun i => (Real.toNNReal (Λ i) : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
    (Finset.mem_univ i)

end EffectiveSelfSimilarNormality
