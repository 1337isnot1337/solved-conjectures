import Conjectures.PachSelectionConstant.Asymptotics
import Conjectures.PachSelectionConstant.Measures
import Conjectures.PachSelectionConstant.Scaling

/-!
# The order of growth of Pach's selection constant

For `d + 1` sets of `n` points in `ℝ^d` Pach's theorem gives a point `p` and subsets with at least
`c_d n` elements such that `p` lies in all closed simplices with one vertex in each subset.
`pachConstant d` is the largest such constant `c_d` (`isGreatest_pachConstant`).

* `theorem_one` is the explicit lower bound for every `d ≥ 1`, and `theorem_one_asymptotic` is its
  form `e^(-(2 + o(1)) d ln d)`.
* `pachConstant_le` is an explicit upper bound for every `d ≥ 1`.  It implies the theorem of
  Karasev, Kynčl, Paták, Patáková and Tancer, `karasev_upper_bound`.
* `corollary_two` and `corollary_two_limit_points` are the two parts of Corollary 2.  They have no
  hypotheses, because the upper bound is proved here.

The submodules contain the lemmas: `Cyclic` (Lemma 3, Corollary 4 and Claim 6), `Gurvits` and
`Position` (Section 2), `Cells` and `Core` (Sections 3 to 5), `Lower` (general position and
Theorem 1), `Prekopa` and `Upper` (the upper bound), `Asymptotics`, `Measures` (Remark 1) and
`Scaling` (Remark 2).
-/

namespace PachSelectionConstant

open Filter Topology Asymptotics

/-- **Theorem 1.**  With `D = d + 1`, for every `d ≥ 1` Pach's selection constant is at least
`e^(-D) / (8 D²) * (1 + 40 D²)^(-D)`. -/
theorem theorem_one (d : ℕ) (hd : 1 ≤ d) :
    Real.exp (-((d : ℝ) + 1)) / (8 * ((d : ℝ) + 1) ^ 2) *
      ((1 + 40 * ((d : ℝ) + 1) ^ 2) ^ (d + 1))⁻¹ ≤ pachConstant d :=
  le_csSup (bddAbove_isPachConstant d) (isPachConstant_lowerBound hd)

/-- An explicit upper bound, proved here with Gaussian measure and the Prékopa–Leindler
inequality. -/
theorem pachConstant_le (d : ℕ) (hd : 1 ≤ d) :
    pachConstant d ≤ Real.exp (6 * d) * √(Real.pi * (Real.log (d + 1) / d)) ^ d :=
  (isGreatest_pachConstant d).1.le hd

theorem pachConstant_pos {d : ℕ} (hd : 1 ≤ d) : 0 < pachConstant d :=
  lt_of_lt_of_le (lowerBound_pos d) (theorem_one d hd)

/-- The ratio `ln (1 / c_d) / (d ln d)`. -/
noncomputable def ratio (d : ℕ) : ℝ := Real.log (1 / pachConstant d) / (d * Real.log d)

theorem ratio_bounds : ∀ᶠ d : ℕ in atTop,
    Real.log (1 / upperBound d) / (d * Real.log d) ≤ ratio d ∧
      ratio d ≤ Real.log (1 / lowerBound d) / (d * Real.log d) := by
  filter_upwards [eventually_ge_atTop 1, tendsto_log_nat.eventually_gt_atTop 0] with d hd hlog
  have hpos := pachConstant_pos hd
  have h1 := upperBound_pos hd
  have h2 := lowerBound_pos d
  constructor
  · refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (by positivity)
    exact one_div_le_one_div_of_le hpos (pachConstant_le d hd)
  · refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (by positivity)
    exact one_div_le_one_div_of_le h2 (theorem_one d hd)

/-- The upper bound of Karasev and coauthors in its original form
`c_d ≤ e^(-(1/2 - o(1)) d ln d)`. -/
theorem karasev_upper_bound : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ d : ℕ, 2 ≤ d → pachConstant d ≤ Real.exp (-((1 / 2 - ε d) * (d * Real.log d))) := by
  refine ⟨fun d => 1 / 2 - Real.log (1 / upperBound d) / (d * Real.log d), ?_, fun d hd => ?_⟩
  · have h := tendsto_upperBound.const_sub (1 / 2)
    rwa [sub_self] at h
  · have hd' : (1 : ℝ) < d := by exact_mod_cast hd
    have hlog : 0 < Real.log d := Real.log_pos hd'
    have h1 := upperBound_pos (by omega : 1 ≤ d)
    rw [sub_sub_cancel, div_mul_cancel₀ _ (by positivity), one_div, Real.log_inv, neg_neg,
      Real.exp_log h1]
    exact pachConstant_le d (by omega)

/-- Theorem 1 in the form `c_d ≥ e^(-(2 + o(1)) d ln d)`. -/
theorem theorem_one_asymptotic : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ d : ℕ, 2 ≤ d → Real.exp (-((2 + ε d) * (d * Real.log d))) ≤ pachConstant d := by
  refine ⟨fun d => Real.log (1 / lowerBound d) / (d * Real.log d) - 2, ?_, fun d hd => ?_⟩
  · simpa using tendsto_lowerBound.sub_const 2
  · have hd' : (1 : ℝ) < d := by exact_mod_cast hd
    have hlog : 0 < Real.log d := Real.log_pos hd'
    rw [add_sub_cancel, div_mul_cancel₀ _ (by positivity), one_div, Real.log_inv, neg_neg,
      Real.exp_log (lowerBound_pos d)]
    exact theorem_one d (by omega)

/-- **Corollary 2**, first part: `ln (1 / c_d) = Θ(d ln d)`. -/
theorem corollary_two :
    (fun d : ℕ => Real.log (1 / pachConstant d)) =Θ[atTop] fun d : ℕ => (d : ℝ) * Real.log d := by
  have h1 : ∀ᶠ d : ℕ in atTop, 1 / 4 ≤ ratio d ∧ ratio d ≤ 3 := by
    filter_upwards [ratio_bounds,
      tendsto_upperBound.eventually_const_le (by norm_num : (1 / 4 : ℝ) < 1 / 2),
      tendsto_lowerBound.eventually_le_const (by norm_num : (2 : ℝ) < 3)] with d h1 h2 h3
    exact ⟨h2.trans h1.1, h1.2.trans h3⟩
  have h2 : ∀ᶠ d : ℕ in atTop, (0 : ℝ) < d * Real.log d := by
    filter_upwards [eventually_ge_atTop 1, tendsto_log_nat.eventually_gt_atTop 0] with d hd hlog
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  constructor
  · refine IsBigO.of_bound 3 ?_
    filter_upwards [h1, h2] with d h h0
    have h3 := h.2
    have h4 := h.1
    rw [ratio, div_le_iff₀ h0] at h3
    rw [ratio, le_div_iff₀ h0] at h4
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, abs_of_nonneg (by linarith)]
    exact h3
  · refine IsBigO.of_bound 4 ?_
    filter_upwards [h1, h2] with d h h0
    have h4 := h.1
    rw [ratio, le_div_iff₀ h0] at h4
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, abs_of_nonneg (by linarith)]
    linarith

/-- **Corollary 2**, second part: all limit points of `ln (1 / c_d) / (d ln d)` lie in
`[1/2, 2]`. -/
theorem corollary_two_limit_points (a : ℝ)
    (ha : MapClusterPt a atTop fun d : ℕ => Real.log (1 / pachConstant d) / (d * Real.log d)) :
    a ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
    refine isClosed_Ici.mem_of_mapClusterPt ha ?_
    filter_upwards [ratio_bounds, tendsto_upperBound.eventually_const_le hb] with d h1 h2
    exact h2.trans h1.1
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    refine isClosed_Iic.mem_of_mapClusterPt ha ?_
    filter_upwards [ratio_bounds, tendsto_lowerBound.eventually_le_const hb] with d h1 h2
    exact h1.2.trans h2

/-! Checks and small additions for the review of `PachSelectionConstant`. -/

open Filter Topology

/-- The admissible constants are exactly the numbers up to `pachConstant d`. -/
theorem isPachConstant_iff (d : ℕ) (c : ℝ) : IsPachConstant d c ↔ c ≤ pachConstant d := by
  refine ⟨fun h => (isGreatest_pachConstant d).2 h, fun h n X hX => ?_⟩
  obtain ⟨p, Y, h1, h2, h3⟩ := (isGreatest_pachConstant d).1 n X hX
  exact ⟨p, Y, h1, fun i => (mul_le_mul_of_nonneg_right h n.cast_nonneg).trans (h2 i), h3⟩

theorem pachConstant_le_one (d : ℕ) : pachConstant d ≤ 1 :=
  (isGreatest_pachConstant d).1.le_one

/-- In dimension zero all points coincide and nothing has to be discarded. -/
theorem pachConstant_zero : pachConstant 0 = 1 := by
  refine le_antisymm (pachConstant_le_one 0) ((isPachConstant_iff 0 1).1 fun n X hX => ?_)
  refine ⟨0, X, fun i => subset_rfl, fun i => by rw [hX i, one_mul], fun y _ => ?_⟩
  exact subset_convexHull ℝ _ ⟨0, Subsingleton.elim _ _⟩

/-- **Remark 2** in one statement: some positive diagonal similarity has Euclidean operator norm at
most `2 L`. -/
theorem exists_diagonal_scaling_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ)
    (h : ∀ θ : ι → ℂ, (∀ i, ‖θ i‖ < 1) → (1 - V * Matrix.diagonal θ).det ≠ 0) :
    ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ ∀ x : ι → ℂ,
      √(∑ j, ‖(((Matrix.diagonal fun k => ((s k : ℝ) : ℂ))⁻¹ * V *
        Matrix.diagonal fun k => ((s k : ℝ) : ℂ)).mulVec x) j‖ ^ 2) ≤
          2 * Fintype.card ι * √(∑ i, ‖x i‖ ^ 2) := by
  obtain ⟨s, hs, h2⟩ := exists_diagonal_scaling V h
  exact ⟨s, hs, norm_scaled_le _ h2⟩

end PachSelectionConstant
