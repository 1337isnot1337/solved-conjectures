import Conjectures.SimplexCoverRepeat

/-!
# A lower estimate on the normalized diameter deficit

A comparison with an explicit sequence avoids any assumption that the
optimum is attained. Convergence of the optimum is only needed to state
the last two corollaries in terms of its leading constant.
-/
open Filter Topology
namespace SimplexSphereCover
noncomputable section

def comparison (n : ℕ) : ℝ :=
  (67/130) * (1 - 8/(Real.sqrt n + 8))^2

lemma block_cost (n : ℕ) :
    Real.sqrt (Fintype.card (Block n)) + 2 ≤ (Real.sqrt n + 8)/2 := by
  have h : 4 * Fintype.card (Block n) ≤ n + 12 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hc : 4 * (Fintype.card (Block n) : ℝ) ≤ n + 12 := by exact_mod_cast h
  rw [← le_sub_iff_add_le, Real.sqrt_le_iff]
  constructor
  · linarith [Real.sqrt_nonneg n]
  · linarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg n]

lemma comparison_le (n : ℕ) : comparison n ≤ (n:ℝ) * (threshold n)^2 / 2 := by
  have h : cubeMargin / ((Real.sqrt n + 8)/2) ≤ threshold n :=
    div_le_div_of_nonneg_left cubeMargin_nonneg (by positivity) (block_cost n)
  have hs := pow_le_pow_left₀ (div_nonneg cubeMargin_nonneg (by positivity)) h 2
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs
    (Nat.cast_nonneg (α := ℝ) n)) zero_le_two)
  have H : 1 - 8/(Real.sqrt n + 8) = Real.sqrt n/(Real.sqrt n + 8) := by
    field_simp
    ring
  rw [comparison, H, div_pow, div_pow, cubeMargin_sq, Real.sq_sqrt (by positivity)]
  exact le_of_eq (by field_simp; ring)

theorem comparison_ball (n : ℕ) : comparison n ≤ n * (1-uBall n) := by
  apply (comparison_le n).trans
  have b := mul_le_mul_of_nonneg_left (uBall_repeat n) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [b]

theorem comparison_sphere (n : ℕ) : comparison n ≤ n * (1-uSphere n) := by
  apply (comparison_ball n).trans
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (uSphere_le_uBall n) 1) (by positivity)

theorem comparison_limit : Tendsto comparison atTop (𝓝 (67/130)) := by
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ ↦ Real.sqrt n + 8) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (by norm_num)) hs
  have hz : Tendsto (fun n : ℕ ↦ 8 / (Real.sqrt n + 8)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  unfold comparison
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hz |>.pow 2).const_mul (67/130)

theorem ball_leading_lower {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ n * (1-uBall n)) atTop (𝓝 L)) : 67/130 ≤ L :=
  le_of_tendsto_of_tendsto comparison_limit h (Eventually.of_forall comparison_ball)

theorem sphere_leading_lower {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ n * (1-uSphere n)) atTop (𝓝 L)) : 67/130 ≤ L :=
  le_of_tendsto_of_tendsto comparison_limit h (Eventually.of_forall comparison_sphere)

end
end SimplexSphereCover
