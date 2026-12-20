import Conjectures.CliqueFreePackingSharpFluctuation

/-! A one-sided second-order bound for the excess-load penalty,
conditional on the group multipliers. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

private theorem penalty_tangent (r h t : ℝ) :
    penalty r t ≤ penalty r h + 2*max (h-r) 0*(t-h) + (t-h)^2 := by
  unfold penalty
  rcases le_total 0 (h-r) with a|a
  · rw [max_eq_left a]
    have e : (h-r)^2 + 2*(h-r)*(t-h) + (t-h)^2 = (t-r)^2 := by ring
    rw [e]
    rcases le_total 0 (t-r) with c|c
    · rw [max_eq_left c]
    rw [max_eq_right c,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [max_eq_right a]
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_add]
  rcases le_total 0 (t-r) with c|c
  · rw [max_eq_left c]
    exact pow_le_pow_left₀ c (by linarith only [a]) _
  rw [max_eq_right c,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

private theorem penalty_control {Ω : Type} [Fintype Ω] {w F T : Ω → ℝ}
    {h r δ : ℝ} (hw : ∀ ω, 0 ≤ w ω) (hf : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 2)
    (hr : 0 ≤ r) (hh : 0 ≤ h) (hd : 0 ≤ δ)
    (he : mean w F ≤ 1+2*δ) (hl : mean w (fun ω => F ω*(T ω-h)) ≤ 32*δ*h) :
    mean w (fun ω => F ω * penalty r (T ω)) ≤
      penalty r h + 66*δ*h^2 + 2*mean w (fun ω => (T ω-h)^2) := by
  let t := max (h-r) 0
  have t0 : 0 ≤ t := le_max_right _ _
  have t1 : t ≤ h := max_le (sub_le_self _ hr) hh
  have a := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*t by positivity)
  have b := mul_le_mul_of_nonneg_left he (sq_nonneg t)
  have c := pow_le_pow_left₀ t0 t1 2
  calc
    _ ≤ mean w (fun ω => t^2 * F ω + 2*t*(F ω * (T ω-h)) + 2*(T ω-h)^2) := by
      apply expect_le _ hw
      intro ω
      have he := mul_le_mul_of_nonneg_left (penalty_tangent r h (T ω)) (hf ω).1
      change _ ≤ F ω * (t^2 + 2*t*(T ω-h)+(T ω-h)^2) at he
      linarith only [he,mul_le_mul_of_nonneg_right (hf ω).2 (sq_nonneg (T ω-h))]
    _ ≤ _ := by
      simp only [expect_plus,expect_scale]
      change _ ≤ t^2 + _ + _
      linarith only [a,b,mul_le_mul_of_nonneg_left c hd,
        mul_le_mul_of_nonneg_left t1 (mul_nonneg hd hh)]

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V] {k : ℕ}
    {N : Cell B k V → Finset (Cell B k V)} {q : Cell B k V → ℝ}
    {D : B → Board k V} {θ : ℝ} {i j l : Cell B k V}


namespace Rare
variable (h : Rare N q D θ)
include h

theorem flagged_bias (hn : Neighbors N D) (z : Fin k ⊕ V) (i : Cell B k V)
    {y : Cell B k V → ℝ} (hy : ∀ j, 0 ≤ y j) :
    mean (law q) (fun ω => testFlag N q D z i ω *
      (flaggedLoad N q D y i ω - mass y (N i))) ≤ 32*θ^2*mass y (N i) := by
  let F := testFlag N q D z i
  have e (ω : Cell B k V → Bool) : testFlag N q D z i ω *
        (flaggedLoad N q D y i ω - mass y (N i)) =
      (∑ j ∈ N i, y j * (testFlag N q D z i ω*cellFlag N q D j ω)) - mass y (N i)*F ω := by
    rw [mul_sub,flaggedLoad,mul_sum,mul_comm _ (mass y (N i))]
    exact congrArg (· - mass y (N i)*F ω)
      (sum_congr rfl (fun _ _ => mul_left_comm _ _ _))
  have he := sum_le_sum (s:=N i) fun j hj =>
    mul_le_mul_of_nonneg_left (h.pair_mean hn z hj).2 (hy j)
  rw [← sum_mul] at he
  have ha := mul_le_mul_of_nonneg_left (h.test_mean hn z i).1 (mass_nonneg hy (N i))
  simp only [e,expect_sub,expect_sum,expect_scale]
  unfold F
  unfold mass at ha ⊢
  linarith only [he,ha]

theorem penalty_bound (hn : Neighbors N D) (z : Fin k ⊕ V) (i : Cell B k V)
    {y : Cell B k V → ℝ} (hy : ∀ j, 0 ≤ y j) {r : ℝ} (hr : 0 ≤ r) :
    mean (law q) (fun ω => testFlag N q D z i ω * penalty r (flaggedLoad N q D y i ω)) ≤
      penalty r (mass y (N i)) + 98*θ^2*(mass y (N i))^2 +
      16*(∑ t, q t * (mass y (N i ∩ N t))^2) + 32*θ*(∑ j ∈ N i, (y j)^2) := by
  have he := penalty_control (F:=testFlag N q D z i) (T:=flaggedLoad N q D y i)
    (law_nonneg h.nonneg fun i => (h.lt_one i).le)
    (fun ω => h.test_retained_bound z i ω ω) hr (mass_nonneg hy (N i))
    (sq_nonneg θ) (h.test_mean hn z i).2 (h.flagged_bias hn z i hy)
  linarith only [he,h.fluctuation hn i hy]

end Rare
end
end CliqueFreePacking.Sharp
