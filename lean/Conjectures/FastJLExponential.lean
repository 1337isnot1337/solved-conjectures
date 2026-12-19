import Conjectures.FastJLTriple

/-! From exponential tails at integer thresholds to a uniform moment.
Only finite sums are involved. -/
namespace FastJL
open Real Finset
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A] [Nonempty A] {n : ℕ}

theorem exp_one_four : exp 1 ≤ 4 := by
  calc
    _ ≤ exp (log 2+log 2) := exp_le_exp.mpr (by linarith [log_half (x:=2) le_rfl])
    _ = _ := by rw [exp_add,exp_log (by norm_num)]; norm_num

theorem exp_steps (z : ℝ) (hn : z ≤ n+1) :
    exp z ≤ exp 1 + ∑ i ∈ range n, hit ((i:ℝ)+1 < z) * exp (i+1+1) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_add] at hn
    simpa using exp_le_exp.mpr hn
  | succ n ih =>
    rw [sum_range_succ,← add_assoc]
    by_cases h : (n:ℝ)+1 < z
    · rw [hit_true h,one_mul]
      have h₁ := exp_le_exp.mpr hn
      rw [Nat.cast_succ] at h₁
      exact h₁.trans (le_add_of_nonneg_left (add_nonneg (exp_pos _).le
        (sum_nonneg fun _ _ => mul_nonneg (hit_nn _) (exp_pos _).le)))
    rw [hit_false h,zero_mul,add_zero]
    exact ih (not_lt.mp h)

theorem exp_moment {Z : A → ℝ} (hb : ∀ a, Z a ≤ n+1)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      avg (fun a => hit ((j:ℝ) < Z a)) ≤ 10*exp (-(6*j))) :
    avg (fun a => exp (Z a)) ≤ 84 := by
  apply le_trans (avg_mono fun a => exp_steps _ (hb a))
  rw [avg_add,avg_const,avg_sum (range n) (fun i a => hit (↑i+1 < Z a) * exp (i+1+1))]
  have hh (i : ℕ) (hi : i ∈ range n) :
      avg (fun a => hit ((i:ℝ)+1 < Z a) * exp (i+1+1)) ≤ 40*exp (-(i:ℝ)) := by
    have ht := h (i+1) (by omega) (mem_range.mp hi)
    rw [Nat.cast_succ] at ht
    rw [avg_mul]
    refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
    rw [mul_assoc,← exp_add]
    calc
      _ ≤ 10 * exp (1 + -(i:ℝ)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])) (by norm_num)
      _ ≤ _ := by
        rw [exp_add,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith [exp_one_four]) (exp_pos _).le
  refine (add_le_add exp_one_four (sum_le_sum hh)).trans ?_
  rw [← mul_sum]
  have hg := geom_half n
  rw [Fin.sum_univ_eq_sum_range (fun j => exp (-(j:ℝ)))] at hg
  linarith

theorem convex_exp {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) (z : ℝ) :
    exp (c*z) ≤ 1-c+c*exp z := by
  have h₁ : exp (c*z) * (-c*z+1) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp (-c*z)) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,show c*z+-c*z = 0 by ring,exp_zero]
  have h₂ : exp (c*z) * (z-c*z+1) ≤ exp z := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp (z-c*z)) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,show c*z+(z-c*z) = z by ring]
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hc₁),
    mul_le_mul_of_nonneg_left h₂ hc]

end
end FastJL
