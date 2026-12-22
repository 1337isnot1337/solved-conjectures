import Conjectures.Asides.Xkcd2529Unfold

/-! # Counting sets of distinct positive spans by their sum -/

namespace MarbleWalk.Bridges
open Finset
noncomputable section

def codes (n : ℕ) (t : ℝ) :=
  (Icc 1 n).powerset.filter fun S : Finset ℕ => (↑(∑ i ∈ S, i):ℝ) ≤ t

private theorem majorant (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i ∈ s, (f i+1)) ≤ Real.exp (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha,Real.exp_add]
    exact mul_le_mul (Real.add_one_le_exp _) ih
      (prod_nonneg fun i _ => add_nonneg (hf i) zero_le_one) (Real.exp_pos _).le

private theorem geometric (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∑ j ∈ Icc 1 n, Real.exp (-δ*j) ≤ 1/δ := by
  let f (i : ℕ) := Real.exp (-δ*i)
  have e : Icc 1 n = Ico 1 (n+1) := by ext; simp
  rw [le_div_iff₀ hd,e,sum_Ico_eq_sum_range,Nat.add_sub_cancel,sum_mul]
  calc
    _ ≤ ∑ j ∈ range n, (f j - f (j+1)) := by
      refine sum_le_sum fun j _ => ?_
      rw [Nat.add_comm 1 j]
      have he : f j = f (j+1) * Real.exp δ := by
        unfold f
        rw [← Real.exp_add,Nat.cast_succ]
        congr 1
        ring
      rw [he]
      change f (j+1) * δ ≤ _
      linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) (show 0 ≤ f (j+1)
        from (Real.exp_pos _).le)]
    _ ≤ 1 := by
      rw [sum_range_sub']
      have h : f 0 = 1 := by simp [f]
      exact (sub_le_self _ (Real.exp_pos _).le).trans_eq h

theorem codes_bound (n : ℕ) (t : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ((codes n t).card:ℝ) ≤ Real.exp (δ*t + 1/δ) := by
  let f (j : ℕ) := Real.exp (-δ*j)
  have h : ((codes n t).card:ℝ) * Real.exp (-δ*t) ≤ Real.exp (1/δ) := by
    calc
      _ ≤ ∑ S ∈ codes n t, ∏ j ∈ S, f j := by
        rw [← nsmul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun S hS => ?_
        have ht := (mem_filter.mp hS).2
        unfold f
        rw [← Real.exp_sum, ← mul_sum, ← Nat.cast_sum,Real.exp_le_exp]
        exact mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hd.le)
      _ ≤ ∑ S ∈ (Icc 1 n).powerset, ∏ j ∈ S, f j := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => prod_nonneg fun _ _ => (Real.exp_pos _).le
      _ ≤ Real.exp (1/δ) := by
        rw [← prod_add_one]
        exact (majorant _ f (fun _ => (Real.exp_pos _).le)).trans
          (Real.exp_le_exp.mpr (geometric n hd))
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-δ*t))
  rw [← Real.exp_add,show δ*t + 1/δ + -δ*t = 1/δ by ring]
  exact h

end
end MarbleWalk.Bridges
