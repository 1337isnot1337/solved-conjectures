import Conjectures.MooreRootsDefs

/-! Cluster proportions and normalized sums include all multiplicities. -/

namespace MooreGap.Roots
open Finset
noncomputable section

variable {k : ℕ}

theorem grouped (R : Multiset ℝ) (b : ℝ → Fin k) (f : Fin k → ℝ) :
    ∑ i, (((R.filter fun x => b x = i).card:ℝ) * f i) =
    (R.map fun x => f (b x)).sum := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons x R ih =>
    have term (i : Fin k) :
        (((x ::ₘ R).filter fun y => b y = i).card:ℝ) * f i =
        (if b x = i then f i else 0) + ((R.filter fun y => b y = i).card:ℝ)*f i := by
      by_cases h : b x = i
      · rw [Multiset.filter_cons_of_pos (p:=fun y => b y = i) (a:=x) R h,Multiset.card_cons,ite_eq_left h]
        push_cast
        ring
      rw [Multiset.filter_cons_of_neg (p:=fun y => b y = i) (a:=x) R h,ite_eq_right h,zero_add]
    simp only [term,sum_add_distrib,ih,Multiset.map_cons,Multiset.sum_cons]
    simp

theorem grouped_mean (R : Multiset ℝ) (b : ℝ → Fin k) (f : Fin k → ℝ) :
    ∑ i, proportion R b i * f i = (R.map fun x => f (b x)).sum / (R.card:ℝ) := by
  rw [← grouped]
  simp only [proportion,div_eq_inv_mul,mul_assoc,← mul_sum]

theorem sum_diff (R : Multiset ℝ) (f g : ℝ → ℝ) {e : ℝ}
    (good : ∀ x ∈ R, |f x - g x| ≤ e) :
    |(R.map f).sum - (R.map g).sum| ≤ R.card * e := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons x R ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,
      Multiset.card_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_*e) e,
      add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (good x (Multiset.mem_cons_self _ _))
      (ih fun y hy => good y (Multiset.mem_cons_of_mem hy)))

theorem mean_diff (R : Multiset ℝ) (f g : ℝ → ℝ) {e : ℝ} (nn : 0 ≤ e)
    (good : ∀ x ∈ R, |f x - g x| ≤ e) :
    |(R.map f).sum / (R.card:ℝ) - (R.map g).sum / (R.card:ℝ)| ≤ e := by
  by_cases h : R.card = 0
  · simpa [h] using nn
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) R.card),
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)),mul_comm]
  exact sum_diff R f g good

end
end MooreGap.Roots
