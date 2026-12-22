import Conjectures.UlamMomentPattern
import Mathlib.Algebra.BigOperators.Option

namespace Ulam.Moment
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n r K : ℕ} {U V W β D : ℝ}

def cost (U V W : ℝ) (z : Option (Fin r) × Option (Fin r)) : ℝ :=
  match z with
  | (none,none) => 1
  | (some _,none) => V
  | (none,some _) => V
  | (some i,some j) => if i = j then U else W

theorem cost_iff (p : Pattern r) (j : Fin r) :
    cost U V W (p j) =
      (if copied p j then U else 1)*(if single p j then V else 1)*
        (if crossed p j then W else 1) := by
  rcases h : p j with ⟨_|i,_|k⟩
  · simp [copied,single,crossed,h,cost]
  · simp [copied,single,crossed,h,cost]
  · simp [copied,single,crossed,h,cost]
  by_cases e : i = k
  · subst i
    simp [copied,single,crossed,h,cost]
  simp [copied,single,crossed,h,cost,e,Ne.symm e]

theorem weight_product (p : Pattern r) :
    U^copies p * V^singles p * W^crosses p = ∏ j, cost U V W (p j) := by
  simp only [cost_iff,prod_mul_distrib,← prod_filter,prod_const,copies,singles,crosses]

theorem cost_sum (r : ℕ) (U V W : ℝ) (hw : 0 ≤ W) :
    ∑ z : Option (Fin r) × Option (Fin r), cost U V W z ≤
      1 + r*U + 2*r*V + r^2*W := by
  have line (i : Fin r) : (∑ j : Fin r, cost U V W (some i,some j)) ≤ U + r*W := by
    calc
      _ ≤ ∑ j : Fin r, ((if i = j then U else 0) + W) := by
        refine sum_le_sum fun j _ => ?_
        by_cases e : i = j <;> simp [cost,e,hw]
      _ = _ := by rw [sum_add_distrib]; simp
  rw [Fintype.sum_prod_type]
  simp only [univ_option,sum_insertNone]
  calc
    _ ≤ 1 + (∑ _ : Fin r, V) + ∑ _ : Fin r, (V + (U + r*W)) :=
      add_le_add le_rfl (sum_le_sum fun i _ => add_le_add le_rfl (line i))
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end
end Ulam.Moment
