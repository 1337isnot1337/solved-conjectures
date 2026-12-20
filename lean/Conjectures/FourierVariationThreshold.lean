import Conjectures.FourierVariationPinsker
import Conjectures.FourierInfoSum

/-! Total variation contracts under a common observation map. -/

namespace FourierDim.Info
open Finset
noncomputable section

variable {O Z : Type} [Fintype O] [Fintype Z]

theorem tv_push (p q : O → ℝ) (f : O → Z) :
    tv (push p f) (push q f) ≤ tv p q := by
  have b (z : Z) : |push p f z - push q f z| ≤ push (fun x => |p x-q x|) f z := by
    simp only [push,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
    by_cases e : f x = z <;> simp [e]
  have eq := push_avg (fun x => |p x-q x|) f (fun _ => 1)
  simp only [mul_one] at eq
  exact div_le_div_of_nonneg_right
    ((sum_le_sum (s:=univ) fun z _ => b z).trans_eq eq) (by norm_num : (0:ℝ) ≤ 2)

theorem tv_approx {p q : O → ℝ} {m n : Z → ℝ} (g : O → Z)
    (h : tv p q ≤ 1/3) (l : tv (push p g) m ≤ 1/12) (r : tv (push q g) n ≤ 1/12) :
    tv m n ≤ 1/2 := by
  have b := tv_triangle m (push p g) n
  rw [tv_symm m (push p g)] at b
  linarith only [b,tv_triangle (push p g) (push q g) n,tv_push p q g,h,l,r]

end
end FourierDim.Info
