import Conjectures.FourierInfoLog

/-! Total variation on a finite set. -/

namespace FourierDim.Info
open Finset
noncomputable section

variable {X : Type} [Fintype X]

def tv (p q : X → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

theorem tv_nonneg (p q : X → ℝ) : 0 ≤ tv p q :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem tv_symm (p q : X → ℝ) : tv p q = tv q p := by
  unfold tv
  exact congrArg (· / 2) (sum_congr rfl fun _ _ => abs_sub_comm _ _)

theorem tv_self (p : X → ℝ) : tv p p = 0 := by
  simp [tv]

theorem tv_triangle (p q r : X → ℝ) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  rw [← add_div,← sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun x _ => abs_sub_le (p x) (q x) (r x)) (by norm_num)

theorem tv_le_one {p q : X → ℝ} (hp : Law p) (hq : Law q) : tv p q ≤ 1 := by
  unfold tv
  have b (x : X) : |p x - q x| ≤ p x + q x := by
    rw [abs_le]
    constructor <;> linarith only [hp.nn x,hq.nn x]
  apply (div_le_div_of_nonneg_right (sum_le_sum fun x _ => b x) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [sum_add_distrib,hp.mass,hq.mass]
  norm_num

end
end FourierDim.Info
