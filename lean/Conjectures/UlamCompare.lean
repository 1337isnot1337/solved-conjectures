import Conjectures.UlamRates

/-! The three-system problem has transition points n² and n^(9/4).
Each transition contributes a budget of order n^(3/2). -/

namespace Ulam
open Finset Filter
open scoped Classical
noncomputable section

open Real
variable {m n : ℝ}

theorem star_cost (pm : 0 < m) (pn : 0 < n) (small : m ≤ n^2) :
    need m (n^2) (n^(3/2:ℝ)) ≤ sqrt (m/n) := by
  have h := need_power (s:=2) (t:=3/2) (a:=1/2) pm pn
    (Or.inl ⟨by simpa using small,by norm_num⟩)
  rw [show (2:ℝ)-3/2-2*(1/2) = -(1/2) by norm_num,rpow_neg pn.le] at h
  rw [sqrt_eq_rpow,div_rpow pm.le pn.le,div_eq_mul_inv (m^(1/2:ℝ))]
  simpa using h

theorem dense_first (pm : 0 < m) (pn : 0 < n) (large : n^2 ≤ m) :
    need m (n^2) (n^(3/2:ℝ)) ≤ m^(3/2:ℝ)/n^(5/2:ℝ) := by
  have h := need_power (s:=2) (t:=3/2) (a:=3/2) pm pn
    (Or.inr ⟨by simpa using large,by norm_num⟩)
  rw [show (2:ℝ)-3/2-2*(3/2) = -(5/2) by norm_num,rpow_neg pn.le] at h
  simpa [div_eq_mul_inv] using h

theorem dense_second (pm : 0 < m) (pn : 0 < n) (small : m ≤ n^(9/4:ℝ)) :
    need m (n^(9/4:ℝ)) (n^(3/2:ℝ)) ≤ m^(1/3:ℝ) := by
  have h := need_power (s:=9/4) (t:=3/2) (a:=1/3) pm pn
    (Or.inl ⟨small,by norm_num⟩)
  rwa [show (9:ℝ)/4-3/2-9/4*(1/3) = 0 by norm_num,rpow_zero,mul_one] at h

theorem random_cost (pm : 0 < m) (pn : 0 < n) (large : n^(9/4:ℝ) ≤ m) :
    need m (n^(9/4:ℝ)) (n^(3/2:ℝ)) ≤ m*(m/n^3)^2 := by
  have h := need_power (s:=9/4) (t:=3/2) (a:=3) pm pn
    (Or.inr ⟨large,by norm_num⟩)
  rw [show (9:ℝ)/4-3/2-9/4*3 = -6 by norm_num,rpow_neg pn.le] at h
  refine h.trans_eq ?_
  norm_num
  ring

end
end Ulam
