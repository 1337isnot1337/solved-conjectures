import Conjectures.MooreRootsEntry
import Conjectures.MooreRootsBound

/-! Rescaling the walk polynomial by the square root of the branching
degree. The error is measured in units of t^(k-1). -/

namespace MooreGap.Roots
open Finset
noncomputable section

variable {k : ℕ} {t a r : ℝ}

def value (k : ℕ) (t x : ℝ) := t*p k x + p (k-1) x

theorem normalized (hk : 1 ≤ k) (pos : 0 < t) (a : ℝ) :
    F (t^2) k a = t^(k-1) * value k t (a/t) := by
  have e (j : ℕ) : P (t^2) j a = t^j * p j (a/t) := by
    have h := scale t (a/t) j
    rwa [mul_div_cancel₀ _ pos.ne'] at h
  have pow : t^k = t^(k-1)*t := by rw [← pow_succ,Nat.sub_add_cancel hk]
  rw [F,e,e,pow,value]
  ring

theorem scaled_bound (hk : 1 ≤ k) (pos : 0 < t) (small : |F (t^2) k a| ≤ r) :
    |value k t (a/t)| ≤ r / t^(k-1) := by
  rw [normalized hk pos,abs_mul,abs_of_pos (pow_pos pos _),mul_comm] at small
  exact (le_div_iff₀ (by positivity)).mpr small

theorem error_bound (hk : 2 ≤ k) (pos : 0 < t) (tiny : r ≤ t^(k-2)) :
    r / t^(k-1) ≤ 1/t := by
  rw [div_le_div_iff₀ (by positivity) pos,one_mul]
  exact (mul_le_mul_of_nonneg_right tiny pos.le).trans_eq
    (by rw [← pow_succ,show k-2+1 = k-1 by omega])

theorem simple_bound (i : Fin k) : 1 ≤ |slope k (alpha i) (alpha i)| := by
  have w : weight i ≤ 1 := by
    rw [← mass (Nat.zero_lt_of_lt i.isLt)]
    exact single_le_sum (f:=weight) (fun j _ => (weight_pos j).le) (mem_univ i)
  have eq : |slope k (alpha i) (alpha i)| * weight i = 1 := by
    nth_rw 1 [← abs_of_pos (weight_pos i)]
    rw [← abs_mul,derivative_weight]
    simp [prev]
  exact eq.symm.trans_le (mul_le_of_le_one_right (abs_nonneg _) w)

theorem first_order (i : Fin k) (t x : ℝ) :
    value k t x = (t*(x-alpha i))*slope k (alpha i) x + p (k-1) x := by
  have h := delta k (alpha i) x
  rw [root] at h
  unfold value
  linear_combination -t*h

end
end MooreGap.Roots
