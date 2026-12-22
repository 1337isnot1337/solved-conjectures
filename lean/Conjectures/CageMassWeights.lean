import Conjectures.CageMassBasic
import Mathlib.Analysis.Real.Pi.Bounds

/-! The total mass test uses only the first 256 path moments.
The remaining geometric tail is negligible. -/

namespace MooreGap.Cage.Mass
open Finset Roots Real
noncomputable section

def term (t : ℝ) (j : ℕ) : ℝ := if Even j then t^j else 0
def total (t : ℝ) (m : ℕ) (i : Fin 256) := w i *
  ∑ j ∈ range m, p j (alpha i) * term t j

theorem p_abs {x : ℝ} (hx : |x| ≤ 2) (j : ℕ) :
    |p j x| ≤ (j:ℝ)+1 := by
  induction j with
  | zero => simp [p_zero]
  | succ n ih =>
    have a : |p (n+1) x - (x/2)*p n x| ≤ 1 := by
      have b := mul_nonneg (show 0 ≤ 4-x^2 by nlinarith [sq_abs x,abs_nonneg x])
        (sq_nonneg (p n x))
      exact abs_le.mpr (by constructor <;> nlinarith only [invariant x n,b])
    have b := abs_add_le (p (n+1) x - x/2*p n x) (x/2*p n x)
    rw [sub_add_cancel,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
    rw [Nat.cast_succ]
    linarith only [ih,a,b,mul_le_mul_of_nonneg_right hx (abs_nonneg (p n x))]

theorem w_mul (i : Fin 256) (j : ℕ) : |w i * p j (alpha i)| ≤ 2 := by
  have e : w i = 2 * sin (theta i)^2 := by
    rw [w,weight]
    norm_num; ring
  rw [e,show 2*sin (theta i)^2*p j (alpha i) =
      2*sin (theta i)*(p j (2*cos (theta i))*sin (theta i)) by rw [alpha];ring,
    p_trig,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
    (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _))

theorem first (t : ℝ) : ∑ i, total t 256 i = 257 := by
  simp only [total,w,mul_sum]
  rw [sum_comm]
  have e (j : ℕ) (hj : j ∈ range 256) :
      ∑ i : Fin 256, 257*weight i*(p j (alpha i)*term t j) =
        257*(if j = 0 then 1 else 0)*term t j := by
    rw [← moment (mem_range.mp hj),mul_sum,sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl e]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by decide))]
  · simp [term]
  · intro j _ hj
    rw [ite_eq_right hj,mul_zero,zero_mul]

end
end MooreGap.Cage.Mass
