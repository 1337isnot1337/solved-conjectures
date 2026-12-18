import Conjectures.OddEquationJumps
import Conjectures.OddEquationLaw

namespace OddEquation
open Finset
noncomputable section

/-- A step function encoded by finitely many rational jumps. The integral
is the sum of the jump heights times the lengths of their right tails. -/
structure Steps where
  J : Type
  finite : Fintype J
  z : J → ℝ
  h : J → ℝ
  unit : InUnit z
  endpoints : RationalVec z
  heights : RationalVec h
  mean : ∑ u, h u * (1-z u) = 0
  norm : ∑ u, |h u| ≤ 1

attribute [instance] Steps.finite

namespace Steps
variable (H : Steps)

def atReal (x : ℝ) := ∑ u, H.h u * if H.z u < x then (1:ℝ) else 0

def sample (n : ℕ) (j : Fin n) := H.atReal (((j.val:ℝ)+1)/n)

theorem bounded (x : ℝ) : |H.atReal x| ≤ ∑ u, |H.h u| := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun u _ => by split <;> simp

theorem abs_sample {n : ℕ} (j : Fin n) : |H.sample n j| ≤ 1 :=
  (H.bounded _).trans H.norm

theorem sample_eq (n : ℕ) : H.sample n = eval H.z H.h n := by
  funext j
  refine sum_congr rfl fun u _ => ?_
  have h : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have ha : H.z u < (↑j.val + 1) / ↑n ↔ ¬j.val < grid n (H.z u) := by
    rw [lt_div_iff₀ h,not_lt]
    have hl := grid_bounds (H.unit u).1 n
    constructor
    · intro hv
      have hh : (grid n (H.z u):ℝ) < ↑(j.val+1) := by push_cast;exact hl.1.trans_lt hv
      exact Nat.le_of_lt_succ (by exact_mod_cast hh)
    · intro hv
      exact hl.2.trans_le (by gcongr)
  simp only [after,ha,ite_not]

theorem sum_bound (n : ℕ) : |∑ j, H.sample n j| ≤ 1 := by
  rw [H.sample_eq]
  simp only [eval]
  rw [sum_comm]
  simp_rw [← mul_sum,after_count (grid_le (H.unit _).1 (H.unit _).2 n)]
  have he : (∑ u, H.h u * ((n:ℝ)-↑(grid n (H.z u)))) =
      ∑ u, H.h u * (H.z u*n - ↑(grid n (H.z u))) := by
    rw [← sub_eq_zero,← sum_sub_distrib]
    convert congrArg (· * (n:ℝ)) H.mean using 1
    · rw [sum_mul];exact sum_congr rfl fun i _ => by ring
    · simp
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans H.norm)
  intro u _
  have h := grid_bounds (H.unit u).1 n
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h.1)]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)

end Steps

end
end OddEquation
