import Conjectures.MooreRootsStep
import Mathlib.Algebra.BigOperators.Fin

/-! A finite Christoffel–Darboux identity also valid on the diagonal. -/

namespace MooreGap.Roots
open Finset
noncomputable section

theorem kernel (x y : ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), p j x*p j y =
      p n x*slope (n+1) x y - p (n+1) x*slope n x y := by
  induction n with
  | zero => simp [slope,p_zero]
  | succ n ih =>
    rw [sum_range_succ,ih,p_step,slope_step]
    ring

variable {k : ℕ}

theorem orthogonal (i j : Fin k) :
    ∑ h : Fin k, p h.val (alpha i) * p h.val (alpha j) =
      p (k-1) (alpha i) * slope k (alpha i) (alpha j) := by
  have eq := kernel (alpha i) (alpha j) (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ k by have := i.isLt; omega),root,zero_mul,sub_zero] at eq
  rw [Fin.sum_univ_eq_sum_range (fun h => p h (alpha i) * p h (alpha j))]
  exact eq

theorem slope_zero {i j : Fin k} (h : i ≠ j) : slope k (alpha i) (alpha j) = 0 := by
  have d := delta k (alpha i) (alpha j)
  rw [root,root,sub_zero] at d
  exact (mul_eq_zero.mp d.symm).resolve_left (sub_ne_zero.mpr ((alpha_injective k).ne h))

theorem reproduce (i j : Fin k) :
    ∑ h : Fin k, p h.val (alpha i) * (p h.val (alpha j)*weight j) =
      if i = j then 1 else 0 := by
  simp only [← mul_assoc,← sum_mul,orthogonal]
  by_cases eq : i = j
  · subst j
    rw [mul_assoc,derivative_weight,← sq,prev_sq,ite_eq_left rfl]
  rw [slope_zero eq,mul_zero,zero_mul,ite_eq_right eq]

end
end MooreGap.Roots
