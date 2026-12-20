import Conjectures.MooreRootsSum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Recovering a measure on the path spectrum from its first k moments
in the recurrence basis. -/

namespace MooreGap.Roots
open Finset
noncomputable section

variable {k : ℕ}

theorem dual (h l : Fin k) :
    ∑ i : Fin k, (p h.val (alpha i)*weight i)*p l.val (alpha i) =
      if h = l then 1 else 0 := by
  let A : Matrix (Fin k) (Fin k) ℝ := fun i j => p j.val (alpha i)
  let B : Matrix (Fin k) (Fin k) ℝ := fun j i => p j.val (alpha i) * weight i
  have right : A*B = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact reproduce i j
  have left : B*A = 1 := mul_eq_one_comm.mp right
  have eq := congrFun (congrFun left h) l
  rw [Matrix.mul_apply,Matrix.one_apply] at eq
  exact eq

theorem moment {h : ℕ} (hh : h < k) :
    ∑ i : Fin k, weight i * p h (alpha i) = if h = 0 then 1 else 0 := by
  have eq := dual (k:=k) ⟨0,by omega⟩ ⟨h,hh⟩
  simpa only [p_zero,one_mul,Fin.ext_iff,eq_comm (a:=(0:ℕ))] using eq

theorem reconstruct (m : Fin k → ℝ) (i : Fin k) :
    ∑ h : Fin k, (∑ j : Fin k, m j * p h.val (alpha j)) * (p h.val (alpha i) * weight i) =
      m i := by
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,reproduce]
  simp

end
end MooreGap.Roots
