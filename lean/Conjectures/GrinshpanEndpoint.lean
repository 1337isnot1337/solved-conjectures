import Conjectures.GrinshpanTrajectory
import Conjectures.GrinshpanSquares
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}

variable {R : ℝ → ℕ → ℂ} {T : ℝ → ℕ → ℝ} {x : ℝ}

open PowerSeries

def Represents (f : PowerSeries ℂ) (F : PowerSeries ℝ) (m : ℕ) :=
  ∃ a R T, Trajectory a m R T ∧
    (∀ j, coeff j F = a.h j) ∧ (∀ j, coeff j f = (a.h j : ℂ) * R 0 j)

variable {f : PowerSeries ℂ} {F : PowerSeries ℝ}

/-- Integrate (11) up to the endpoint to obtain (12). -/
theorem squares (h : Represents f F m) : Squares f F m := by
  obtain ⟨a,R,T,ht,hF,hf⟩ := h
  refine ⟨R 0,fun j => by rw [hF]; exact (a.hp j).le,fun j => by rw [hF]; exact hf j,?_⟩
  rw [← Finset.Nat.sum_antidiagonal_swap,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  convert nonnegative ht using 1
  apply sum_congr rfl
  intro j hj
  dsimp only [Prod.swap,deficit]
  rw [hF,ht.terminal j (Nat.le_of_lt_succ (mem_range.mp hj))]
  ring

theorem equal_parameters (hd : ∀ j ≤ m, a.d j = a.e j)
    (hv : ∀ j ≤ m, ‖v j‖ ≤ 1) : Payment a r z v (fun _ => 0) m := by
  have hp (j : ℕ) (hj : j ≤ m) : 0 ≤ income a r z v j := by
    have hq : 0 ≤ a.q j := by
      cases j with
      | zero => exact a.q0.ge
      | succ j => exact (a.qp j).le
    apply mul_nonneg (a.wp _).le
    apply add_nonneg _ (div_nonneg (sq_nonneg _) hq)
    unfold deficit
    nlinarith [hv j hj,norm_nonneg (v j)]
  refine ⟨fun j hj => ⟨le_rfl,hp j hj⟩,fun j hj => ?_⟩
  simp only [debit,hd j hj.le,div_self (a.ep j).ne',sub_self,mul_zero,zero_mul]
  linarith [hp j hj.le,hp (j+1) hj]

end
end Grinshpan.Flow
