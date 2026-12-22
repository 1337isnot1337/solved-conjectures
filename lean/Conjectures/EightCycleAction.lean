import Conjectures.EightCycleStack
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {I J F S U V : Type*} {m n k q D B r t : ℕ}


variable [Field F] [Fintype J]

/-- Right multiplication, with matrices represented by functions of a pair. -/
def act (X : Board I J F) (M : Board J S F) : Board I S F :=
  fun p => ∑ j, X (p.1,j) * M (j,p.2)

theorem same_act (X Y : Board I J F) (M : Board J S F) (i : I) (s : S)
    (h : ∀ j, X (i,j) = Y (i,j)) : act X M (i,s) = act Y M (i,s) := by
  unfold act
  exact sum_congr rfl fun j _ => by rw [show X ((i,s).1,j) = Y ((i,s).1,j) from h j]

theorem act_diff (X Y : Board I J F) (M : Board J S F) (i : I) (j : J) (s : S)
    (h : ∀ k, k ≠ j → X (i,k) = Y (i,k)) :
    act X M (i,s) - act Y M (i,s) = (X (i,j) - Y (i,j)) * M (j,s) := by
  unfold act
  rw [← sum_sub_distrib,sum_eq_single j]
  · exact (sub_mul _ _ _).symm
  · intro k _ hk
    change X (i,k) * M (k,s) - Y (i,k) * M (k,s) = 0
    rw [h k hk,sub_self]
  · simp

theorem act_stack (X : Board I J F) (M : Board J S F) (u : J → F) (i : I) (s : S) :
    act (stack u X) M (some i,s) = act X M (i,s) := rfl

theorem act_scale (X : Board I J F) (M : Board J S F) (t : F) :
    act (t • X) M = t • act X M := by
  ext p
  simp only [act,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem act_sub (X Y : Board I J F) (M : Board J S F) :
    act (X-Y) M = act X M - act Y M := by
  ext p
  simp only [act,Pi.sub_apply,sub_mul,sum_sub_distrib]

end
end EightCycle.Copies
