import Conjectures.ABSSFlowLocal
import Conjectures.ABSSProbIndep

/-! An ordered pair event meets two rows and two columns of the event index set. -/

namespace ABSS.Flow
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {cost : V × V → ℝ}

def touching (x : V) := univ.filter fun e : V × V => e.1 = x ∨ e.2 = x

def near (e : V × V) := touching e.1 ∪ touching e.2

@[simp] theorem mem_touching {x : V} {e : V × V} :
    e ∈ touching x ↔ e.1 = x ∨ e.2 = x := by
  simp [touching]

theorem separate {e f : V × V} (h : f ∉ near e) :
    f.1 ∉ ({e.1,e.2} : Finset V) ∧ f.2 ∉ ({e.1,e.2} : Finset V) := by
  simp only [near,mem_union,mem_touching,mem_insert,mem_singleton] at *
  tauto

private theorem through (nn : ∀ e, 0 ≤ cost e)
    (sym : ∀ x y, cost (x,y) = cost (y,x)) (x : V) :
    ∑ e ∈ touching x, cost e ≤ 2 * ∑ y, cost (x,y) := by
  have h (e : V × V) : (if e.1 = x ∨ e.2 = x then cost e else 0) ≤
      (if e.1 = x then cost e else 0) + (if e.2 = x then cost e else 0) := by
    by_cases a : e.1 = x <;> by_cases b : e.2 = x <;> simp [a,b,nn]
  rw [touching,sum_filter]
  refine (sum_le_sum (fun i _ => h i)).trans_eq ?_
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
  conv_lhs => lhs; rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true]
  rw [two_mul]
  exact congrArg _ (sum_congr rfl fun y _ => sym y x)

theorem near_budget (nn : ∀ e, 0 ≤ cost e)
    (sym : ∀ x y, cost (x,y) = cost (y,x))
    (row : ∀ x, ∑ y, cost (x,y) ≤ 1/16) (e : V × V) :
    ∑ f ∈ near e, cost f ≤ 1/4 := by
  unfold near
  have balance :
      (∑ f ∈ touching e.1 ∪ touching e.2, cost f) +
      (∑ f ∈ touching e.1 ∩ touching e.2, cost f) =
        (∑ f ∈ touching e.1, cost f) + ∑ f ∈ touching e.2, cost f := sum_union_inter
  have h : 0 ≤ ∑ f ∈ touching e.1 ∩ touching e.2, cost f := sum_nonneg fun f _ => nn f
  linarith [through nn sym e.1,through nn sym e.2,row e.1,row e.2]

end
end ABSS.Flow
