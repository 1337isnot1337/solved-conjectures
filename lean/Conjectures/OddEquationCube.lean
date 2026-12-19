import Conjectures.OddEquationCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum

/-! An alternating sum over the Boolean cube annihilates all lower moments. -/
namespace OddEquation
open Finset
noncomputable section

abbrev Arm (k : ℕ) := Fin k → Bool

def bit (b : Bool) : ℝ := if b then 1 else -1

theorem abs_bit (b : Bool) : |bit b| = 1 := by cases b <;> simp [bit]
@[simp] theorem bit_false : bit false = -1 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl
@[simp] theorem bit_not (b : Bool) : bit (!b) = -bit b := by cases b <;> simp

variable {k d : ℕ}

def node (x : Arm k) := ∑ i, bit (x i)
def alt (x : Arm k) := ∏ i, -bit (x i)
def reflect (k : ℕ) : Arm k ≃ Arm k where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by ext; simp
  right_inv x := by ext; simp

@[simp] theorem node_reflect (x : Arm k) : node (reflect k x) = -node x := by
  simp [node,reflect,sum_neg_distrib]

theorem alt_reflect (hk : Odd k) (x : Arm k) : alt (reflect k x) = -alt x := by
  have hh : alt x = (-1:ℝ)^k * ∏ i, bit (x i) := by
    unfold alt
    simp_rw [← neg_one_mul (bit _)]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [hh,hk.neg_one_pow]
  simp [reflect,alt]

@[simp] theorem abs_alt (x : Arm k) : |alt x| = 1 := by
  simp [alt,Finset.abs_prod,abs_bit]

theorem abscissa (b : Bool) (x : Arm k) :
    node (Fin.consEquiv (fun _ : Fin (k+1) => Bool) (b,x)) = bit b + node x := by
  unfold node
  rw [Fin.sum_univ_succ]
  simp [Fin.consEquiv_apply]

theorem polarity (b : Bool) (x : Arm k) :
    alt (Fin.consEquiv (fun _ : Fin (k+1) => Bool) (b,x)) = -bit b * alt x := by
  unfold alt
  rw [Fin.prod_univ_succ]
  simp [Fin.consEquiv_apply]

theorem moment_step (h : ∀ i < d, ∑ x : Arm k, alt x * (node x)^i = 0) (t : ℝ) :
    ∑ x : Arm k, alt x * (t+node x)^d = ∑ x : Arm k, alt x * node x^d := by
  simp_rw [add_comm t,add_pow,Finset.mul_sum]
  rw [sum_comm,sum_range_succ]
  have he : (∑ i ∈ range d, ∑ x : Arm k, alt x * (node x ^ i * t ^ (d-i) * d.choose i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp_rw [← mul_assoc]
    rw [← sum_mul,← sum_mul,h i (mem_range.mp hi),zero_mul,zero_mul]
  rw [he,zero_add]
  simp

theorem vanish_moment (h : d < k) : ∑ x : Arm k, alt x * node x^d = 0 := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    have hp : ∀ i < d, ∑ x : Arm k, alt x * node x^i = 0 :=
      fun i hi => ih (d:=i) (by omega)
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp,
      Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [polarity,abscissa,bit_true,bit_false,neg_neg,one_mul,
      neg_mul,sum_neg_distrib,moment_step hp]
    exact neg_add_cancel _

theorem affine_moment (hd : d < k) (a b : ℝ) :
    ∑ x : Arm k, alt x * (a+b*node x)^d = 0 := by
  simp_rw [add_comm a,add_pow,mul_pow,Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have hi' := mem_range.mp hi
  simp_rw [← mul_assoc, mul_comm (alt _) (b^i),mul_assoc (b^i) (alt _) _]
  rw [← sum_mul,← sum_mul,← mul_sum,vanish_moment (by omega),mul_zero,zero_mul,zero_mul]

end
end OddEquation
