import Conjectures.GrinshpanJacobi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Adjoint equations for the transfer polynomials

For n fixed set Kⱼ(t) = kernel (n−j) j (exp t). The prime below
is d/dt, the derivative in logarithmic time. Pascal's rule gives

  K′ⱼ + K′ⱼ₊₁ = j Kⱼ − (j+1) Kⱼ₊₁.

This is the adjoint of the reciprocal-root system with driver one.
-/

namespace Grinshpan.Flow.Jacobi
open Finset Real
noncomputable section

variable {q j i n : ℕ}

private def fall (q j i : ℕ) (x : ℝ) :=
  ((q-i:ℕ):ℝ) * (-1:ℝ)^(i+1) * (q.choose i:ℝ) * ((q+2*j).choose (q-i):ℝ) *
    x^(j+i+1) * (1-x)^(q-i-1)

private def previous (q j i : ℕ) (x : ℝ) :=
  ((q+1-i:ℕ):ℝ) * (-1:ℝ)^i * (((q+1).choose i:ℝ)-q.choose i) *
    ((q+2*(j+1)).choose (q+1-i):ℝ) * x^(j+1+i) * (1-x)^(q-i)

private theorem previous_succ (q j i : ℕ) (x : ℝ) :
    previous q j (i+1) x = fall q (j+1) i x := by
  rw [previous,fall,Nat.choose_succ_succ',Nat.cast_add,add_sub_cancel_right,
    Nat.add_sub_add_right,show q-(i+1) = q-i-1 by omega,← Nat.add_assoc]

private theorem previous_sum (q j : ℕ) (x : ℝ) :
    ∑ i ∈ range (q+1), previous q j i x = ∑ i ∈ range (q+1), fall q (j+1) i x := by
  rw [sum_range_succ',sum_range_succ (fun i => fall q (j+1) i x)]
  simp only [previous_succ]
  congr 1
  simp [previous,fall]

private theorem coefficients (hi : i ≤ q) (j : ℕ) :
    ((i:ℝ)+1) * (q+1).choose (i+1) * (q+1+2*j).choose (q-i) +
      ((q+1-i:ℕ):ℝ) * (q+1).choose i * (q+1+2*j).choose (q+1-i) =
      (2*(j:ℝ)+2+i) * q.choose i * (q+2*(j+1)).choose (q-i) +
      ((q+1-i:ℕ):ℝ) * (((q+1).choose i:ℝ)-q.choose i) * (q+2*(j+1)).choose (q+1-i) := by
  have h₁ : ((q+1).choose (i+1):ℝ)*((i:ℝ)+1) =
      (q+1).choose i * ((q+1-i:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (q+1) i
  have h₂ : ((q+2*(j+1)).choose (q+1-i):ℝ) * ((q+1-i:ℕ):ℝ) =
      (q+2*(j+1)).choose (q-i) * (2*(j:ℝ)+2+i) := by
    have he := Nat.choose_succ_right_eq (q+2*(j+1)) (q-i)
    rw [show q-i+1 = q+1-i by omega,show q+2*(j+1)-(q-i) = 2*j+2+i by omega] at he
    exact_mod_cast he
  have h₃ : ((q+2*(j+1)).choose (q+1-i):ℝ) =
      (q+1+2*j).choose (q-i) + ((q+1+2*j).choose (q+1-i):ℝ) := by
    have he := Nat.choose_succ_succ' (q+1+2*j) (q-i)
    rw [show q-i+1 = q+1-i by omega,show q+1+2*j+1 = q+2*(j+1) by omega] at he
    exact_mod_cast he
  linear_combination ((q+1+2*j).choose (q-i):ℝ)*h₁ +
    (q.choose i:ℝ)*h₂ - ((q+1-i:ℕ):ℝ)*((q+1).choose i:ℝ)*h₃

private theorem adjacent_term (hi : i ≤ q) (j : ℕ) (x : ℝ) :
    ((i:ℝ)+1)*term (q+1) j (i+1) x + fall (q+1) j i x +
      ((2*(j:ℝ)+2+i)*term q (j+1) i x + previous q j i x) = 0 := by
  rw [term,fall,term,previous,Nat.add_sub_add_right,show q+1-i-1 = q-i by omega,
    show j+(i+1) = j+1+i by omega,show j+i+1 = j+1+i by omega,pow_succ (-1:ℝ)]
  linear_combination -((-1:ℝ)^i * x^(j+1+i) * (1-x)^(q-i)) * coefficients hi j

private def slope (q j : ℕ) (t : ℝ) :=
  ∑ i ∈ range (q+1), (((j:ℝ)+i)*term q j i (exp t) + fall q j i (exp t))

private theorem exp_power (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s => exp s ^ m) ((m:ℝ)*exp t ^ m) t := by
  cases m with
  | zero => simpa using hasDerivAt_const t (1:ℝ)
  | succ m =>
    convert (Real.hasDerivAt_exp t).pow (m+1) using 1
    rw [Nat.add_sub_cancel,pow_succ]
    ring

private theorem derivative (q j : ℕ) (t : ℝ) :
    HasDerivAt (fun s => kernel q j (exp s)) (slope q j t) t := by
  unfold kernel slope
  apply HasDerivAt.fun_sum
  intro i _
  have h := (exp_power (j+i) t).const_mul
    ((-1:ℝ)^i * (q.choose i:ℝ) * ((q+2*j).choose (q-i):ℝ))
  convert h.mul (((Real.hasDerivAt_exp t).const_sub 1).pow (q-i)) using 1
  · rfl
  rw [Pi.pow_apply,term,fall,Nat.cast_add,pow_succ (-1:ℝ),pow_succ (exp t)]
  ring

private theorem adjacent (q j : ℕ) (t : ℝ) :
    slope (q+1) j t + slope q (j+1) t =
      j*kernel (q+1) j (exp t)-((j:ℝ)+1)*kernel q (j+1) (exp t) := by
  have hl : slope (q+1) j t - j*kernel (q+1) j (exp t) =
      ∑ i ∈ range (q+1), (((i:ℝ)+1)*term (q+1) j (i+1) (exp t) +
        fall (q+1) j i (exp t)) := by
    rw [slope,kernel,mul_sum,← sum_sub_distrib]
    conv_lhs => simp only [add_mul,add_assoc,add_sub_cancel_left,sum_add_distrib]
    rw [← Nat.add_assoc q 1 1,sum_range_succ' (fun i => (i:ℝ)*term (q+1) j i (exp t)) (q+1),
      sum_range_succ (fun i => fall (q+1) j i (exp t)) (q+1)]
    have he : fall (q+1) j (q+1) (exp t) = 0 := by simp [fall]
    simp only [he,add_zero,Nat.cast_zero,zero_mul,Nat.cast_succ,sum_add_distrib]
  have hr : slope q (j+1) t + ((j:ℝ)+1)*kernel q (j+1) (exp t) =
      ∑ i ∈ range (q+1), ((2*(j:ℝ)+2+i)*term q (j+1) i (exp t) +
        previous q j i (exp t)) := by
    rw [slope,kernel,sum_add_distrib,sum_add_distrib,previous_sum,mul_sum,add_right_comm,
      ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_succ]
    ring
  have he := sum_eq_zero (s := range (q+1))
    (f := fun i => ((i:ℝ)+1)*term (q+1) j (i+1) (exp t) + fall (q+1) j i (exp t) +
      ((2*(j:ℝ)+2+i)*term q (j+1) i (exp t) + previous q j i (exp t)))
    fun i hi => adjacent_term (Nat.le_of_lt_succ (mem_range.mp hi)) j (exp t)
  rw [sum_add_distrib,← hl,← hr] at he
  linarith only [he]

def K (n j : ℕ) (t : ℝ) := kernel (n-j) j (exp t)
def rate (n j : ℕ) (t : ℝ) := slope (n-j) j t

theorem has (n j : ℕ) (t : ℝ) : HasDerivAt (K n j) (rate n j t) t :=
  derivative _ _ _

theorem smooth (n j : ℕ) : ContDiff ℝ 1 (K n j) := by
  unfold K kernel term
  fun_prop

theorem K_bound (n j : ℕ) {t : ℝ} (ht : t ≤ 0) : |K n j t| ≤ 1 :=
  bound ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr ht⟩ _ _

theorem K_zero (n j : ℕ) : K n j 0 = (-1:ℝ)^(n-j) := by
  rw [K,Real.exp_zero,endpoint]

theorem recurrence (hj : j < n) (t : ℝ) :
    rate n j t + rate n (j+1) t = j*K n j t - ((j:ℝ)+1)*K n (j+1) t := by
  unfold K rate
  rw [show n-j = n-(j+1)+1 by omega]
  exact adjacent _ _ _

theorem last (n : ℕ) (t : ℝ) : rate n n t = n*K n n t := by
  simp [K,rate,slope,kernel,fall]

end
end Grinshpan.Flow.Jacobi
