import Conjectures.CostelloParseval

namespace Costello
open Finset
noncomputable section

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

def linear (a : I → ℤ) (x : I → ZMod q) := ∑ i, (a i:ZMod q) * x i

def form (a : I → ℤ) (f : I → ZMod q → ℝ) :=
  (∑ x : I → ZMod q, if linear a x = 0 then ∏ i, f i (x i) else 0) * q /
    (q:ℝ)^Fintype.card I

def mono (a : I → ℤ) (f : ZMod q → ℝ) := form a (fun _ => f)

theorem form_hat (a : I → ℤ) (f : I → ZMod q → ℝ) :
    (form a f:ℂ) = ∑ t, ∏ i, hat (f i) ((a i:ZMod q)*t) := by
  have h (x : I → ZMod q) :
      ∑ t : ZMod q, ∏ i, ((f i (x i):ℂ)*chi (-((a i:ZMod q)*t)) (x i)) =
        (if linear a x = 0 then ∏ i, (f i (x i):ℂ) else 0)*q := by
    have ht (t : ZMod q) : ∏ i, chi (-((a i:ZMod q)*t)) (x i) = chi (-linear a x) t := by
      rw [linear,← sum_neg_distrib,chi_sum]
      exact prod_congr rfl fun i _ => by rw [chi,chi];ring_nf
    simp_rw [prod_mul_distrib,ht]
    rw [← mul_sum,sum_chi]
    simp only [neg_eq_zero,mul_ite,ite_mul,mul_zero,zero_mul]
  simp only [hat,mean,prod_div_distrib,prod_const,card_univ,Fintype.prod_sum,← sum_div]
  rw [sum_comm]
  simp_rw [h]
  unfold form
  push_cast
  rw [sum_mul]
  simp only [apply_ite Complex.ofReal,Complex.ofReal_prod,Complex.ofReal_zero]

theorem mono_hat (a : I → ℤ) (f : ZMod q → ℝ) :
    (mono a f:ℂ) = ∑ t, ∏ i, hat f ((a i:ZMod q)*t) := form_hat _ _

end
end Costello
