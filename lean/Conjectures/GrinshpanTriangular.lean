import Conjectures.GrinshpanInitial

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {R : Type} [CommRing R]
  {P p j k l m n a b : ℕ} {f g u v : PowerSeries R}

theorem get_initial (hf : constantCoeff f = 0) (h1 : coeff 1 f = 1)
    (he : ∀ i ≤ P, coeff i (initial f u P) = coeff i (initial f v P)) :
    initial f u P = initial f v P := by
  have h (n : ℕ) (hn : n ≤ P) : coeff n u = coeff n v := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have ht := he n hn
      rw [initial_low hf hn,initial_low hf hn,initial_coeff,initial_coeff,sum_range_succ,
        sum_range_succ,power_diag hf,h1,one_pow,mul_one,mul_one] at ht
      have hi : (∑ i ∈ range n, coeff i u * coeff n (f^i)) =
          ∑ i ∈ range n, coeff i v * coeff n (f^i) := by
        refine sum_congr rfl fun i hi => ?_
        rw [ih i (mem_range.mp hi) ((mem_range.mp hi).le.trans hn)]
      rw [hi] at ht
      exact add_left_cancel ht
  unfold initial
  refine sum_congr rfl fun i hi => ?_
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem initial_eval (f g b : PowerSeries R) (P : ℕ) :
    initial f (initial g b P) P =
      ∑ k ∈ range (P+1), C (coeff k b) * initial f (g^k) P := by
  simp only [initial,map_sum,coeff_C_mul,map_mul,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_assoc]

theorem initial_remainder (f g : PowerSeries R) (P k : ℕ) :
    initial f (g^k) P = X^k + (-1 : PowerSeries R)^(P-k) * remainder f g P k := by
  rw [remainder,← mul_assoc,← pow_add,← two_mul,pow_mul]
  simp

end
end Grinshpan
