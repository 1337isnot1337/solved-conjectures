import Conjectures.GrinshpanRecurrence
import Conjectures.GrinshpanCatalan

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

def koebe : PowerSeries ℝ := X * (mk 1) ^ 2
def positiveInverse : PowerSeries ℝ := X * cat ^ 2
def inverse : PowerSeries ℝ := -rescale (-1) positiveInverse

theorem koebe_zero : constantCoeff koebe = 0 := by simp [koebe]
theorem inverse_zero : constantCoeff inverse = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,inverse,map_neg,coeff_rescale,positiveInverse,
    coeff_zero_X_mul,mul_zero,neg_zero]

theorem inverse_coeff (j k : ℕ) :
    coeff j (inverse ^ k) = (-1:ℝ)^(k+j) * coeff j (positiveInverse ^ k) := by
  rw [inverse,neg_pow,← map_pow]
  have h : (-1:PowerSeries ℝ)^k = C ((-1:ℝ)^k) := by rw [map_pow,map_neg,map_one]
  rw [h,coeff_C_mul,coeff_rescale,pow_add,mul_assoc]

theorem twist (j : ℕ) : twisted inverse j = coeff j positiveInverse := by
  rw [twisted,inverse,map_neg,coeff_rescale,pow_succ]
  rw [mul_neg_one,neg_mul_neg,← mul_assoc,← pow_add,← two_mul,pow_mul]
  simp

def unrolled (n j : ℕ) : ℝ :=
  ((n+j-1).factorial : ℝ) / (((2*j-1).factorial:ℝ) * ((n-j).factorial:ℝ))

theorem koebe_power (hj : 0 < j) (hn : j ≤ n) :
    coeff n (koebe ^ j) = unrolled n j := by
  rw [koebe,mul_pow,coeff_X_pow_mul',ite_eq_left hn,← pow_mul,
    show 2*j=2*j-1+1 by omega,mk_one_pow_eq_mk_choose_add,coeff_mk]
  have h := Nat.choose_mul_factorial_mul_factorial (show 2*j-1 ≤ 2*j-1+(n-j) by omega)
  rw [show 2*j-1+(n-j)-(2*j-1) = n-j by omega] at h
  rw [unrolled,eq_div_iff (mul_pos (factorial_pos (2*j-1)) (factorial_pos (n-j))).ne',← mul_assoc,show n+j-1=2*j-1+(n-j) by omega]
  exact_mod_cast h

theorem koebe_one : coeff 1 koebe = 1 := by
  simp [koebe]

def reflected (j k : ℕ) : ℝ :=
  (2*k:ℝ) * ((2*j-1).factorial:ℝ) / (((j-k).factorial:ℝ) * ((j+k).factorial:ℝ))

theorem reflected_power (hk : 0 < k) (hj : k ≤ j) :
    coeff j (positiveInverse ^ k) = reflected j k := by
  rw [positiveInverse,mul_pow,coeff_X_pow_mul',ite_eq_left hj,← pow_mul,
    catalan_power _ _ (by omega),ballot,reflected,
    show 2*(j-k)+2*k-1=2*j-1 by omega,show j-k+2*k=j+k by omega]
  push_cast
  rfl

end
end Grinshpan
