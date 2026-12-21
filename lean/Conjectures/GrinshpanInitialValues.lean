import Conjectures.GrinshpanStep

namespace Grinshpan.Root
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

variable {c : PowerSeries ℂ} {r : ℕ}
variable {A : ℂ} {e : PowerSeries ℂ} {u : ℕ → ℂ}

theorem Hyp.one (h : Hyp c e A) : coeff 1 c = A := by
  have h0 : constantCoeff c = 1 := by rw [← coeff_zero_eq_constantCoeff,h.first]
  have ht := congrArg (coeff 1) h.recip
  rw [add_mul,sub_mul,one_mul,mul_assoc (C A),mul_assoc (X^2),
    map_add,map_sub,coeff_C_mul,coeff_X_pow_mul'] at ht
  simpa [coeff_one_mul,h0,sub_eq_zero] using ht

theorem start (h : Hyp c e A) (hu : Normal c r u) :
    u 0 = 1 ∧ u 1 = A := by
  have h0 : constantCoeff c = 1 := by rw [← coeff_zero_eq_constantCoeff,h.first]
  constructor
  · have ht := hu 0
    simpa [coeff_zero_eq_constantCoeff,h0,binomial] using ht.symm
  have ht := hu 1
  rw [coeff_one_pow,h.one,h0,one_pow,mul_one,binomial, Nat.choose_one_right,
    Complex.real_smul] at ht
  push_cast at ht
  exact mul_left_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero r)) ht.symm

end
end Grinshpan.Root
