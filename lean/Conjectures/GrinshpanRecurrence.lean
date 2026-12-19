import Conjectures.GrinshpanTriangle

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {R : Type} [CommRing R]
  {P p j k l m n a b : ℕ} {f g u v : PowerSeries R}

def twisted (g : PowerSeries R) (i : ℕ) := (-1:R)^(i+1) * coeff i g

theorem signs (hk : k < P) (hi : j ≤ P-k) (g : PowerSeries R) :
    C (twisted g j) * (-1 : PowerSeries R)^(P-j-k) =
      (-1 : PowerSeries R)^(P-(k+1)) * C (coeff j g) := by
  rw [twisted,map_mul,map_pow,map_neg,map_one,mul_right_comm,← pow_add,
    show j+1+(P-j-k) = P-(k+1)+2 by omega,pow_add]
  simp

theorem step_diff (f : PowerSeries R) (hg : constantCoeff g = 0) (hk : k ≤ P) :
    initial f (g^(k+1)) P - X^(k+1) =
      X^k * (initial f g (P-k) - X) +
      ∑ i ∈ range (P-k+1), C (coeff i g) * f^i * (initial f (g^k) (P-i) - X^k) := by
  rw [initial_step hg hk]
  simp only [mul_sub,sum_sub_distrib]
  rw [← sum_mul]
  change _ = X^k * initial f g (P-k) - _ + (_ - initial f g (P-k) * X^k)
  rw [pow_succ X]
  ring

/-- The exact first-column reduction for the signed Taylor remainders. -/
theorem recurrence (f : PowerSeries R) (hg : constantCoeff g = 0) (hk : k < P) :
    remainder f g P (k+1) = X^k * remainder f g (P-k) 1 +
      ∑ i ∈ range (P-k+1), C (twisted g i) * f^i * remainder f g (P-i) k := by
  unfold remainder
  rw [step_diff f hg hk.le,mul_add,mul_sum,show P-k-1=P-(k+1) by omega,pow_one,pow_one]
  congr 1
  · ring
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [← mul_assoc (C (twisted g i)*f^i) ((-1:PowerSeries R)^(P-i-k)),
    mul_right_comm (C (twisted g i)) (f^i),signs hk hi']
  ring

end
end Grinshpan
