import Conjectures.GrinshpanRows

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {R : Type} [CommRing R]
  {P p j k l m n a b : ℕ} {f g u v : PowerSeries R}

/-- Coefficients of the logarithmic derivative, determined recursively so
that the argument works over a commutative ring without dividing by p. -/
def factors (r : ℕ → PowerSeries R) (p : ℕ) : PowerSeries R :=
  C (p:R) * r p - ∑ i ∈ range p, if _h : i < p then factors r i * r (p-i) else 0
termination_by p

theorem factors_zero (r : ℕ → PowerSeries R) : factors r 0 = 0 := by
  rw [factors]
  simp

theorem factorization (r : ℕ → PowerSeries R) (h : r 0 = 1) (p : ℕ) :
    C (p:R) * r p = ∑ i ∈ range (p+1), factors r i * r (p-i) := by
  rw [sum_range_succ,Nat.sub_self,h,mul_one]
  have he : factors r p =
      C (p:R) * r p - ∑ i ∈ range p, factors r i * r (p-i) := by
    conv_lhs => rw [factors]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    exact dite_eq_left (mem_range.mp hi)
  rw [he,add_sub_cancel]

end
end Grinshpan
