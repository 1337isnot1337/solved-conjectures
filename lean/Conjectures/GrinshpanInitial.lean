import Conjectures.GrinshpanCore

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {R : Type} [CommRing R]
  {P p j k l m n a b : ℕ} {f g u v : PowerSeries R}

theorem power_zero (hf : constantCoeff f = 0) (hn : n < k) :
    coeff n (f ^ k) = 0 := by
  obtain ⟨v,rfl⟩ := X_dvd_iff.mpr hf
  rw [mul_pow,coeff_X_pow_mul',ite_eq_right (not_le_of_gt hn)]

theorem power_diag (hf : constantCoeff f = 0) (k : ℕ) :
    coeff k (f ^ k) = coeff 1 f ^ k := by
  obtain ⟨v,rfl⟩ := X_dvd_iff.mpr hf
  rw [mul_pow,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply,map_pow]
  have hx : coeff 1 (X*v) = constantCoeff v := by
    simp
  rw [hx]

/-- Evaluate the Taylor polynomial through degree P of g at f. -/
def initial (f g : PowerSeries R) (P : ℕ) :=
  ∑ i ∈ range (P+1), C (coeff i g) * f ^ i

theorem initial_next (f g : PowerSeries R) (P : ℕ) :
    initial f g (P+1) = initial f g P + C (coeff (P+1) g) * f ^ (P+1) :=
  sum_range_succ _ _

theorem initial_vanish (hg : constantCoeff g = 0) (hn : n < k) :
    initial f (g^k) n = 0 := by
  exact sum_eq_zero fun i hi => by
    rw [power_zero hg (show i < k by have := mem_range.mp hi; omega),map_zero,zero_mul]

theorem initial_low (hf : constantCoeff f = 0) (hn : n ≤ P) (g : PowerSeries R) :
    coeff n (initial f g P) = coeff n (initial f g n) := by
  induction P,hn using Nat.le_induction with
  | base => rfl
  | succ P hp ih =>
    rw [initial_next,map_add,coeff_C_mul,power_zero hf (by omega),mul_zero,add_zero,ih]

theorem initial_coeff (f g : PowerSeries R) (P n : ℕ) :
    coeff n (initial f g P) = ∑ i ∈ range (P+1), coeff i g * coeff n (f^i) := by
  simp only [initial,map_sum,coeff_C_mul]

def remainder (f g : PowerSeries R) (P k : ℕ) :=
  (-1 : PowerSeries R)^(P-k) * (initial f (g^k) P - X^k)

end
end Grinshpan
