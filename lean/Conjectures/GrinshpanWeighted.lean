import Conjectures.GrinshpanPrefix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Grinshpan.Root
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

variable {c : PowerSeries ℂ} {r : ℕ}

def mass (r : ℕ) (S : Finset (ℕ × ℕ)) := ∑ ij ∈ S, B r ij.2
def energy (r : ℕ) (c : PowerSeries ℂ) (S : Finset (ℕ × ℕ)) :=
  ∑ ij ∈ S, ‖coeff ij.1 c‖ ^ 2 * B r ij.2

theorem mass_eq (r n : ℕ) : mass r (antidiagonal n) = B (r+1) n := by
  simp [mass,B,L_succ,coeff_mul]

theorem energy_le (h : Prefix c) (hr : 1 ≤ r) (n : ℕ) :
    energy r c (antidiagonal n) ≤ B (r+1) n := by
  simpa [energy,B,coeff_mul,sqCoeff] using weighted h hr n

theorem mass_nn (r : ℕ) (S : Finset (ℕ × ℕ)) : 0 ≤ mass r S :=
  sum_nonneg fun _ _ => L_nn r _

theorem weighted_sq (c : PowerSeries ℂ) (hf : Major f (L r)) (S : Finset (ℕ × ℕ)) :
    ‖∑ ij ∈ S, coeff ij.1 c * coeff ij.2 f‖ ^ 2 ≤ energy r c S * mass r S := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (L_nn r _)
  · exact fun _ _ => L_nn r _
  intro ij _
  rw [norm_mul,mul_pow,mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf _) 2) (sq_nonneg _)

theorem extend (h : Prefix c) (hr : 1 ≤ r) (hf : Major f (L r)) :
    Major (c * f) (L (r+1)) := by
  intro n
  rw [coeff_mul]
  have hs := weighted_sq c hf (antidiagonal n)
  rw [mass_eq] at hs
  have hn := positive (by omega : 0 < r+1) n
  have hu := hs.trans (mul_le_mul_of_nonneg_right (energy_le h hr n) hn.le)
  change _ ≤ B (r+1) n
  nlinarith

theorem powers (h : Prefix c) (hc : Major (c^2) kernel) (hr : 2 ≤ r) :
    Major (c^r) (L r) := by
  induction r,hr using Nat.le_induction with
  | base => exact hc
  | succ r hr ih =>
    rw [pow_succ']
    exact extend h (by omega) ih

end
end Grinshpan.Root
