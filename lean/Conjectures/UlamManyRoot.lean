import Conjectures.UlamPotential

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

def threshold (k : ℕ) (x : ℝ) := (x^(3*k)*log x)^(1/(3*(k:ℝ)+2))

theorem threshold_pow {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    threshold k x ^ (3*k+2) = x^(3*k)*log x := by
  have h : 0 ≤ log x := log_nonneg hx
  have x' : 0 < x := by linarith
  rw [threshold,← rpow_mul_natCast (by positivity)]
  push_cast
  rw [one_div,inv_mul_cancel₀ (by positivity),rpow_one]

theorem many_rate {x : ℝ} (hx : 1 < x) (hk : 3 ≤ k) :
    rate (k+1) x * log x = threshold k x ^ 2 := by
  have h : 0 < x := by linarith
  have hl := log_pos hx
  let t := 3*k+2
  have ht : t ≠ 0 := by unfold t; omega
  have a : rate (k+1) x ^ t = (x^2 / log x)^(3*k) := by
    simp only [rate,show k+1 ≠ 2 by omega,show k+1 ≠ 3 by omega,↓reduceIte]
    rw [← rpow_mul_natCast (by positivity)]
    have e : 3*((((k+1:ℕ):ℝ))-1)/(3*(((k+1:ℕ):ℝ))-1) * (t:ℝ) = ((3*k:ℕ):ℝ) := by
      unfold t
      push_cast
      rw [show 3*((k:ℝ)+1)-1 = 3*k+2 by ring]
      field_simp
      ring
    rw [e,rpow_natCast]
  have eq : (rate (k+1) x * log x)^t = (threshold k x ^ 2)^t := by
    rw [mul_pow,a,pow_right_comm (threshold k x),threshold_pow hx.le,
      div_pow,pow_right_comm x 2,mul_pow]
    unfold t
    rw [pow_add]
    field_simp
  have p : 0 ≤ rate (k+1) x := by
    simp only [rate,show k+1 ≠ 2 by omega,show k+1 ≠ 3 by omega,↓reduceIte]
    positivity
  exact (pow_left_inj₀ (by positivity) (by positivity) ht).mp eq

end Examples
end
end Ulam
