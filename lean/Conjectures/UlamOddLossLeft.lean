import Conjectures.UlamOddLossScale

namespace Ulam.Odd.Low
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {d n m : ℕ} {A B : System (Fin n)} {W C : Finset (Fin n)} {t : ℝ}

theorem left_half (h : Limits d n t) (size : A.card = m)
    (b : ∀ x, (degree A x:ℝ)*t^(2*d) ≤ 4*(arity d:ℝ)*m*(log n)^2)
    (w : W.card ≤ arity d * Align.height n t) :
    m ≤ 2*(Duo.avoid A W).card := by
  have hp := h.pt
  have hl := h.pl
  have ww : (W.card:ℝ) ≤ arity d*(2*t*log n) :=
    (show (W.card:ℝ) ≤ arity d*(Align.height n t:ℝ) by exact_mod_cast w).trans
      (mul_le_mul_of_nonneg_left h.height_le (by positivity))
  refine retain_half (D:=4*(arity d:ℝ)*(log n)^2) size (pow_pos hp (2*d)) ?_
    (fun x => by linarith only [b x])
  have cost : (log n)^4 ≤ t :=
    (pow_le_pow_right₀ h.base (by omega : 4 ≤ 2*d+9)).trans h.growth.le
  calc
    _ ≤ 2*(arity d*(2*t*log n))*(4*arity d*(log n)^2) := by gcongr
    _ = t*(16*(arity d:ℝ)^2*(log n)^3) := by ring
    _ ≤ t*(log n*(log n)^3) := by gcongr; exact h.left
    _ = t*(log n)^4 := by ring
    _ ≤ t*t := mul_le_mul_of_nonneg_left cost hp.le
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.ge (by have := h.hd; omega)

end
end Ulam.Odd.Low
