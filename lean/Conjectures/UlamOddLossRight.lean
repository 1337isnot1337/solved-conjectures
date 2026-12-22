import Conjectures.UlamOddLossScale

namespace Ulam.Odd.Low
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {d n m : ℕ} {A B : System (Fin n)} {W C : Finset (Fin n)} {t : ℝ}

theorem right_half (h : Limits d n t) (size : B.card = m)
    (b : ∀ x, (degree B x:ℝ) ≤ m*(log n)^(d+2)/t)
    (c : petals d n * C.card ≤ 2*arity d * Align.height n t) :
    m ≤ 2*(Duo.avoid B C).card := by
  have hp := h.pt
  have hl := h.pl
  have cc : (petals d n:ℝ)*C.card ≤ 2*arity d*(2*t*log n) :=
    (show (petals d n:ℝ)*C.card ≤ 2*arity d*(Align.height n t:ℝ) by exact_mod_cast c).trans
      (mul_le_mul_of_nonneg_left h.height_le (by positivity))
  refine retain_half size hp ?_ (fun x => (le_div_iff₀ hp).mp (b x))
  have low : (log n)^(2*d+8) ≤ (petals d n:ℝ) := Nat.le_ceil _
  apply le_of_mul_le_mul_left _ ((pow_pos hl (2*d+8)).trans_le low)
  calc
    _ = 2*((petals d n:ℝ)*C.card)*(log n)^(d+2) := by ring
    _ ≤ 2*(2*arity d*(2*t*log n))*(log n)^(d+2) := by gcongr
    _ = (8*(arity d:ℝ))*(log n)^(d+3)*t := by ring
    _ ≤ log n*(log n)^(d+3)*t := by gcongr; exact h.right
    _ = (log n)^(d+4)*t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ h.base (by omega)).trans low) hp.le

end
end Ulam.Odd.Low
