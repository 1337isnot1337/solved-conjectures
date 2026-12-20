import Conjectures.UlamOddLossDefs

namespace Ulam.Odd.Low
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {d n m : ℕ} {A B : System (Fin n)} {W C : Finset (Fin n)} {t : ℝ}

theorem retain_half (size : A.card = m) {D u : ℝ} (pu : 0 < u)
    (small : 2*W.card*D ≤ u)
    (b : ∀ x, (degree A x:ℝ)*u ≤ m*D) :
    m ≤ 2*(Duo.avoid A W).card := by
  have g := sum_le_sum (s:=W) fun x _ => b x
  rw [← sum_mul,sum_const,nsmul_eq_mul,← Nat.cast_sum] at g
  have half : 2*(∑ x ∈ W, degree A x) ≤ m := by
    suffices (2:ℝ)*(↑(∑ x ∈ W, degree A x):ℝ) ≤ m by exact_mod_cast this
    apply le_of_mul_le_mul_right _ pu
    linarith only [g,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg m)]
  have l := Duo.avoid_loss A W
  omega

end
end Ulam.Odd.Low
