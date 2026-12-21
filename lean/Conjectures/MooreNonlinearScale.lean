import Conjectures.MooreNonlinearLarge
import Conjectures.MooreNonlinearSmall

/-! Let b be the eighth root of log z. Split at degree b⁴, using
the resultant at or below the cutoff and the discriminant above. -/

namespace MooreGap.Nonlinear
open Finset Real Polynomial

variable {b z D q : ℝ}

theorem tiny_log (hb : 16 ≤ b) : log (16*b) ≤ b^4 := by
  have one : 1 ≤ b := by linarith
  apply (log_le_sub_one_of_pos (by positivity : 0 < 16*b)).trans
  exact (show 16*b-1 ≤ b^2 by nlinarith).trans (pow_le_pow_right₀ one (by decide : 2 ≤ 4))

theorem small_bound (hb : 16 ≤ b) (hd : 0 < D) (hz : log z = b^8) (cut : D ≤ b^4)
    (resultant : |q| * log z ≤ D * log (D * (16*b))) :
    |q| * b^2 ≤ 2*D := by
  have one : 1 ≤ b := by linarith
  have log_bound : log (D*(16*b)) ≤ 2*b^6 := by
    rw [log_mul hd.ne' (by positivity)]
    linarith only [log_le_sub_one_of_pos hd,cut,tiny_log hb,
      pow_le_pow_right₀ one (by decide : 4 ≤ 6)]
  apply le_of_mul_le_mul_right _ (show 0 < b^6 by positivity)
  calc
    _ = |q| * log z := by rw [hz]; ring
    _ ≤ D * log (D * (16*b)) := resultant
    _ ≤ D * (2*b^6) := mul_le_mul_of_nonneg_left log_bound hd.le
    _ = _ := by ring

theorem large_bound (hb : 16 ≤ b) (hd : 0 < D) (hz : log z = b^8) (cut : b^4 ≤ D)
    (discr : q^2 * log z ≤ D^2 * log (16*b) + D * log z) :
    |q| * b^2 ≤ 2*D := by
  have goal : (|q| * b^2)^2 ≤ (2*D)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < b^4 by positivity)
    rw [mul_pow,sq_abs]
    rw [hz] at discr
    have a := mul_le_mul_of_nonneg_left (tiny_log hb) (sq_nonneg D)
    have c := mul_le_mul_of_nonneg_left cut (show 0 ≤ D*b^4 by positivity)
    linarith only [discr,a,c, show 0 ≤ D^2*b^4 by positivity]
  nlinarith only [goal,hd]

theorem Geometry.bound {S : Finset ℝ} {p : ℤ[X]} (h : Geometry S z b) (hb : 16 ≤ b)
    (hz : log z = b^8) (r : Factor.Record p S) (size : 2 ≤ S.card) :
    |imbalance S| * b^2 ≤ 2*S.card := by
  have hd : 0 < (S.card:ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  by_cases ne : imbalance S = 0
  · rw [ne,abs_zero,zero_mul]
    positivity
  rcases le_total (S.card:ℝ) (b^4) with cut|cut
  · exact small_bound hb hd hz cut (h.resultant r size ne)
  exact large_bound hb hd hz cut (h.discriminant r.valid)

end MooreGap.Nonlinear
