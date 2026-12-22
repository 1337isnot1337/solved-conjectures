import Conjectures.MoorePriceSmall
import Conjectures.MoorePriceLarge

/-! Sum the shifted estimates without counting individual clusters.
The total quadratic coefficient is n/r² by the second moment. -/

namespace MooreGap.Price
open Finset Real Roots

variable {V : Type} [Fintype V] {r : ℝ} {f : V → ℝ}

theorem scalar (hr : 20 ≤ r) {x : ℝ} (ne : 2*x+1 ≠ 0) :
    log |2*x+1| ≤ (x^2/r^2-1)*L r - 1 + C*(1+|F (r^2) 3 x|)/r := by
  rcases le_total |x| r with left|right
  · exact small hr left ne
  exact large hr right ne

theorem total (hr : 20 ≤ r) (ne : ∀ i, 2*f i+1 ≠ 0)
    (det : 0 ≤ ∑ i, log |2*f i+1|)
    (moment : ∑ i, (f i)^2 = (Fintype.card V:ℝ)*(r^2+1)) :
    0 ≤ (Fintype.card V:ℝ)/r^2 * L r - (Fintype.card V:ℝ) +
      C*(Fintype.card V + ∑ i, |F (r^2) 3 (f i)|)/r := by
  have rp : 0 < r := by linarith
  have h := det.trans (sum_le_sum (s := univ) (fun i _ => scalar hr (ne i)))
  have divs (g : V → ℝ) (a : ℝ) : (∑ i, g i / a) = (∑ i, g i)/a := by
    simp only [div_eq_mul_inv,sum_mul]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,sum_sub_distrib,divs,
    moment,divs,← mul_sum,sum_add_distrib] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  rwa [show (Fintype.card V:ℝ)*(r^2+1)/r^2 - Fintype.card V =
      (Fintype.card V:ℝ)/r^2 by field_simp; ring] at h

theorem aggregate (hr : 20 ≤ r) (big : 2*(1+C) ≤ r)
    (ne : ∀ i, 2*f i+1 ≠ 0) (det : 0 ≤ ∑ i, log |2*f i+1|)
    (moment : ∑ i, (f i)^2 = (Fintype.card V:ℝ)*(r^2+1)) :
    (Fintype.card V:ℝ)*r ≤ 2*C*∑ i, |F (r^2) 3 (f i)| := by
  let n := (Fintype.card V:ℝ)
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have rp : 0 < r := by linarith
  have h := total hr ne det moment
  have cost : n/r^2 * L r ≤ n/r := by
    refine (mul_le_mul_of_nonneg_left (L_bounds hr).2 (by positivity : 0 ≤ n/r^2)).trans_eq ?_
    field_simp
  have bound : 0 ≤ n/r - n + C*(n + ∑ i, |F (r^2) 3 (f i)|)/r := by
    change 0 ≤ n/r^2 * L r - n + C*(n + ∑ i, |F (r^2) 3 (f i)|)/r at h
    exact h.trans (add_le_add_left (sub_le_sub cost (le_refl n)) _)
  field_simp at bound
  change n*r ≤ _
  linarith only [bound,mul_le_mul_of_nonneg_left big nn]

end MooreGap.Price
