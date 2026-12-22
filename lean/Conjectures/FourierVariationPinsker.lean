import Conjectures.FourierVariationBasic

/-! A finite Pinsker bound, with constant one, via square roots of
probabilities. Absolute continuity is needed for the real-valued KL. -/

namespace FourierDim.Info
open Finset Real
noncomputable section

private theorem log_square {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a^2 - a*b) ≤ a^2 * log (a^2 / b^2) := by
  have id : log (a^2 / b^2) = -2 * log (b/a) := by
    rw [← div_pow,log_pow,log_div ha.ne' hb.ne',log_div hb.ne' ha.ne']
    push_cast
    ring
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) (sq_nonneg a)
  have e : a^2 * (b/a - 1) = a*b - a^2 := by
    rw [mul_sub,sq,mul_assoc,mul_div_cancel₀ _ ha.ne',mul_one]
  rw [e] at h
  rw [id]
  linarith only [h]

private theorem sqrt_cost {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x → 0 < y) :
    (√x - √y)^2 ≤ x * log (x/y) + (y-x) := by
  rcases hx.eq_or_lt with e|pos
  · simp [← e,sq_sqrt hy]
  have b := log_square (sqrt_pos.mpr pos) (sqrt_pos.mpr (h pos))
  rw [sq_sqrt hx,sq_sqrt hy] at b
  nlinarith only [b,sq_sqrt hx,sq_sqrt hy]

private theorem square_test (a b z : ℝ) :
    z * |a^2 - b^2| ≤ (a-b)^2 + z^2/2 * (a^2+b^2) := by
  rcases le_total 0 (a^2-b^2) with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [sq_nonneg ((a-b)-z/2*(a+b)),sq_nonneg (z/2*(a-b))]
  · rw [abs_of_nonpos h]
    nlinarith only [sq_nonneg ((a-b)+z/2*(a+b)),sq_nonneg (z/2*(a-b))]

theorem pinsker {X : Type} [Fintype X] {p q : X → ℝ} (hp : Law p) (hq : Law q)
    (h : AC p q) : (tv p q)^2 ≤ KL p q := by
  have cost (x : X) : tv p q * |p x-q x| ≤
      p x * log (p x/q x) + (q x-p x) + (tv p q)^2/2 * (p x+q x) := by
    have b := square_test (√(p x)) (√(q x)) (tv p q)
    rw [sq_sqrt (hp.nn x),sq_sqrt (hq.nn x)] at b
    exact b.trans (add_le_add_left (sqrt_cost (hp.nn x) (hq.nn x) (h x)) _)
  have s := sum_le_sum (s:=univ) fun x _ => cost x
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,sum_add_distrib,hp.mass,hq.mass] at s
  unfold tv KL
  unfold tv at s
  nlinarith only [s]

end
end FourierDim.Info
