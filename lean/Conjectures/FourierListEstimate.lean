import Conjectures.FourierListLog

namespace FourierDim.Hidden
open Real Finset
noncomputable section

variable {s C q p x : ℝ}

theorem Scale.term (h : Scale s C) (h0 : 1 ≤ q) (hq : s^(0.495:ℝ) ≤ q)
    (hp : 0 ≤ p) (hc : p ≤ C*s^(-0.506:ℝ)) (hx : 0 ≤ x) (hl : x ≤ 1) (hs : 0 < x → 0 < p) :
    x*log (1+s*x/q) ≤ x*s^(-0.00025:ℝ) + (1-0.0000625)*(x*log (x/p)-x+p) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [zero_mul,sub_zero,zero_add]
    exact mul_nonneg (by norm_num) hp
  have hp' := hs hx
  by_cases ht : x/p ≤ s^(0.0005:ℝ)
  · exact (mul_le_mul_of_nonneg_left (h.tiny h0 hq hp' hc hx ht) hx.le).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (adjusted_nonneg hx hp')))
  have middle : log (1+s*x/q) ≤ (1-0.0000625)*(log (x/p)-1) := by
    rcases le_total (x/p) (s^2) with z|z
    · exact h.middle h0 hq hp' hc hx (le_of_not_ge ht) z
    exact h.large h0 hp' hx hl z
  have pos := h.pos
  linarith only [mul_le_mul_of_nonneg_left middle hx.le,hp,
    show 0 ≤ x*s^(-0.00025:ℝ) by positivity]

theorem Scale.estimate (h : Scale s C) (h0 : 1 ≤ q) (hq : s^(0.495:ℝ) ≤ q)
    {Y : Type} [Fintype Y] {P Q : Y → ℝ}
    (hp : ∀ y, 0 ≤ P y) (hs : ∑ y, P y = 1) (hx : ∀ y, 0 ≤ Q y) (hn : ∑ y, Q y = 1)
    (supp : ∀ y, 0 < Q y → 0 < P y) (cap : ∀ y, P y ≤ C*s^(-0.506:ℝ)) :
    ∑ y, Q y*log (1+s*Q y/q) ≤ s^(-0.00025:ℝ) + (1-0.0000625)*KL Q P := by
  have hl (y : Y) : Q y ≤ 1 := by
    rw [←hn]
    exact single_le_sum (fun z _ => hx z) (mem_univ y)
  refine (sum_le_sum (s := univ)
    (fun y _ => h.term h0 hq (hp y) (cap y) (hx y) (hl y) (supp y))).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum,sum_add_distrib,sum_sub_distrib,hs,hn,one_mul,
    sub_add_cancel,KL]

end
end FourierDim.Hidden
