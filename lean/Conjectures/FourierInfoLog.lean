import Conjectures.FourierInfoBasic

namespace FourierDim.Info
open Finset Real
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]

theorem log_sum {p q : X → ℝ} (np : ∀ i, 0 ≤ p i) (nq : ∀ i, 0 ≤ q i)
    (a : AC p q) :
    (∑ i, p i) * log ((∑ i, p i) / (∑ i, q i)) ≤ KL p q := by
  rcases (sum_nonneg (s:=univ) (fun i _ => np i)).eq_or_lt with e|pos
  · have z (i : X) : p i = 0 := (le_antisymm
      ((single_le_sum (fun j _ => np j) (mem_univ i)).trans e.ge) (np i))
    simp [KL,z]
  have pos' := ac_total np nq a pos
  have b := sum_le_sum (s:=univ) (fun i _ =>
    tangent (np i) (nq i) (a i) (div_pos pos pos'))
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul,mul_div_cancel₀ _ pos'.ne',
    add_sub_cancel_right] at b
  exact b

theorem nonneg {p q : X → ℝ} (hp : Law p) (hq : Law q) (h : AC p q) : 0 ≤ KL p q := by
  simpa only [hp.mass,hq.mass,div_one,log_one,mul_zero] using log_sum hp.nn hq.nn h

theorem scale_term (x y b : ℝ) (hb : 0 ≤ b) :
    b*x*log (b*x/(b*y)) = b*(x*log (x/y)) := by
  rcases hb.eq_or_lt with e|p
  · simp [← e]
  rw [mul_div_mul_left _ _ p.ne',mul_assoc]

theorem split_term {x y b : ℝ} (h : 0 ≤ x) (hy : 0 < x → 0 < y)
    (hb : 0 < x → 0 < b) :
    x*log (x/b) = x*log (x/y)+x*log (y/b) := by
  rcases h.eq_or_lt with e|p
  · simp [← e]
  simp only [log_div p.ne' (hb p).ne',log_div p.ne' (hy p).ne',
    log_div (hy p).ne' (hb p).ne']
  ring

end
end FourierDim.Info
