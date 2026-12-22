import Conjectures.UlamOddAlignLoss
import Conjectures.UlamOddAlignVariance
import Conjectures.UlamEmbedChance

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {A R : System (Fin n)}
    {U : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}
variable {T : Finset (Fin n)}

theorem loss_tail [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A)
    (small : (T.card:ℝ) ≤ N^4*t^(d+1))
    (hk : k = quota d n C t z A.card) :
    prob (fun f => avg (Z A R U k)/4 < loss T A R l U f) ≤ 1/4 := by
  have p := mean_pos r s a hk
  have hn := s.pos
  have h := prob_markov (loss T A R l U) (loss_nn _ _ _ _ _) (b:=avg (Z A R U k)/4)
    (fun f => avg (Z A R U k)/4 < loss T A R l U f) (fun _ h => h.le)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < avg (Z A R U k)/4)
  refine h.trans ((avg_loss r s a small).trans ((mul_le_mul_of_nonneg_left
    (mean_gain r s a hk) (by positivity : 0 ≤ 1/N^100)).trans ?_))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (s.room (i:=3) (j:=100) (by decide)) p.le,
    mul_pos (pow_pos hn 3) p]

theorem good_chance [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A)
    (small : (T.card:ℝ) ≤ N^4*t^(d+1))
    (hk : k = quota d n C t z A.card) :
    1/2 ≤ prob (Good T A R l U k N) := by
  have p := mean_pos r s a hk
  have hn := s.pos
  have size : (n:ℝ)/N^20 ≤ avg (Z A R U k)/4 := by
    rw [div_le_iff₀ (by positivity)]
    refine (total_large r s a).trans ((mul_le_mul_of_nonneg_left (mean_gain r s a hk)
      (by positivity : 0 ≤ N^11)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right (s.room (i:=14) (j:=20) (by decide)) p.le,
      mul_pos (pow_pos hn 14) p]
  let B (f) := Z A R U k f < avg (Z A R U k)/2
  let D (f) := avg (Z A R U k)/4 < loss T A R l U f
  have sub (f) (h : ¬ Good T A R l U k N f) : B f ∨ D f := by
    by_contra bad
    have hb : avg (Z A R U k)/2 ≤ Z A R U k f := le_of_not_gt (not_or.mp bad).1
    have hd : loss T A R l U f ≤ avg (Z A R U k)/4 := le_of_not_gt (not_or.mp bad).2
    apply h
    exact size.trans (le_trans (by linarith only [hb,hd]) (after_loss T A R l U k f))
  have z := (prob_mono sub).trans ((prob_or B D).trans
    (add_le_add (few_bound r s a hk) (loss_tail r s a small hk)))
  rw [Embed.prob_not] at z
  linarith only [z]

end
end Ulam.Odd.Align
