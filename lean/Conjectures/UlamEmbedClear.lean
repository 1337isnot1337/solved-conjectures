import Conjectures.UlamEmbedInj
import Conjectures.UlamEmbedPerRow

namespace Ulam.Embed
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {R : System V}
    {T D : Finset V} {labels : Finset V → Finset V} {N t L z W b : ℝ}

theorem clear_probability (s : Scale V N t L z W b) (r : Pairs R)
    (l : Labels R labels N) (d : (D.card:ℝ) ≤ t) :
    prob (fun f : V → V =>
      N^940 < ((univ.filter fun x => ¬clear R labels D f x).card:ℝ)) ≤ 1/8 := by
  have hp := s.pos
  have hc : (0:ℝ) < Fintype.card V := by positivity
  let P (f : V → V) (x : V) := ¬clear R labels D f x
  let B (f : V → V) : ℝ := (univ.filter (P f)).card
  have ave : avg B ≤ (D.card:ℝ)^2 * (3*N^2) := by
    rw [show avg B = _ from avg_filter univ P]
    refine (sum_le_sum (fun x _ => row_conflict s r l x D)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,mul_div_cancel₀ _ hc.ne']
  apply le_of_mul_le_mul_left _ (show 0 < N^940 by positivity)
  refine (prob_markov B (fun _ => Nat.cast_nonneg _) _ (fun _ h => le_of_lt h)).trans
    (ave.trans ?_)
  have u := pow_le_pow_left₀ (Nat.cast_nonneg D.card) (d.trans s.high) 2
  rw [← pow_mul] at u
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u
    (by positivity : 0 ≤ 3*N^2)) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [show N^(334*2)*(3*N^2)*8 = 24*N^(334*2+2) by rw [pow_add]; ring]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (24:ℝ) ≤ 100) (by positivity)).trans
    (s.room (by omega))
end
end Ulam.Embed
