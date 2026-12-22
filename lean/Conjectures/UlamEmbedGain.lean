import Conjectures.UlamEmbedChance
import Conjectures.UlamEmbedThresh

namespace Ulam.Embed
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {N t L z W b : ℝ} {d k : ℕ}
variable (s : Scale V N t L z W b)
include s

theorem Scale.single_gain (low : b*t/L ≤ d) (size : b*t^2/z^2 ≤ k) :
    4*(1/N^10) ≤ d*(k/(Fintype.card V:ℝ)) := by
  have hn := s.pos
  rw [s.card,← mul_div_assoc (d:ℝ),le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul (s.width low) (s.base.trans size)
    (by positivity) (Nat.cast_nonneg _))
  field_simp
  linarith only [s.big]

theorem Scale.many_gain (size : b*t^2/z^2 ≤ k) (h : 2 ≤ quota t L W b d) :
    4*(quota t L W b d:ℝ)*exp (-W) ≤ d*(k/(Fintype.card V:ℝ)) := by
  have hn := s.pos
  have hl := s.lpos
  have ht := s.tpos
  have hw := s.wpos
  have hb := s.bpos
  have hz := s.zpos
  rw [s.card]
  calc
    _ ≤ 4*(2*(b*L*d/(100*W*t)))*exp (1-W) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (s.quota_other h) (by norm_num))
        (exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
    _ ≤ (d:ℝ)*(b*t^2/z^2 / N^1000) := by
      rw [s.price]
      field_simp
      have hb' := s.wlo
      nlinarith only [mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg d),Nat.cast_nonneg (α:=ℝ) d]
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right size (by positivity))
      (Nat.cast_nonneg _)

theorem Scale.reward (hl : L = log (Fintype.card V)) (high : (d:ℝ) ≤ t)
    (h : 2 ≤ quota t L W b d) :
    1/N^10 ≤ exp (-W)^quota t L W b d := by
  have hn := s.pos
  have e := (s.quota_bound high).resolve_right (by omega)
  have g : L = 1000*log N := by rw [hl,s.card,log_pow]; norm_num
  rw [← exp_nat_mul,one_div,← exp_log (pow_pos hn 10),← exp_neg,exp_le_exp,log_pow]
  norm_num
  linarith only [g,e]

variable [DecidableEq V] [Nonempty V] {D T : Finset V}

theorem Scale.hit_probability (hl : L = log (Fintype.card V))
    (low : b*t/L ≤ D.card) (high : (D.card:ℝ) ≤ t) (size : b*t^2/z^2 ≤ T.card) :
    1/N^10 ≤ prob (fun w : V → V => quota t L W b D.card ≤ (hits D T w).card) := by
  have hn := s.pos
  have hr := s.quota_pos low
  by_cases h : 2 ≤ quota t L W b D.card
  · have a : exp (-W) ≤ 1/2 := by
      rw [exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [s.wlo,add_one_le_exp W])
    exact (s.reward hl high h).trans
      (many_hits hr (s.quota_le _) (exp_pos _).le a (s.many_gain size h))
  · have a : 1/N^10 ≤ 1/2 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have e : N ≤ N^10 := by simpa using (s.pow (by decide : 1 ≤ 10))
      linarith only [s.big,e]
    rw [show quota t L W b D.card = 1 by omega]
    have z := s.single_gain low size
    simpa only [pow_one] using (many_hits (D:=D) (T:=T)
      (show 0 < 1 by decide) ((show 1 ≤ quota t L W b D.card from hr).trans (s.quota_le _))
      (by positivity) a (by push_cast; linarith only [z]))

end
end Ulam.Embed
