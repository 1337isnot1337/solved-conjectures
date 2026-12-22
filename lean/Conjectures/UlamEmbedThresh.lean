import Conjectures.UlamEmbedParameters

namespace Ulam.Embed
open Finset Function Real
open scoped Classical
noncomputable section

def quota (t L W b : ℝ) (d : ℕ) := ⌈b*L*d/(100*W*t)⌉₊

variable {V : Type} [Fintype V] {N t L z W b : ℝ} {d : ℕ}
variable (s : Scale V N t L z W b)
include s

theorem Scale.width (low : b*t/L ≤ d) : N^330 ≤ (d:ℝ) := by
  have n := s.pos
  refine le_trans ?_ low
  rw [le_div_iff₀ s.lpos]
  calc
    _ ≤ N^330*N := by gcongr; exact s.logcap
    _ = (1/N)*N^332 := by field_simp
    _ ≤ _ := mul_le_mul s.blo s.low (by positivity) s.bpos.le

theorem Scale.quota_pos (low : b*t/L ≤ d) : 0 < quota t L W b d := by
  have hn := s.pos
  have hd : (0:ℝ) < d := (pow_pos hn _).trans_le (s.width low)
  exact Nat.ceil_pos.mpr (div_pos (mul_pos (mul_pos s.bpos s.lpos) hd)
    (mul_pos (mul_pos (by norm_num) s.wpos) s.tpos))

theorem Scale.cost : b*L ≤ 100*W*t := by
  have a : b*L ≤ 1*t :=
    mul_le_mul (by linarith only [s.bhi]) (s.logcap.trans
      (le_trans (by simpa using (s.pow (by decide : 1 ≤ 332))) s.low)) s.lpos.le zero_le_one
  exact a.trans (mul_le_mul_of_nonneg_right (by linarith only [s.wlo]) s.tpos.le)

theorem Scale.quota_le (d : ℕ) : quota t L W b d ≤ d := by
  have hw := s.wpos
  have ht := s.tpos
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ (by positivity),mul_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_right s.cost (Nat.cast_nonneg d)

theorem Scale.quota_other (h : 2 ≤ quota t L W b d) :
    (quota t L W b d:ℝ) ≤ 2*(b*L*d/(100*W*t)) := by
  have h' : (2:ℝ) ≤ quota t L W b d := by exact_mod_cast h
  unfold quota at *
  linarith only [h',Nat.ceil_lt_add_one (show 0 ≤ b*L*d/(100*W*t) from
    div_nonneg (mul_nonneg (mul_nonneg s.bpos.le s.lpos.le) (Nat.cast_nonneg d))
      (mul_nonneg (mul_nonneg (by norm_num) s.wpos.le) s.tpos.le))]

theorem Scale.quota_bound (high : (d:ℝ) ≤ t) :
    (quota t L W b d:ℝ)*W ≤ L/100 ∨ quota t L W b d ≤ 1 := by
  by_cases h : 2 ≤ quota t L W b d
  · left
    refine (mul_le_mul_of_nonneg_right (s.quota_other h) s.wpos.le).trans ?_
    have ht := s.tpos
    have hw := s.wpos
    have hl := s.lpos
    have hb := s.bpos
    field_simp
    nlinarith only [high,ht,mul_le_mul_of_nonneg_right s.bhi (Nat.cast_nonneg d)]
  · exact Or.inr (by omega)

theorem Scale.quota_cap (high : (d:ℝ) ≤ t) : (quota t L W b d:ℝ) ≤ N^2 := by
  rcases s.quota_bound high with h|h
  · have hn := s.pos
    have e := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) s.wlo) h
    nlinarith only [s.big,e,s.logcap]
  have h' : (quota t L W b d:ℝ) ≤ 1 := by exact_mod_cast h
  exact h'.trans (one_le_pow₀ s.one)

end
end Ulam.Embed
