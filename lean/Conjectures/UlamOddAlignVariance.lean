import Conjectures.UlamOddAlignCount
import Conjectures.PCFProbExp

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {A R : System (Fin n)}
    {U : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}

theorem lower_tail {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ)
    (h : 0 < avg f)
    (b : avg (fun w => f w ^ 2) ≤ avg f ^ 2 + avg f ^ 2 / 16) :
    prob (fun w => f w < avg f / 2) ≤ 1/4 := by
  have eq (w : Ω) : (avg f - f w)^2 =
      f w ^ 2 + ((-2*avg f) * f w + avg f ^ 2) := by ring
  have m := prob_markov (fun w => (avg f - f w)^2) (fun _ => sq_nonneg _)
    (b:=(avg f / 2)^2) (fun w => f w < avg f / 2)
    (fun w hw => pow_le_pow_left₀ (by positivity) (by linarith) _)
  simp only [eq,avg_add,avg_mul,avg_const] at m
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (avg f / 2)^2)
  linarith only [m,b]

theorem mean_pos [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A)
    (hk : k = quota d n C t z A.card) :
    0 < avg (Z A R U k) :=
  pos_of_mul_pos_right ((total_pos r s a).trans_le (mean_gain r s a hk))
    (pow_nonneg s.pos.le _)

theorem few_bound [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A)
    (hk : k = quota d n C t z A.card) :
    prob (fun f => Z A R U k f < avg (Z A R U k)/2) ≤ 1/4 := by
  have hn := s.pos
  refine lower_tail _ (mean_pos r s a hk) ((sensitive A R U k).estimate.trans
    (add_le_add le_rfl ?_))
  refine (mul_le_mul_of_nonneg_left (overlap_sum r s a) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  have sq := pow_le_pow_left₀ (total_nn A R U) (mean_gain r s a hk) 2
  rw [mul_pow,← pow_mul] at sq
  have z : 32*N^(3*2) ≤ N^987 := by
    linarith only [s.room (i:=3*2) (j:=987) (by decide),pow_pos hn (3*2)]
  linarith only [sq,mul_le_mul_of_nonneg_right z (sq_nonneg (avg (Z A R U k)))]

end
end Ulam.Odd.Align
