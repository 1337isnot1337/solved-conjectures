import Conjectures.UlamEmbedBase

namespace Ulam.Embed
open Finset Function Real
open scoped Classical
noncomputable section

/-- N is the thousandth root of the ambient order. The integral powers
record the margins between the probability and counting estimates. -/
structure Scale (V : Type) [Fintype V] (N t L z W b : ℝ) : Prop where
  big : 100 ≤ N
  card : (Fintype.card V:ℝ) = N^1000
  low : N^332 ≤ t
  high : t ≤ N^334
  loglo : 1 ≤ L
  loghi : L^4 ≤ N
  zlo : 1 ≤ z
  zhi : z ≤ N
  wlo : 1 ≤ W
  price : exp (1-W) = t^3/(N^1000 * L * z^2)
  blo : 1/N ≤ b
  bhi : b ≤ 1/100

variable {V : Type} [Fintype V] {N t L z W b : ℝ}
variable (s : Scale V N t L z W b)
include s

theorem Scale.one : 1 ≤ N := by linarith only [s.big]
theorem Scale.pos : 0 < N := zero_lt_one.trans_le s.one
theorem Scale.tpos : 0 < t := (pow_pos s.pos _).trans_le s.low
theorem Scale.lpos : 0 < L := zero_lt_one.trans_le s.loglo
theorem Scale.zpos : 0 < z := zero_lt_one.trans_le s.zlo
theorem Scale.wpos : 0 < W := zero_lt_one.trans_le s.wlo
theorem Scale.bpos : 0 < b := (div_pos zero_lt_one s.pos).trans_le s.blo

theorem Scale.logcap : L ≤ N :=
  le_trans (by simpa using (pow_le_pow_right₀ s.loglo (by decide : 1 ≤ 4))) s.loghi

theorem Scale.pow {a d : ℕ} (h : a ≤ d) : N^a ≤ N^d := pow_le_pow_right₀ s.one h

theorem Scale.room {a d : ℕ} (h : a < d) : 100*N^a ≤ N^d := by
  refine le_trans ?_ (s.pow (show a+1 ≤ d from h))
  rw [pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left s.big (pow_nonneg s.pos.le _)

theorem Scale.small : N^663 ≤ b*t^2 := by
  have hn := s.pos
  apply le_trans _ (mul_le_mul s.blo (pow_le_pow_left₀ (by positivity) s.low 2)
    (by positivity) s.bpos.le)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hn]
  exact le_of_eq (by ring)

theorem Scale.base : N^661 ≤ b*t^2/z^2 := by
  rw [le_div_iff₀ (pow_pos s.zpos _)]
  refine le_trans ?_ s.small
  have hn := s.pos
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.zpos.le s.zhi 2)
    (by positivity : 0 ≤ N^661)).trans_eq (by ring)

end
end Ulam.Embed
