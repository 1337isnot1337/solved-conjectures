import Conjectures.MubayiMassBound

/-! A derivative-free transfer. Move one eighth of a positive
block to a block no larger than the amount moved. The gain from the
quadratic term exceeds the possible loss of internal triples. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

theorem transfer_gain {z a b p q u v : ℝ}
    (hz : 3/10 ≤ z) (ha : 0 < a) (hb : 0 ≤ b) (small : a ≤ 1/20) (gap : 8*b ≤ a)
    (hp : p ≤ g) (hq : q ≤ 1/3) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    partValue z p q a + partValue z u v b <
      partValue z p q (7*a/8) + partValue z u v (b+a/8) := by
  have hn : 0 < z := by linarith
  have g1 := mul_le_mul_of_nonneg_left hp (pow_nonneg ha.le 3)
  have g2 := mul_le_mul_of_nonneg_left hq (mul_nonneg hn.le (sq_nonneg a))
  have g3 := mul_le_mul_of_nonneg_right small (sq_nonneg a)
  have g4 := mul_le_mul_of_nonneg_right gap (mul_nonneg hn.le ha.le)
  have g5 := mul_le_mul_of_nonneg_right hz (sq_nonneg a)
  have g6 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hb (show b ≤ b+a/8 by linarith) 3) hu
  have g7 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hb (show b ≤ b+a/8 by linarith) 2) (mul_nonneg hn.le hv)
  unfold g at g1
  unfold partValue
  linarith only [g1,g2,g3,g4,g5,g6,g7,pow_pos ha 2]

end
end LiuMubayiNonjump.Canopy
