import Conjectures.ABSSScale

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

theorem clear_unit (E : Cell V → Prop) : clear A.P A.θ E ≤ 1 :=
  prod_le_one₀ (fun z _ => sub_nonneg.mpr (chance_le_one (A.prop_pos z) (prop_sum _ _ _) _))
    (fun z _ => sub_le_self _ (chance_nonneg (A.prop_pos z) _))

theorem mix {a c : Cell V} (va : S.allowed a) (vc : S.allowed c)
    {E : Cell V → Prop} {k l : ℝ}
    (mass : A.hz a + A.hz c + k - l ≤ risk A.P E)
    (ub : risk A.P E ≤ 5*A.H) :
    (1+A.θ*A.hz a)*(1+A.θ*A.hz c)*clear A.P A.θ E ≤
      1-k*A.θ + A.θ*l + 26*A.delta^2 := by
  have ha := A.cost va
  have hc := A.cost vc
  have x := mul_nonneg ha.1 hc.1
  have y := mul_le_mul ha.2 hc.2 hc.1 A.dpos.le
  have bound := mul_le_mul_of_nonneg_right (A.clear_unit E)
    (add_nonneg (add_nonneg ha.1 hc.1) x)
  have v := mul_le_mul_of_nonneg_left mass A.ht.le
  have lo := mul_nonneg A.ht.le (A.M.risk_nonneg E)
  have hi : A.θ*risk A.P E ≤ 5*A.delta := by
    unfold delta
    linarith only [mul_le_mul_of_nonneg_left ub A.ht.le]
  have sq := pow_le_pow_left₀ lo hi 2
  linarith only [bound,y,v,sq,(clear_bounds A.prop_pos E).2]

theorem mix_clip {a c : Cell V} (va : S.allowed a) (vc : S.allowed c)
    {E : Cell V → Prop} {k l : ℝ}
    (mass : A.hz a + A.hz c + k - l ≤ risk A.P E)
    (ub : risk A.P E ≤ 5*A.H) :
    A.clip a*A.clip c*clear A.P A.θ E ≤
      (S.w a*S.w c)*(1-k*A.θ + A.θ*l + 26*A.delta^2) := by
  have h := mul_le_mul (A.between va).2 (A.between vc).2 (A.between vc).1
    ((A.weight va).1.trans (A.growth va))
  apply (mul_le_mul_of_nonneg_right h (clear_nonneg A.prop_pos E)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (A.mix va vc mass ub)
    (mul_nonneg (A.weight va).1 (A.weight vc).1))
  unfold scale
  exact le_of_eq (by ring)

end Round

end
end ABSS
