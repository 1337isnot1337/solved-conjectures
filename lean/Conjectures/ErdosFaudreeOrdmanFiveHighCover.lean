import Conjectures.ErdosFaudreeOrdmanFiveHighSide
import Conjectures.ErdosFaudreeOrdmanFiveHighPay
import Conjectures.ErdosFaudreeOrdmanFiveHighCertificates

/-! Each checked tree covers the full continuous square of high
parameters. A leaf pays all four endpoint combinations. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
open Grid
noncomputable section

private theorem grid_range {s R : ℝ} (gs : Good s R) :
    ((6000000:ℕ):ℝ) ≤ Q*s ∧ (Q:ℝ)*s ≤ Q := by
  constructor
  · norm_num [Q]
    linarith only [gs.lo]
  exact mul_le_of_le_one_right q_pos.le gs.hi

theorem Covered.critical {k l : Kind} {cost error : ℕ} (h : Covered k l cost error) :
    Critical k l cost error := by
  intro s t gs gt
  obtain ⟨tree,certificate⟩ := h
  obtain ⟨sl,sh⟩ := grid_range gs
  obtain ⟨tl,th⟩ := grid_range gt
  obtain ⟨w,a,b,c,d,ok,la,ub,lc,ud,ls,hs,lt,ht⟩ := tree.cover certificate sl sh tl th
  unfold accept at ok
  obtain ⟨e,f,sq,ll,bl,lb,bb⟩ := of_decide_eq_true ok
  obtain ⟨s₁,s₂,s₃⟩ := side_bound gs gt.param.le la ub ls hs lt e
  obtain ⟨t₁,t₂,t₃⟩ := side_bound gt gs.param.le lc ud lt ht ls f
  have es : s ≤ finish s t := finish_ge gs.hi gt.param.le
  have et : t ≤ finish s t := by
    rw [show finish s t = finish t s by simp [finish,add_comm]]
    exact finish_ge gt.hi gs.param.le
  have sub : finish t s = finish s t := by simp [finish,add_comm]
  rw [sub] at t₁ t₂ t₃
  have fee := price_bound cost ls lt
  have bonus := bonus_bound error (gs.bonus_nn es) (gt.bonus_nn et) s₃ t₃ sq
  have sn := (gs.small_pos es).le
  have tn := (gt.small_pos et).le
  have sb := (gs.big_pos es).le
  have tb := (gt.big_pos et).le
  refine ⟨root_pair sn tn s₁ t₁ ll fee,root_pair sn tb s₁ t₂ lb fee,
    root_pair sb tn s₂ t₁ bl fee,root_pair sb tb s₂ t₂ bb ?_⟩
  rw [Nat.cast_add,mul_add (Q:ℝ)]
  exact add_le_add fee bonus

theorem checked : Tests :=
  ⟨general1530.critical,general1930.critical,general2050.critical,
    mixed1530.critical,triple1930.critical⟩

end
end ErdosFaudreeOrdmanRectangle.Five.High
