import Conjectures.SumCurveChart

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

variable {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage true 2 (2*n) m S T X)

theorem chart (hn : 0 < n) (ht : G.Tight) (hst : Q*t ≤ (Q+1)*s) (ω : G.Ω)
    (hw : (G.missing s ω).card ≤ 10*(Q+1)^2*G.b^2)
    {F : G.Edge → Fin (s^2)} (hf : G.Assigned ω s F)
    (hu : 0 < u)
    (hl : Lifting.FilledOn (G.board ω F) s Q n
      (fun v => ∃ p, ∀ i, (v i).1.1 = G.P.team p i) u) :
    Chart G.P t Q (G.b*u) := by
  obtain ⟨Y,fY,P,R,hc,hp,hp',hv,hb,ha⟩ := hl
  have hP : 0 < P := (pow_pos hu 2).trans_le hp
  let D := exceptions 2 (2*n) (G.b^2) (G.missing s ω)
  let B := gaps D P
  let H := Fin m × X × Y
  let w := fun a (z : H) => R ((a,z.1),z.2.1) z.2.2 + 1
  refine ⟨H,inferInstance,w,B,?_,(gaps_card _ _).trans (omitted G.posb _ hp' hw),
    fun a h z => ?_,fun j hj hj' => ?_⟩
  · simp only [H,Fintype.card_prod,Fintype.card_fin]
    calc
      _ = G.b * (Q*t*Fintype.card Y) := by unfold Stage.b;ring
      _ ≤ G.b * ((Q+2)*u) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hst).trans hc)
      _ = _ := by ring
  · exact below G.posb hP hv (inside G ht ω ((a,z.1),z.2.1) h) (hb _ _)
  have hq : j/P ≤ (2*n)*G.b^2 := by
    rw [mul_pow,← mul_assoc] at hj
    have hi := hj.le.trans (Nat.mul_le_mul_left _ hp)
    exact (Nat.div_le_div_right hi).trans_eq (Nat.mul_div_cancel _ hP)
  obtain ⟨e,d,⟨p,he⟩,hh⟩ := ha _ (good_on G (by decide) (by omega)
    ω hf _ hq (gaps_miss hj' hP))
  refine ⟨p,fun i => ((e i).1.2,(e i).2,d i),?_⟩
  rw [Fin.sum_univ_two] at hh
  dsimp only [w]
  rw [← he 0,← he 1]
  simp only [Prod.mk.eta]
  linarith

theorem chart_seq [Fintype T] (hn : 0 < n) (ht : G.Tight)
    (h₁ : G.RoomOne) (h₂ : G.RoomTwo) (hd : G.P.d = 0)
    (hm : (Q+1)*s^2 ≤ Q*G.P.K) (hs : 0 < s) (hst : Q*t ≤ (Q+1)*s) :
    ∃ D d, 0 < D ∧ 0 < d ∧ ∀ᶠ v in atTop, Chart G.P t Q (scale D d v) := by
  obtain ⟨ω,hw⟩ := G.select (by decide) (by omega) ht h₁ h₂ hm
  rw [hd] at hw
  obtain ⟨F,hf⟩ := G.slots ω hs
  obtain ⟨D,d,hD,hd,h⟩ := Lifting.supply (by decide) hs
    (G.suitable ω F hs) Q n (fun v => ∃ p, ∀ i, (v i).1.1 = G.P.team p i)
  refine ⟨G.b*D,d,mul_pos G.posb hD,hd,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with v hv hv'
  rw [scale,mul_assoc]
  exact chart G hn ht hst ω hw hf (scale_pos hD hv' d) hv

end
end SumCurve
