import Conjectures.EightCycleCommon

namespace EightCycle.Net
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
open Base Shifts Copies
variable {Z I O : Type*} {N A Q : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (P : Net C Z F M I O K D R) {z r₀ : Z} {i j h h' : C} {x y w : M × M} {u v : I}
  {a a' d d' e e' s s' : Node Z M O} {c : K} {H : SimpleGraph (Node Z M O)}

def Used (H : SimpleGraph (Node Z M O)) (z : Z) (w : M × M) (i : C) (u : I) :=
  ∃ h a d, P.endAt H z i h a ∧ H.Adj a d ∧ d.tag = P.advance z i w u

variable {P}

theorem from_center (hle : H ≤ P.graph c) (hs : H.Adj s d) (hr : s.root = z)
    (ht : s.tag = w) (hd : d.root = P.B.step i z) :
    ∃ u, d.tag = P.advance z i w u ∧ P.rel u s.copy ∧ P.rel u d.copy := by
  obtain ⟨u,hu⟩ := directed hle hs (i:=i) (by rw [hr,hd])
  exact ⟨u,by rw [hu.2.1,hr,ht],hu.2.2⟩

theorem Joint.common (hs : P.Joint z H i j d e s) (hle : H ≤ P.graph c)
    (ht : s.tag = w) (hd : d.tag = P.advance z i w u) (he : e.tag = P.advance z j w v) :
    P.rel u s.copy ∧ P.rel v s.copy := by
  obtain ⟨hr,d',e',hl,hl',h₁,h₂,h₃,h₄⟩ := hs
  obtain ⟨u',hu,hsu,_⟩ := from_center hle h₁ hr ht hl.2
  obtain ⟨v',hv,hsv,_⟩ := from_center hle h₂ hr ht hl'.2
  have eu := P.advance_inj z i w (hu.symm.trans (h₃.trans hd))
  have ev := P.advance_inj z j w (hv.symm.trans (h₄.trans he))
  exact ⟨eu ▸ hsu,ev ▸ hsv⟩

variable [Fintype C]

theorem record (hle : H ≤ P.graph c) (ho : Ordinary H) (hc : P.B.Center Node.root H z)
    (hm : many (P.turns H z) R) (hw : P.MainTag H z w)
    (ha : P.endAt H z i h a) (hd : H.Adj a d) :
    ∃ u, P.Used H z w i u ∧ d.tag = P.advance z i w u ∧ P.rel u d.copy := by
  obtain ⟨j,k,ht,hne,_⟩ := hm.other ∅ (by simp) i
  obtain ⟨h',a',e,ha',he⟩ := pick_leaf (P:=P) (H:=H) (z:=z) (i:=j) ⟨k,ht⟩
  obtain ⟨s,s',hs,hs',_,hsd⟩ := meet hle ho hc hm ha ha' hne hd he
  have hq : ∃ b, P.Joint z H i j d e b ∧ H.Adj b d := by
    rcases hsd with ht|ht
    · exact ⟨s,hs,ht⟩
    · exact ⟨s',hs',ht⟩
  obtain ⟨b,hb,had⟩ := hq
  obtain ⟨u,hu,_,hr⟩ := from_center hle had hb.1 (hb.unique hle ha ha' hne hd he hw)
    (ha.level_of hle hc hd).2
  exact ⟨u,⟨h,a,d,ha,hd,hu⟩,hu,hr⟩

end
end EightCycle.Net
