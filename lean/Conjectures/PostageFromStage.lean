import Conjectures.PostageRobust
import Conjectures.PostageBudget

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


variable [Fintype T]

theorem placed (hh : 0 < h) (hn : 0 < n) (hq : 0 < Q) (hk : threshold h Q ≤ k)
    (ht : G.Tight) (h1 : G.RoomOne) (h2 : G.RoomTwo)
    (hd : G.P.d ≤ h^2*k^(h-1)) (hm : (Q+1)*s^h ≤ Q*G.P.K)
    (hs : 0 < s) (hst : Q*t ≤ (Q+1)*s) (hc : Fintype.card T ≤ k*t) :
    Placed pos h n k Q := by
  obtain ⟨ω,hω⟩ := G.select hh hn ht h1 h2 hm
  obtain ⟨F,hF⟩ := G.slots ω hs
  refine ⟨(T × Fin m) × X,Fin G.U,inferInstance,inferInstance,G.board ω F,G.b,
    s,t,exceptions h n (G.b^h) (G.missing s ω),G.posb,hs,hst,?_,
    G.suitable ω F hs,exception_budget hh hq hk G.posb hd hω,G.good hh hn ω hF⟩
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans_eq (by unfold b;ring)

theorem from_plan (hd : Dirichlet) (hh : 0 < h) (hn : 0 < n) (hq : 0 < Q)
    (hk : threshold h Q ≤ k) (P : Plan pos h n S T)
    (hbad : P.d ≤ h^2*k^(h-1)) (hm : (Q+1)*s^h ≤ Q*P.K)
    (hs : 0 < s) (hst : Q*t ≤ (Q+1)*s) (hc : Fintype.card T ≤ k*t) :
    Placed pos h n k Q := by
  obtain ⟨M,Y,fY,H,hp,ht,h1,h2⟩ := supply hd hh P
  subst P
  exact H.placed hh hn hq hk ht h1 h2 hbad hm hs hst hc

end
end Postage.Place.Stage
