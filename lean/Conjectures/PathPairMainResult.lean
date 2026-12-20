import Conjectures.PathPairEnd
import Conjectures.PathPairMain

namespace PathPair
open Finset Function SimpleGraph Real
open scoped Classical
noncomputable section

/-- One graph serves every partial matching, up to the displayed loss.
The list system does not depend on the matching. -/
theorem main {V : Type} [Fintype V] {d b Q m r J : ℕ} {t κ δ ρ : ℝ} (q : Fin d → ℕ)
    (hd : 0 < d) (hb : 0 < b) (hm : 0 < m) (hq : ∀ k, m ≤ q k ∧ q k ≤ Q)
    (room : (3*Fintype.card (Word q) + d*(Fintype.card (Word q)/m))*b ≤ Fintype.card V)
    (s : Price.Enough δ r (b^2) J (Fintype.card V) ((2*b+d+1)*Fintype.card (Word q))
      (b*Fintype.card (Word q)) (b*Fintype.card (Word q)))
    (ht : 0 < t) (hk : 0 < κ) (he : ρ*exp t ≤ 1-κ)
    (size : (Fintype.card V:ℝ) ≤ 2*ρ*b^2*Fintype.card (Word q)) :
    ∃ G : SimpleGraph V, G.maxDegree ≤ 2*b*Q + 2*r + 2*J ∧
      ∀ (P : Type) [Fintype P] (x y : P → V), Injective (Sum.elim x y) →
      ∃ T : Finset P, (Fintype.card P:ℝ) - T.card ≤
        8*(Fintype.card (Word q):ℝ)*b + 8*δ*Fintype.card V +
        2*((d:ℝ)+3)*b^2*Fintype.card (Word q)*exp (-(t*κ)*b) ∧
        Routes G (fun i : ↥T => x i) (fun i : ↥T => y i) := by
  let _ : NeZero b := ⟨hb.ne'⟩
  have _ : Nonempty (Word q) := ⟨fun i => ⟨0,hm.trans_le (hq i).1⟩⟩
  obtain ⟨W,_,G,inp,out,card,deg,distinct,⟨Z,hz,res⟩,routes⟩ := main_network q hd hb hm hq
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (card.trans room)
  have h : Main.Core q b G inp out Z := ⟨distinct,res,routes⟩
  have z : (Z.map f).card ≤ 4*Fintype.card (Word q)*b := by rw [card_map]; exact hz
  have a := (h.map f).finish ((Main.map_bound (G.map f) G f rfl).trans deg) z s ht hk he size
  exact a

end
end PathPair
