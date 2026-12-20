import Conjectures.PathPairEmergencyRoute
import Conjectures.PathPairPortHall
import Conjectures.PathPairReserve

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W X : Type} {G H : SimpleGraph V} {x y a c : I → V} {r J : ℕ}

namespace Reserve

private theorem ends {p u : X → W} (e : Injective (Sum.elim p u)) :
    Injective p ∧ Injective u := by
  constructor
  · intro i j h
    exact Sum.inl.inj (@e (.inl i) (.inl j) h)
  · intro i j h
    exact Sum.inr.inj (@e (.inr i) (.inr j) h)

/-- Seven disjoint copies suffice. Use global distinct representatives for each side
and distribute the paths among copies accessible to both endpoints. -/
theorem build [Fintype V] {d m Q k : ℕ} (q : Fin d → ℕ) (hd : 0 < d) (hm : 0 < m)
    (hq : ∀ i, m ≤ q i ∧ q i ≤ Q)
    (fits : 7*(2*Fintype.card (Word q)+2*d*(Fintype.card (Word q)/m)) ≤ Fintype.card V)
    (a : Available V (Word q) k r J) :
    ∃ G : SimpleGraph V, G.maxDegree ≤ 2*Q+14*(r+J) ∧
      ∀ (P : Type) [Fintype P] (x y : P → V), Injective (Sum.elim x y) →
        Fintype.card P ≤ k → Routes G x y := by
  obtain ⟨W,_,G,p,u,size,deg,distinct,routes⟩ := reserve_network q hd hm hq
  have room : Fintype.card (Fin 7 × W) ≤ Fintype.card V := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul_left 7 size).trans fits
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le room
  obtain ⟨A,small,bound,rep⟩ := a
  obtain ⟨hp,hu⟩ := ends distinct
  refine ⟨assembled f G p u A,(assembled_degree f G hp hu small bound).trans
    (Nat.add_le_add deg le_rfl),?_⟩
  intro P _ x y inj few
  obtain ⟨hx,hy⟩ := ends inj
  obtain ⟨s,hs,l⟩ := rep P x hx few
  obtain ⟨t,ht,r⟩ := rep P y hy few
  exact assembled_routes f inj l r (routes P s t hs ht)

end Reserve
end
end PathPair
