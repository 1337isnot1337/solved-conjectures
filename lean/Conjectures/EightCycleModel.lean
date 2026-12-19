import Conjectures.EightCycleAssembly

namespace EightCycle
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
open Base Shifts Copies
variable {Z I O : Type*} {N A Q : ℕ}

/-- A finite bipartite example of order at most `V`, density at least `d/t`
and at most `h` edges in every subgraph satisfying the internal condition. -/
def Example (V d t h : ℕ) :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (G : SimpleGraph X), Bipartite G ∧
    Fintype.card X ≤ V ∧ Fintype.card X * d ≤ t * G.edgeFinset.card ∧
    ∀ H ≤ G, Ordinary H → H.edgeFinset.card ≤ h

theorem model {C Z F M I O : Type} [Field F] [AddCommGroup M] [Module F M] [Fintype M]
    [Fintype I] [Fintype Z] [Fintype C] [Fintype F] [Fintype O] [Nonempty Z] [Nonempty O]
    (G : Frame C Z) (S : System C F M D R)
    {rel : I → O → Prop} (hd : Design I O N A Q b rel)
    (ht : N * Q ≤ D) (hs : (Fintype.card C)^2 ≤ Fintype.card F)
    (hb : 0 < b) (hl : 0 < L) (hn : 0 < n)
    (hx : (Fintype.card (M × M) ^ n)^2 * L < L ^ (n*n)) :
    Example (Fintype.card Z * (Fintype.card M)^2 * (A*Q))
      (Fintype.card C * N * A) (2*L) (Net.limit (Fintype.card C) D R N A Q b n) := by
  obtain ⟨P,hv⟩ := assemble G S hd ht hs hl hn hx
  let : NeZero L := ⟨hl.ne'⟩
  obtain ⟨c,he⟩ := P.lower hv.design
  rw [Fintype.card_fin] at he
  refine ⟨Node Z M O,inferInstance,inferInstance,P.graph c,P.bipartite c,?_,he,?_⟩
  · rw [Node.count,hd.size]
  · exact fun _ hle ho => Net.upper hv hb hle ho

theorem Example.weaken {v w d e t h h' : ℕ} (hu : Example v d t h)
    (hv : v ≤ w) (hd : e ≤ d) (hh : h ≤ h') : Example w e t h' := by
  obtain ⟨X,f,m,G,hb,hn,he,ho⟩ := hu
  exact ⟨X,f,m,G,hb,hn.trans hv,(Nat.mul_le_mul_left _ hd).trans he,
    fun H hl hp => (ho H hl hp).trans hh⟩

end
end EightCycle
