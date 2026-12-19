import Conjectures.EightCycleSplit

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
variable {P} {E : Finset (Node Z M O × Node Z M O)} [Fintype I] [Fintype O]

variable [Fintype C]

theorem degree_cap (hd : Design I O N A Q b P.rel) (hle : H ≤ P.graph c)
    (he : ∀ p ∈ E, H.Adj p.1 p.2) (hs : ∀ p ∈ E, p.2 = d) :
    E.card ≤ (Fintype.card C * N) * A := by
  let L := (univ : Finset C) ×ˢ neighbors (flip P.rel) d.copy
  have ht : L.card = Fintype.card C * N := by
    rw [card_product,card_univ,hd.through]
  rw [← ht]
  refine pieces L (fun e p => P.joins e.1 e.2 d p.1) ?_ ?_
  · intro p hp
    have ha := (he p hp).symm
    rw [hs p hp] at ha
    obtain ⟨⟨i,u,h⟩,_⟩ := hle ha
    exact ⟨(i,u),mem_product.mpr ⟨mem_univ _,mem_neighbors.mpr h.2.2.1⟩,h⟩
  · rintro ⟨i,u⟩ _ T hu hq
    rw [← hd.block u]
    refine pack (fun p => p.1.copy) (fun _ hp => mem_neighbors.mpr (hq _ hp).2.2.2) ?_
    intro p hp q hq' ht'
    have ha := hq p hp
    have hb := hq q hq'
    exact Prod.ext (Node.eq (ha.1.symm.trans hb.1) (ha.2.1.trans hb.2.1.symm) ht')
      ((hs _ (hu hp)).trans (hs _ (hu hq')).symm)

theorem arm_cap (hd : Design I O N A Q b P.rel) (hle : H ≤ P.graph c)
    (he : ∀ p ∈ E, H.Adj p.1 p.2)
    (hs : ∀ p ∈ E, p.2.root = z ∧ p.2.tag = x ∧ P.rel u p.2.copy) :
    E.card ≤ A * (Fintype.card C * N * A) := by
  rw [← hd.block u]
  refine fibers (neighbors P.rel u) (fun p => p.2.copy)
    (fun _ hp => mem_neighbors.mpr (hs _ hp).2.2) ?_
  rw [hd.block]
  intro ω _ T ht hω
  refine degree_cap (d:=⟨z,x,ω⟩) hd hle (fun _ hp => he _ (ht hp)) ?_
  intro p hp
  exact Node.eq (hs _ (ht hp)).1 (hs _ (ht hp)).2.1 (hω p hp)

end
end EightCycle.Net
