import Conjectures.UlamEmbedPermute

namespace Ulam.Embed
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {Q R : System V} {labels : Finset V → Finset V}
    {P : Finset (V × V)} {g f : V → V}

theorem Placement.output (h : Placement Q R labels P g f) (q : Pairs Q) :
    Found Q R labels (P.card/4) := by
  have ne (p : V × V) (hp : p ∈ P) : p.1 ≠ p.2 := by
    intro e
    have a := q _ (h.src _ hp)
    simp [e] at a
  obtain ⟨w,cut⟩ := choose_cut ne
  obtain ⟨p,hp⟩ := h.extend w
  refine ⟨(sides P w).image edge,?_,p,?_,?_,?_⟩
  · intro e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    exact h.src u (mem_filter.mp hu).1
  · intro e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    rw [hp _ hu]
    exact h.hit u (mem_filter.mp hu).1
  · intro e he a ha ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    change Disjoint (labels ((edge u).map p.toEmbedding)) (labels ((edge v).map p.toEmbedding))
    rw [hp _ hu,hp _ hv]
    exact h.dis (mem_filter.mp hu).1 (mem_filter.mp hv).1
      (fun eq => ne (congrArg edge eq))
  rwa [card_image_of_injOn (sides_injective P w)]

end
end Ulam.Embed
