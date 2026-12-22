import Conjectures.UlamDefs

/-! A common finite model with injective copies in the hosts gives a
common piece on the ambient vertex set. The copies need only preserve edges. -/

namespace Ulam
open Finset Filter
open scoped Classical
noncomputable section

variable {A V : Type} {k n m : ℕ} {H : Fin k → System V}

theorem common_piece [Fintype A] (hk : 0 < k) (F : System A)
    (copies : ∀ i, ∃ f : A ↪ V, ∀ e ∈ F, e.map f ∈ H i) :
    ∃ G, Piece H G ∧ G.card = F.card := by
  obtain ⟨f,_⟩ := copies ⟨0,hk⟩
  let E : Finset A ↪ Finset V := ⟨Finset.map f,Finset.map_injective f⟩
  refine ⟨F.map E,?_,card_map E⟩
  intro i
  obtain ⟨g,hg⟩ := copies i
  obtain ⟨p,eq⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  have agree : f.trans p.toEmbedding = g := by ext a; exact eq a
  refine ⟨p,?_⟩
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_map.mp he
  change (a.map f).map p.toEmbedding ∈ H i
  rw [Finset.map_map,agree]
  exact hg a ha

end
end Ulam
