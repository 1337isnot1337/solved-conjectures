import Conjectures.UlamOddPackStop

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

variable {W E L : Finset V} {v g : Equiv.Perm V}

theorem bloom_count (m : M ⊆ around B E) :
    (bloom M E).card = M.card := by
  apply card_image_of_injOn
  intro e he f hf eq
  change e ∪ E = f ∪ E at eq
  have de := (mem_around.mp (m he)).1
  have df := (mem_around.mp (m hf)).1
  rw [← union_sdiff_cancel_right de,eq,union_sdiff_cancel_right df]

theorem bloom_separate (d0 : 0 < d) (uni : Uniform d M)
    (fresh : ∀ e ∈ M, Disjoint e (supp G)) : Disjoint G (bloom M E) := by
  apply disjoint_left.mpr
  intro e he hm
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hm
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < f.card by rwa [uni _ hf])
  exact disjoint_left.mp (fresh _ hf) hx (cover he (mem_union_left _ hx))

theorem attach (into : Carries u G A) (old : ∀ e ∈ G, e.map u.toEmbedding ⊆ W)
    (base : ∀ x ∈ T, u x = g x) (image : ∀ x ∈ T, g x ∈ W)
    (et : E ⊆ T) (sep : Disjoint W L) (fresh : ∀ e ∈ M, Disjoint e (supp G ∪ T))
    (next : ∀ e ∈ M, e.map v.toEmbedding ∈ around A (E.map g.toEmbedding) ∧
      e.map v.toEmbedding ⊆ L) :
    ∃ w, Carries w (G ∪ bloom M E) A ∧
      (∀ e ∈ G ∪ bloom M E, e.map w.toEmbedding ⊆ W ∪ L) ∧
      ∀ x ∈ T, w x = g x := by
  have dis : Disjoint (supp G ∪ T) (supp M) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨e,he,i⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (fresh e he) i hx
  have inn (x) (hx : x ∈ supp G ∪ T) : u x ∈ W := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨e,he,i⟩ := mem_biUnion.mp h
      exact old _ he (mem_map.mpr ⟨x,i,rfl⟩)
    rw [base x h]
    exact image x h
  have apart : ∀ x ∈ supp G ∪ T, ∀ y ∈ supp M, u x ≠ v y := by
    intro x hx y hy eq
    obtain ⟨e,he,i⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp sep (inn x hx) (eq.symm ▸ (next e he).2 (mem_map.mpr ⟨y,i,rfl⟩))
  obtain ⟨w,left,right⟩ := splice dis apart
  have base' (x) (hx : x ∈ T) : w x = g x :=
    (left _ (mem_union_right _ hx)).trans (base _ hx)
  have all (e) (he : e ∈ G ∪ bloom M E) :
      e.map w.toEmbedding ∈ A ∧ e.map w.toEmbedding ⊆ W ∪ L := by
    rcases mem_union.mp he with h|h
    · rw [mapped e (fun x hx => left x (mem_union_left _ (cover h hx)))]
      exact ⟨into e h,(old _ h).trans subset_union_left⟩
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    rw [map_union,mapped f (fun x hx => right x (cover hf hx)),mapped E (fun x hx => base' x (et hx))]
    refine ⟨(mem_around.mp (next f hf).1).2,union_subset
      ((next f hf).2.trans subset_union_right) ?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact mem_union_left _ (image _ (et hx))
  exact ⟨w,fun e he => (all e he).1,fun e he => (all e he).2,base'⟩

end Low

end
end Ulam.Odd
