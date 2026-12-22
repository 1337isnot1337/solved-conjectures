import Conjectures.PathPairFill

/-! Index each incidence by a slot at its vertex. A permutation pairing the two
sets of occupied slots completes the graph to a regular bipartite multigraph. -/

namespace PathPair
open Finset Function
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [Fintype I] {b d n : ℕ} {f : I → X} {g : I → Y}

theorem color (hf : Cap f b) (hg : Cap g b) :
    ∃ c : I → Fin b, Injective (fun i => (f i,c i)) ∧ Injective (fun i => (g i,c i)) := by
  obtain ⟨a,ha⟩ := hf.label
  obtain ⟨z,hz⟩ := hg.label
  let A := ↥(univ.image f)
  let B := ↥(univ.image g)
  let x (i : I) : A := ⟨f i,mem_image_of_mem f (mem_univ _)⟩
  let y (i : I) : B := ⟨g i,mem_image_of_mem g (mem_univ _)⟩
  let L (i : I) : (A ⊕ B) × Fin b := (.inl (x i),a i)
  let R (i : I) : (A ⊕ B) × Fin b := (.inr (y i),z i)
  have hl : Injective L := by
    intro i j e
    exact ha (Prod.ext (congrArg Subtype.val (Sum.inl.inj (congrArg Prod.fst e)))
      (Prod.mk.inj e).2)
  have hr : Injective R := by
    intro i j e
    exact hz (Prod.ext (congrArg Subtype.val (Sum.inr.inj (congrArg Prod.fst e)))
      (Prod.mk.inj e).2)
  obtain ⟨π,hπ⟩ := pair_slots L R hl hr (by intro i j h; cases h)
  obtain ⟨c,hc,hd⟩ := slot_colors π
  refine ⟨c ∘ L,?_,?_⟩
  · intro i j e
    apply hl
    apply hc
    have r : x i = x j := Subtype.ext (congrArg Prod.fst e)
    exact Prod.ext (congrArg Sum.inl r) (Prod.mk.inj e).2
  · intro i j e
    apply hl
    apply hd
    have r : y i = y j := Subtype.ext (congrArg Prod.fst e)
    simp only [hπ]
    exact Prod.ext (congrArg Sum.inr r) (Prod.mk.inj e).2
end
end PathPair
