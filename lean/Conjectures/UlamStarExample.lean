import Conjectures.UlamCyclic

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples

variable [DecidableEq V] [Fintype X] {f : Fin 3 × X ↪ V}

def fixed (x : X) (p : X × X) : Fin 3 → X := ![x,p.1,p.2]

omit [Fintype X] in
theorem fixed_inj (x : X) : Injective (fixed x) :=
  fun _ _ h => Prod.ext (congrFun h 1) (congrFun h 2)

theorem common_point {x : X} {F : System V} (p : Equiv.Perm V)
    (h : ∀ e ∈ F, e.map p.toEmbedding ∈ family f (fixed x)) :
    ∃ v : V, ∀ e ∈ F, v ∈ e := by
  refine ⟨p.symm (f (0,x)),?_⟩
  intro e he
  have a : f (0,x) ∈ e.map p.toEmbedding := by
    obtain ⟨i,_,r⟩ := mem_image.mp (h _ he)
    rw [← r]
    exact edge_get.mpr rfl
  obtain ⟨y,hy,ay⟩ := mem_map.mp a
  rw [← ay]
  simpa using hy

theorem linear_count [AddCancelMonoid X] {v : V} {F : System V} {S : Finset V}
    (hf : Triple F) (hv : ∀ e ∈ F, v ∈ e) (hs : ∀ e ∈ F, e ⊆ S)
    (p : Equiv.Perm V) (h : ∀ e ∈ F, e.map p.toEmbedding ∈ family f cyclic) :
    F.card ≤ S.card := by
  have more (e : ↥F) : ∃ x ∈ e.val, x ≠ v := by
    have t := hf _ e.property
    exact exists_mem_ne (by omega) _
  choose w hw hn using more
  let g (e : ↥F) : ↥S := ⟨w e,hs _ e.property (hw e)⟩
  have inj : Injective g := by
    intro i j e
    have eq : w i = w j := congrArg Subtype.val e
    apply Subtype.ext
    apply Finset.map_injective p.toEmbedding
    exact cyclic_linear (h _ i.property) (h _ j.property)
      (mem_map_of_mem _ (hw i)) (mem_map_of_mem _ (hv _ i.property))
      (mem_map_of_mem _ (eq.symm ▸ hw j)) (mem_map_of_mem _ (hv _ j.property))
      (fun e => hn i (p.injective e))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj

end Examples
end
end Ulam
