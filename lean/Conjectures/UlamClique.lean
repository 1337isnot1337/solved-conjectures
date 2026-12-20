import Conjectures.UlamParts

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples

variable [DecidableEq V] [Fintype X] [Fintype Y] {f : Fin 3 × (X × Y) ↪ V}

def block (p : X × Y × Y × Y) : Fin 3 → X × Y :=
  fun j => (p.1,![p.2.1,p.2.2.1,p.2.2.2] j)

omit [Fintype X] [Fintype Y] in
theorem block_inj : Injective (block (X := X) (Y := Y)) := by
  intro i j h
  obtain ⟨e,u⟩ := Prod.mk.inj (congrFun h 0)
  exact Prod.ext e (Prod.ext u (Prod.ext (Prod.mk.inj (congrFun h 1)).2
    (Prod.mk.inj (congrFun h 2)).2))

theorem confined {F : System V} {v : V} (p : Equiv.Perm V) (hv : ∀ e ∈ F, v ∈ e)
    (h : ∀ e ∈ F, e.map p.toEmbedding ∈ family f block) :
    ∃ S : Finset V, S.card ≤ 3*Fintype.card Y ∧ ∀ e ∈ F, e ⊆ S := by
  by_cases hf : F.Nonempty
  · obtain ⟨e,he⟩ := hf
    obtain ⟨a,_,ha⟩ := mem_image.mp (h _ he)
    have center (g : Finset V) (hg : g ∈ F) : p v ∈ g.map p.toEmbedding :=
      mem_map_of_mem _ (hv g hg)
    have shared := center _ he
    rw [← ha] at shared
    obtain ⟨i,_,hi⟩ := mem_image.mp shared
    let s (l : Fin 3 × Y) := p.symm (f (l.1,a.1,l.2))
    refine ⟨univ.image s,card_image_le.trans ?_,?_⟩
    · rw [card_univ,Fintype.card_prod,Fintype.card_fin]
    intro g hg w hw
    obtain ⟨b,_,hb⟩ := mem_image.mp (h _ hg)
    have pv := center _ hg
    rw [← hb,← hi] at pv
    have same : block a i = block b i := edge_get.mp pv
    have eq := congrArg Prod.fst same
    change a.1 = b.1 at eq
    have pw : p w ∈ edge f (block b) := hb.symm ▸ mem_map_of_mem p.toEmbedding hw
    obtain ⟨j,_,hj⟩ := mem_image.mp pw
    refine mem_image.mpr ⟨(j,(block b j).2),mem_univ _,?_⟩
    change p.symm (f (j,a.1,(block b j).2)) = w
    rw [eq]
    exact (congrArg p.symm hj).trans (p.symm_apply_apply _)
  exact ⟨∅,by simp,fun e he => (hf ⟨e,he⟩).elim⟩

end Examples
end
end Ulam
