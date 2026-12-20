import Conjectures.PathPairColor

namespace PathPair
open Finset Function
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [Fintype I] {b d n : ℕ} {f : I → X} {g : I → Y}

theorem batches (h : Cap f (b*b)) :
    ∃ a : I → Fin b, Cap (fun i => (f i,a i)) b := by
  have h' : Cap f (Fintype.card (Fin b × Fin b)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin]
  obtain ⟨l,hl⟩ := h'.index
  refine ⟨fun i => (l i).1, Cap.of_fin (u := fun i => (l i).2) ?_⟩
  intro i j e
  obtain ⟨r,t⟩ := Prod.mk.inj e
  obtain ⟨v,s⟩ := Prod.mk.inj r
  exact hl (Prod.ext v (Prod.ext s t))

private theorem transfer {l a : I → Fin b}
    (h : Injective (fun i => ((f i,l i),a i))) :
    Cap (fun i => (f i,a i)) b := by
  refine Cap.of_fin (u := l) ?_
  intro i j e
  obtain ⟨r,t⟩ := Prod.mk.inj e
  obtain ⟨v,s⟩ := Prod.mk.inj r
  exact h (Prod.ext (Prod.ext v t) s)

def Separate (f : I → X) (a l : I → Fin b) : Prop :=
  Injective fun i => (f i,a i,l i)

omit [Fintype I] in
theorem separate_of_inj {a l : I → Fin b}
    (h : Injective (fun i => ((f i,a i),l i))) : Separate f a l := by
  intro i j e
  obtain ⟨r,t⟩ := Prod.mk.inj e
  obtain ⟨v,s⟩ := Prod.mk.inj t
  exact h (Prod.ext (Prod.ext r v) s)

theorem advance {a : I → Fin b}
    (h : Cap (fun i => (f i,a i)) b) (u : Cap g (b*b)) :
    ∃ l : I → Fin b, Separate f a l ∧ Cap (fun i => (g i,l i)) b := by
  obtain ⟨_,w⟩ := batches u
  obtain ⟨l,hl,hr⟩ := color h w
  exact ⟨l,separate_of_inj hl,transfer hr⟩

theorem finish {a l : I → Fin b}
    (h : Cap (fun i => (f i,a i)) b) (u : Cap (fun i => (f i,l i)) b) :
    ∃ z : I → Fin b, Separate f a z ∧ Separate f z l := by
  obtain ⟨z,hz,hr⟩ := color h u
  refine ⟨z,separate_of_inj hz,?_⟩
  intro i j e
  obtain ⟨r,t⟩ := Prod.mk.inj e
  obtain ⟨v,s⟩ := Prod.mk.inj t
  exact hr (Prod.ext (Prod.ext r s) v)
end
end PathPair
