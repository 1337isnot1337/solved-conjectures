import Conjectures.EightCycleEvents

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

variable [DecidableEq C] {a : C × C}

def replace (f : C → X) (a : C × C) (x : X × X) := update (update f a.1 x.1) a.2 x.2

def read (f : C → X) (a : C × C) := (f a.1, f a.2)

def exchange (a : C × C) (s : (C → X) × (X × X)) := (replace s.1 a s.2,read s.1 a)

theorem involution (h : a.1 ≠ a.2) : Involutive (exchange (X:=X) a) := by
  rintro ⟨f,⟨x,y⟩⟩
  apply Prod.ext
  · change replace (replace f a (x,y)) a (read f a) = f
    unfold replace read
    dsimp only
    rw [update_comm h.symm, update_idem,update_idem,update_eq_self,update_eq_self]
  · exact Prod.ext (by simp [exchange,read,replace,h]) (by simp [exchange,read,replace])

theorem other (f : C → X) (x : X × X) {b : C × C} (h : ¬conflicts b a) :
    read (replace f a x) b = read f b := by
  unfold conflicts at h
  push Not at h
  simp [read,replace,h.1,h.2.1,h.2.2.1,h.2.2.2]

def constraints (E : X × X → Prop) (S : Finset (C × C)) (f : C → X) :=
  ∀ a ∈ S, E (read f a)

variable [Fintype C] [Fintype X]

theorem change_pair (E : X × X → Prop) {S : Finset (C × C)}
    (ha : a ∉ S) (h : Matching (insert a S)) :
    (event (constraints E (insert a S))).card * (Fintype.card X)^2 ≤
      (event (constraints E S)).card * (event E).card := by
  have hne := h.1 a (mem_insert_self _ _)
  have hc : Set.MapsTo (exchange (X:=X) a)
      (↑(event (constraints E (insert a S)) ×ˢ (univ : Finset (X × X))) : Set _)
      (↑(event (constraints E S) ×ˢ event E) : Set _) := by
    rintro ⟨f,x⟩ hf
    have he := mem_event.mp (mem_product.mp hf).1
    refine mem_product.mpr ⟨mem_event.mpr ?_,mem_event.mpr (he a (mem_insert_self _ _))⟩
    intro b hb
    have ht : ¬conflicts b a := by
      intro hd
      have he := h.2 b (mem_insert_of_mem hb) a (mem_insert_self _ _) hd
      exact ha (he ▸ hb)
    change E (read (replace f a x) b)
    rw [other f x ht]
    exact he b (mem_insert_of_mem hb)
  have hi := card_le_card_of_injOn _ hc (involution hne).injective.injOn
  rwa [card_product,card_product,card_univ,Fintype.card_prod,← sq] at hi

end
end EightCycle.Shifts
