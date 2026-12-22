import Conjectures.EightCycleBoundaryClosed

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

def rect (R : A → B → Prop) (U : Finset A) (V : Finset B) :=
  (U ×ˢ V).filter fun p => R p.1 p.2

omit [Fintype A] [Fintype B] in
theorem mem_rect {p : A × B} : p ∈ rect S U V ↔ p.1 ∈ U ∧ p.2 ∈ V ∧ S p.1 p.2 := by
  simp only [rect,mem_filter,mem_product,and_assoc]

omit [Fintype A] [Fintype B] in
theorem Sparse.sub (s : Sparse R t) (sub : ∀ ⦃a b⦄, S a b → R a b) : Sparse S t := by
  intro U V size
  refine le_trans (card_le_card ?_) (s U V size)
  intro p hp
  obtain ⟨m,e⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨m,sub e⟩

omit [Fintype A] in
theorem rect_card (S : A → B → Prop) (U : Finset A) (V : Finset B) :
    (rect S U V).card = ∑ a ∈ U, (links S a ∩ V).card := by
  unfold rect
  rw [card_filter,sum_product]
  refine sum_congr rfl (fun a _ => ?_)
  have eq : V.filter (S a) = links S a ∩ V := by ext b; simp [and_comm]
  rw [← eq,card_filter]

theorem left_live (e : S x b) : x ∈ active S := active_iff.mpr ⟨b,e⟩
theorem right_live (e : S x b) : b ∈ active (flip S) := active_iff.mpr ⟨x,e⟩

theorem active_rect (S : A → B → Prop) : rect S (active S) (active (flip S)) = arcs S := by
  ext p
  rw [mem_rect,arc_iff]
  exact ⟨fun h => h.2.2,fun e => ⟨left_live e,right_live e,e⟩⟩

theorem links_active (S : A → B → Prop) (x : A) : links S x ⊆ active (flip S) :=
  fun _ h => right_live (link_iff.mp h)

theorem sum_links (S : A → B → Prop) :
    ∑ x ∈ active S, (links S x).card = (arcs S).card := by
  rw [← active_rect,rect_card]
  exact sum_congr rfl fun x _ => by rw [inter_eq_left.mpr (links_active S x)]

theorem sum_links_le (S : A → B → Prop) (U : Finset A) :
    ∑ x ∈ U, (links S x).card ≤ (arcs S).card := by
  have sub : rect S U univ ⊆ arcs S := fun _ h => arc_iff.mpr (mem_rect.mp h).2.2
  have h := card_le_card sub
  simpa only [rect_card,inter_univ] using h

end
end EightCycle.Boundary
