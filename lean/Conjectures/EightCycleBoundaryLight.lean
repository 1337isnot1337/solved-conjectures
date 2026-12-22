import Conjectures.EightCycleBoundaryRare

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

def light (S : A → B → Prop) (t : ℕ) :=
  active S \ (large S 128 ∪ touched S (marked S t))

theorem lost (ht : 2 ≤ t) (s : Sparse S t) (s' : Sparse (flip S) t)
    (h : Hits R t E F) (sub : ∀ ⦃x b⦄, S x b → R x b) (g : Closed S)
    (size : (active (flip S)).card ≤ t^68)
    (few : (active (flip S)).card ≤ E*t^64) (edges : (arcs S).card ≤ t^69) :
    (active S).card ≤ (light S t).card + (E+F)*t^64 := by
  have a := (sparse_high s size).trans few
  have b := touched_few h sub g few (marked_size ht s' edges)
  have cover : active S ⊆ light S t ∪ (large S 128 ∪ touched S (marked S t)) := by
    intro x hx
    by_cases bad : x ∈ large S 128 ∪ touched S (marked S t)
    · exact mem_union_right _ bad
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,bad⟩)
  rw [add_mul]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl ((card_union_le _ _).trans (Nat.add_le_add a b))))

theorem light_deg (hx : x ∈ light S t) : (links S x).card ≤ 128 := by
  obtain ⟨act,no⟩ := mem_sdiff.mp hx
  exact le_of_not_gt fun h => no (mem_union_left _ (mem_filter.mpr ⟨act,h⟩))

theorem light_edge (hx : x ∈ light S t) (e : S x b) : b ∉ marked S t :=
  fun hb => (mem_sdiff.mp hx).2 (mem_union_right _ (mem_touched.mpr ⟨b,hb,e⟩))

def near (S : A → B → Prop) (t : ℕ) (x : A) :=
  (links S x \ marked S t).biUnion (links (flip S))

theorem near_iff : y ∈ near S t x ↔ ∃ b, S x b ∧ b ∉ marked S t ∧ S y b := by
  simp only [near,mem_biUnion,mem_sdiff,link_iff,and_assoc,flip]

theorem light_near (hx : x ∈ light S t) (f : S x b) (g : S y b) : y ∈ near S t x :=
  near_iff.mpr ⟨b,f,light_edge hx f,g⟩

theorem near_size (S : A → B → Prop) (t : ℕ) (x : A) :
    (near S t x).card ≤ (links S x).card*t^12 := by
  refine (card_biUnion_le_card_mul _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))
  intro b hb
  obtain ⟨e,un⟩ := mem_sdiff.mp hb
  exact le_of_not_gt fun h => un (mem_union_left _ (mem_filter.mpr
    ⟨right_live (link_iff.mp e),h⟩))

theorem near_live (hy : y ∈ near S t x) : y ∈ active S := by
  obtain ⟨_,_,_,e⟩ := near_iff.mp hy
  exact left_live e

end
end EightCycle.Boundary
