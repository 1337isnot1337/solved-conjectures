import Conjectures.KitaevSwitch

/-!
# Growth through matched labels in reverse removal order

Mark the independent letters in the current suffix. A matching may pair two exterior
vertices, but the mate of every neighbor of a marked letter is marked.
This rule persists as the current tree absorbs available matched pairs.
-/

namespace KitaevTours.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type*} {G H : SimpleGraph V}
    {X Y A B K R P Q : Finset V} {D : SemiTransitive G}

/-- Restrict the allowed matching edges. Edges outside the independent
set and its neighborhood remain available. -/
def available (G : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (∀ a ∈ X, G.Adj a x → y ∈ X) ∧ (∀ a ∈ X, G.Adj a y → x ∈ X)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem available_le : available G X ≤ G := fun _ _ h => h.1

theorem crossing_available (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) (ax : A ⊆ X) :
    crossing G A ≤ available G X := by
  intro x y h
  refine ⟨h.1,?_,?_⟩
  · exact fun a ha e => ax (h.2.resolve_left fun hx => ind a ha x (ax hx) e)
  exact fun a ha e => ax (h.2.resolve_right fun hy => ind a ha y (ax hy) e)

/-- Work in a region containing the complete neighborhood of each
marked letter that is still in the region. -/
structure Region (G H : SimpleGraph V) (X Y : Finset V) : Prop where
  independent : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y
  closed : ∀ x ∈ X, x ∈ Y → ∀ y, G.Adj x y → y ∈ Y
  safe : H ≤ available G X
  cross : crossing G X ≤ H

variable [DecidableEq V]

theorem Grown.label (tree : Grown G R A B) {t : V} (ht : t ∈ B) :
    ∃ a ∈ A, G.Adj a t := by
  induction tree with
  | roots => simp at ht
  | branch _ ha _ _ edge _ ih =>
    rcases mem_insert.mp ht with rfl|h
    · exact ⟨_,mem_insert_of_mem ha,edge⟩
    obtain ⟨x,hx,e⟩ := ih h
    exact ⟨x,mem_insert_of_mem hx,e⟩

theorem Grown.apart (tree : Grown G R A B)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) (ax : A ⊆ X) : Disjoint X B := by
  refine disjoint_left.mpr fun t hx ht => ?_
  obtain ⟨a,ha,e⟩ := tree.label ht
  exact ind a (ax ha) t hx e

/-- Vertices in K are reserved for the existing tours. The forest and
the matching occupy the rest of the current region. -/
structure Active (G H : SimpleGraph V) (X Y K R A B : Finset V) : Prop where
  tree : Grown G R A B
  marked : A ⊆ X
  inside : A ∪ B ⊆ Y
  free : Disjoint K (A ∪ B)
  paired : ∃ f, MatchingOn H (Y \ (K ∪ (A ∪ B))) f

namespace Active

private theorem extend {a t : V} (h : Active G H X Y K R A B) (zone : Region G H X Y)
    (ha : a ∈ A) (edge : G.Adj a t) (outside : t ∉ K ∪ B) :
    ∃ b, b ∉ A ∧ Active G H X Y K R (insert b A) (insert t B) := by
  obtain ⟨m,matching⟩ := h.paired
  have marked := h.marked ha
  have ty := zone.closed a marked (h.inside (mem_union_left _ ha)) t edge
  have nx : t ∉ X := fun ht => zone.independent a marked t ht edge
  have nb : t ∉ B := fun ht => outside (mem_union_right _ ht)
  have nk : t ∉ K := fun ht => outside (mem_union_left _ ht)
  have ht : t ∈ Y \ (K ∪ (A ∪ B)) := by
    have na : t ∉ A := fun ht => nx (h.marked ht)
    simp [na,nb,nk,ty]
  obtain ⟨hb,_,e⟩ := matching t ht
  obtain ⟨by',free⟩ := mem_sdiff.mp hb
  have na : m t ∉ A := fun h => free (mem_union_right _ (mem_union_left _ h))
  have bx : m t ∈ X := (zone.safe e).2.1 a marked edge
  have eq : insert (m t) A ∪ insert t B = insert t (insert (m t) (A ∪ B)) := by
    ext v
    simp only [mem_union,mem_insert]
    tauto
  refine ⟨m t,na,h.tree.branch ha na nb edge (zone.safe e).1,insert_subset bx h.marked,?_,?_,m,?_⟩
  · rw [eq]
    exact insert_subset ty (insert_subset by' h.inside)
  · rw [eq]
    exact disjoint_insert_right.mpr ⟨nk,disjoint_insert_right.mpr
      ⟨fun h => free (mem_union_left _ h),h.free⟩⟩
  have rem : Y \ (K ∪ (insert (m t) A ∪ insert t B)) =
      (Y \ (K ∪ (A ∪ B))) \ {t,m t} := by
    rw [eq]
    ext v
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]
    tauto
  rw [rem]
  exact OpenList.remove_pair matching ht

/-- Continue the forest through matched labels until every neighbor
is a label of the extended forest or belongs to a specified tour. -/
theorem regrow (h : Active G H X Y K R A B) (zone : Region G H X Y) :
    ∃ P Q, A ⊆ P ∧ B ⊆ Q ∧ Active G H X Y K R P Q ∧
      ∀ a ∈ P, ∀ t, G.Adj a t → t ∈ K ∪ Q := by
  let ok (P : Finset V) := A ⊆ P ∧ ∃ Q, B ⊆ Q ∧ Active G H X Y K R P Q
  let sets := Y.powerset.filter ok
  have mem {P} (hp : ok P) : P ∈ sets := by
    obtain ⟨Q,_,active⟩ := hp.2
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_union_left.trans active.inside),hp⟩
  obtain ⟨P,hp,largest⟩ := sets.exists_max_image card
    ⟨A,mem ⟨Subset.rfl,B,Subset.rfl,h⟩⟩
  obtain ⟨ap,Q,bq,active⟩ := (mem_filter.mp hp).2
  refine ⟨P,Q,ap,bq,active,?_⟩
  intro a ha t edge
  by_contra outside
  obtain ⟨b,fresh,more⟩ := active.extend zone ha edge outside
  have le := largest (insert b P)
    (mem ⟨ap.trans (subset_insert _ _),_,bq.trans (subset_insert _ _),more⟩)
  rw [card_insert_of_notMem fresh] at le
  omega

end Active
end
end KitaevTours.Surplus
