import Conjectures.Erdos1032UpperDefs

namespace Erdos1032.Upper
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {n d k : ℕ} {G : SimpleGraph (Fin n)}

variable {I J K : Finset (ID n)} {f : ID n → Paint n}
    {S A : Finset (Fin n)} {p : Paint n} {x y : Fin n}
    {D : Finset (ID n) → Prop}

/-- A seed is a subfamily of witnesses agreeing on one initial choice.
Two seeds are compatible when the witnesses satisfying both outnumber
the total possible propagation errors, including one disputed edge. -/
structure Compatible (I : Finset (ID n)) (D : Finset (ID n) → Prop) : Prop where
  sub : ∀ J, D J → J ⊆ I
  many : ∀ J, D J → ∀ K, D K → 4*n+2 < (J ∩ K).card

structure Forced (I : Finset (ID n)) (f : ID n → Paint n)
    (D : Finset (ID n) → Prop) (S A : Finset (Fin n)) (p : Paint n) : Prop where
  sub : A ⊆ S
  legal : ∀ x ∈ A, p x ∈ palette I f x
  cause : ∀ x ∈ A, ∃ J, D J ∧ (J.filter fun i => f i x ≠ p x).card ≤ 2*A.card
  binary : ∀ y ∈ S, y ∉ A → (palette I f y).card = 2

theorem Forced.valid (h : Forced I f D S A p)
    (e : Errors G I f) (c : Compatible I D) : Valid G I f A p := by
  refine ⟨h.legal,?_⟩
  intro x hx y hy adj eq
  obtain ⟨J,a,j⟩ := h.cause x hx
  obtain ⟨K,b,k⟩ := h.cause y hy
  have cover : J ∩ K ⊆ ((J.filter fun i => f i x ≠ p x) ∪
      (K.filter fun i => f i y ≠ p y)) ∪ (I.filter fun i => f i x = f i y) := by
    intro i hi
    obtain ⟨l,r⟩ := mem_inter.mp hi
    by_cases q : f i x = p x
    · by_cases w : f i y = p y
      · exact mem_union_right _ (mem_filter.mpr ⟨c.sub _ a l,q.trans (eq.trans w.symm)⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨r,w⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨l,q⟩))
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add j k)) (e _ _ adj)))
  have := c.many _ a _ b
  have := at_most A
  omega

theorem Forced.grow (h : Forced I f D S A p)
    (e : Errors G I f) (c : Compatible I D) (hx : x ∈ A)
    (hy : y ∈ S) (fresh : y ∉ A) (adj : G.Adj x y)
    (mem : p x ∈ palette I f y) :
    ∃ q, Forced I f D S (insert y A) q := by
  have two := h.binary _ hy fresh
  have rem : ((palette I f y).erase (p x)).card = 1 := by
    rw [card_erase_of_mem mem,two]
  obtain ⟨b,eq⟩ := card_eq_one.mp rem
  have hb : b ∈ palette I f y := erase_subset _ _ (by rw [eq]; exact mem_singleton_self _)
  let q := Function.update p y b
  have same (u) (hu : u ∈ A) : q u = p u :=
    Function.update_of_ne (fun k : u = y => fresh (k ▸ hu)) _ _
  have new : q y = b := Function.update_self _ _ _
  refine ⟨q,insert_subset_iff.mpr ⟨hy,h.sub⟩,?_,?_,?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|ha
    · rwa [new]
    rw [same u ha]
    exact h.legal u ha
  · intro u hu
    rw [card_insert_of_notMem fresh]
    rcases mem_insert.mp hu with eqy|ha
    · subst y
      obtain ⟨J,g,j⟩ := h.cause x hx
      refine ⟨J,g,?_⟩
      have cover : (J.filter fun i => f i u ≠ q u) ⊆
          (J.filter fun i => f i x ≠ p x) ∪ (I.filter fun i => f i x = f i u) := by
        intro i hi
        obtain ⟨l,k⟩ := mem_filter.mp hi
        have m := c.sub _ g l
        by_cases z : f i x = p x
        · refine mem_union_right _ (mem_filter.mpr ⟨m,?_⟩)
          by_contra ne
          have out : f i u ≠ p x := fun w => ne (z.trans w.symm)
          have w := mem_erase.mpr ⟨out,avail m f u⟩
          rw [eq,mem_singleton] at w
          exact k (w.trans new.symm)
        exact mem_union_left _ (mem_filter.mpr ⟨l,z⟩)
      exact (card_le_card cover).trans ((card_union_le _ _).trans
        ((Nat.add_le_add j (e _ _ adj)).trans (by omega)))
    rw [same u ha]
    obtain ⟨J,m,l⟩ := h.cause u ha
    exact ⟨J,m,by omega⟩
  exact fun _ m g => h.binary _ m (fun w => g (mem_insert_of_mem w))

end
end Erdos1032.Upper
