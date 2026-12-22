import Conjectures.Erdos1032UpperPropagation

namespace Erdos1032.Upper
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {n d k : ℕ} {G : SimpleGraph (Fin n)}

variable {I J K : Finset (ID n)} {f : ID n → Paint n}
    {S A : Finset (Fin n)} {p : Paint n} {x y : Fin n}
    {D : Finset (ID n) → Prop}

structure Closed (G : SimpleGraph (Fin n)) (I : Finset (ID n)) (f : ID n → Paint n)
    (S A : Finset (Fin n)) (p : Paint n) : Prop where
  sub : A ⊆ S
  valid : Valid G I f A p
  cross : ∀ x ∈ A, ∀ y ∈ S, y ∉ A → G.Adj x y → p x ∉ palette I f y
  binary : ∀ y ∈ S, y ∉ A → (palette I f y).card = 2

theorem Forced.close (h : Forced I f D S A p) (e : Errors G I f)
    (c : Compatible I D) : ∃ B, A ⊆ B ∧ ∃ q, Closed G I f S B q := by
  let T := (S.powerset).filter fun B => A ⊆ B ∧ ∃ q, Forced I f D S B q
  have ne : T.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr h.sub,Subset.refl _,p,h⟩⟩
  obtain ⟨B,hB,mx⟩ := exists_max_image T Finset.card ne
  obtain ⟨_,l,q,k⟩ := mem_filter.mp hB
  refine ⟨B,l,q,k.sub,k.valid e c,?_,k.binary⟩
  intro x hx y hy out adj col
  obtain ⟨r,w⟩ := k.grow e c hx hy out adj col
  have t := mx (insert y B) (mem_filter.mpr ⟨mem_powerset.mpr w.sub,
    l.trans (subset_insert _ _),r,w⟩)
  rw [card_insert_of_notMem out] at t
  omega

theorem Closed.join {q : Paint n} (h : Closed G I f S A p)
    (g : Valid G I f (S \ A) q) : ∃ r, Valid G I f S r := by
  refine ⟨fun x => if x ∈ A then p x else q x,?_,?_⟩
  · intro x hx
    dsimp
    split
    · next a => exact h.valid.1 _ a
    next a => exact g.1 _ (mem_sdiff.mpr ⟨hx,a⟩)
  intro x hx y hy e
  dsimp
  split_ifs with l b b
  · exact h.valid.2 _ l _ b e
  · exact fun eq => h.cross _ l _ hy b e
      (eq.symm ▸ g.1 y (mem_sdiff.mpr ⟨hy,b⟩))
  · exact fun eq => h.cross _ b _ hx l e.symm
      (eq ▸ g.1 x (mem_sdiff.mpr ⟨hx,l⟩))
  exact g.2 _ (mem_sdiff.mpr ⟨hx,l⟩) _ (mem_sdiff.mpr ⟨hy,b⟩) e

end
end Erdos1032.Upper
