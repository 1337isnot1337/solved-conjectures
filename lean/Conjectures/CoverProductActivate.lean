import Conjectures.CoverProductSix

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

variable {p : α} (u : Cut V E 4 2 2 1 A 1 C P M 1 0)
include u

/-- If p is supported after deleting F, the induced system has no
distinct edges sharing a triple. Otherwise the two-clique obstruction
applies. -/
theorem Cut.activate (ha : A ∈ E) (hp : p ∈ P) (hf : F ∈ E) (hs : F ⊆ C)
    (he : e ∈ E) (hpe : p ∈ e) (hd : Disjoint e F) :
    ∃ R N S, Cut V E 4 2 2 1 F 1 R S N 1 1 ∧ A ∈ N ∧ p ∈ R := by
  have g := u.orig
  obtain ⟨R,S,N,i,v⟩ := g.cut (g.sys.one hf) (g.sys.inside hf) (by decide : 1+1=2) le_rfl
  have hx := v.live he hd hpe
  have hy : Disjoint A F := by
    have hh := u.core
    exact disjoint_left.mpr (by grind)
  have hi := v.excess
  have ho : i = 1 := by
    by_contra h
    have hz : i = 0 := by omega
    subst i
    have hl := v.clique.mono (insert_subset hx (v.live ha hy))
    exact (u.make_parts hp hl).wide g.forced (by decide) (by decide)
  subst i
  exact ⟨R,N,S,v,v.mem.mpr ⟨ha,hy⟩,hx⟩

theorem Cut.abundant (ha : A ∈ E) (hp : p ∈ P) (hx : x ∈ C) :
    2 ≤ (supply E A p x).card := by
  have hh := u.core
  have hh' := u.part
  have hh'' := u.isolated
  obtain ⟨e,he,hpe⟩ := u.orig.sys.through (mem_sdiff.mp (u.part hp)).1
  obtain ⟨c,hc,hec⟩ := u.six_out hp he hpe
  have hl := u.rest.order
  obtain ⟨y,hy,hxy,hs⟩ : ∃ y ∈ C, x ≠ y ∧ (c = x ∨ c = y) := by
    by_cases h : x = c
    · have := card_erase_add_one hx
      obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (C.erase x).card)
      exact ⟨y,(mem_erase.mp hy).2,(mem_erase.mp hy).1.symm,.inl h.symm⟩
    exact ⟨c,hc,h,.inr rfl⟩
  have hf := u.six_erase hx hy hxy
  obtain ⟨R,N,S,v,hA,hp'⟩ := u.activate ha hp hf sdiff_subset he hpe
    (disjoint_left.mpr (by grind))
  have hv : x ∈ R := by
    have hu := v.all
    have ht := v.excess
    have hz : S = ∅ := card_eq_zero.mp (by omega)
    rw [hz] at hu
    grind
  exact v.rest.sparse.two_pairs v.rest.sys v.rest.dense hA hp' hv
    (mem_sdiff.mp (hh' hp)).2 (mem_sdiff.mp (hh hx)).2 (by grind) v.family

end
end CoverProduct
