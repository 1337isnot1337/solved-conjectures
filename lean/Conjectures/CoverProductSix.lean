import Conjectures.CoverProductNoSupply

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

/-- Deleting an edge away from two overlapping edges forces a six-clique. -/
theorem Bad.six (g : Bad V E 4 2 2 1) :
    ∃ A ∈ E, ∃ C P M, Cut V E 4 2 2 1 A 1 C P M 1 0 := by
  by_contra hn
  apply g.crowded
  intro B D hb hd hi
  have hl := card_union_add_card_inter B D
  rw [g.sys.uniform hb,g.sys.uniform hd] at hl
  have hv := card_sdiff_add_card_eq_card (union_subset (g.sys.inside hb) (g.sys.inside hd))
  have ho := g.order
  obtain ⟨A,ha,hs⟩ := g.dense (V \ (B ∪ D)) sdiff_subset (by omega)
  obtain ⟨C,P,M,i,u⟩ := g.cut (g.sys.one ha) (g.sys.inside ha) (by decide : 1+1=2) le_rfl
  have he := u.excess
  have h : i = 1 := by
    by_contra h'
    have h0 : i = 0 := by omega
    subst i
    exact hn ⟨A,ha,C,P,M,u⟩
  subst i
  exact u.rest.sparse (u.mem.mpr ⟨hb,disjoint_left.mpr (by grind)⟩)
    (u.mem.mpr ⟨hd,disjoint_left.mpr (by grind)⟩) hi

variable {p : α} (u : Cut V E 4 2 2 1 A 1 C P M 1 0)
include u

theorem Cut.six_out (hp : p ∈ P) (he : e ∈ E) (hu : p ∈ e) :
    ∃ c ∈ C, e ⊆ insert c (insert p A) := by
  have hn := u.rest.order
  have hl := u.limited hp he hu
  have hv := u.orig.sys.inside he
  have hs := u.all
  have hi := u.excess
  have hP : P = {p} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp)
    (by rw [card_singleton];omega)).symm
  rw [hP] at hs
  by_cases hh : (e ∩ C).Nonempty
  · obtain ⟨c,hc⟩ := hh
    have ho : e ∩ C = {c} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc)
      (by rw [card_singleton];omega)).symm
    refine ⟨c,(mem_inter.mp hc).2,?_⟩
    intro x hx
    by_cases hx' : x ∈ C
    · have heq : x ∈ ({c} : Finset α) := ho ▸ mem_inter.mpr ⟨hx,hx'⟩
      exact mem_insert.mpr (.inl (mem_singleton.mp heq))
    grind
  obtain ⟨c,hc⟩ := card_pos.mp (by omega : 0 < C.card)
  refine ⟨c,hc,?_⟩
  intro x hx
  have hh' : x ∉ C := fun h => hh ⟨x,mem_inter.mpr ⟨hx,h⟩⟩
  grind

theorem Cut.six_erase (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    C \ {x,y} ∈ E := by
  apply u.clique.edge sdiff_subset
  have hh : ({x,y} : Finset α) ⊆ C := by grind
  have hc := card_sdiff_add_card_eq_card hh
  rw [card_insert_of_notMem (by simpa using hne),card_singleton] at hc
  have ho := u.rest.order
  omega

end
end CoverProduct
