import Conjectures.CoverProductCross
import Conjectures.CoverProductThree

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Bad.first_limit (g : Bad V E r 1 d h) : h ≤ 1 := by
  have hn := g.order
  rw [one_mul] at hn
  by_contra! hh
  exact g.high (first_quotient g.sys g.dense hn g.large g.small hh)

theorem Cut.no_one (u : Cut V E r q d h A 1 R P M m 1) (hh : 2 ≤ h) : False := by
  have hn := u.excess
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < P.card)
  obtain ⟨e,he,hu⟩ := u.orig.sys.through (mem_sdiff.mp (u.part hx)).1
  obtain ⟨y,z,hy,hz,hneq⟩ := u.rest.boundary
  have ht := u.short hx hy he hu
  have hs := insert_subset hy.1.1 (insert_subset hz.1.1 (inter_subset_right : e ∩ R ⊆ R))
  have hi := card_insert_le y (insert z (e ∩ R))
  have hj := card_insert_le z (e ∩ R)
  obtain ⟨T,ht,hp,hd⟩ := u.rest.avoid hs (by omega)
  have hv : Packed E r m T := ⟨hp.1.enlarge u.family,hp.2⟩
  have ho := u.quotient
  obtain ⟨S,U,N,i,v⟩ := u.orig.cut hv (ht.trans (u.core.trans sdiff_subset))
    (by omega : m+1=q) le_rfl
  have hf : Disjoint e T := by
    refine disjoint_left.mpr fun _ h1 h2 => ?_
    exact disjoint_left.mp hd h2 (mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨h1,ht h2⟩)))
  have hy' := (mem_sdiff.mp (u.core hy.1.1)).1
  have hz' := (mem_sdiff.mp (u.core hz.1.1)).1
  exact u.switch v v.rest.first_limit hx (v.live he hf hu) hy hz hneq
    (mem_sdiff.mpr ⟨hy',fun h => disjoint_left.mp hd h (by simp)⟩)
    (mem_sdiff.mpr ⟨hz',fun h => disjoint_left.mp hd h (by simp)⟩)

end
end CoverProduct
