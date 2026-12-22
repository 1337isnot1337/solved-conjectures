import Conjectures.CoverProductShort

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
variable (u : Cut V E r q d h A 1 R P M m 1)
include u

theorem Cut.cross (v : Cut V E r q d h T m S U N 1 i) (hi : i ≤ 1)
    (hx : x ∈ P) (hx' : x ∈ S) (hy : Choice R M m y) (hy' : y ∈ U)
    (hz : Choice R M m z) (hz' : z ∈ S) : False := by
  have hxz : Apart S N x z := by
    have hn := u.far hx hz.2
    refine ⟨hx',hz',?_,fun h => hn (v.inherit_pair h)⟩
    exact fun he => disjoint_left.mp u.empty hz.1.1 (he ▸ hx)
  obtain ⟨h1,hd,_⟩ := v.rest.miss_pair hi hxz
  subst i
  have hs := v.rest.order
  rw [one_mul] at hs
  have ha := u.matching.2
  rw [one_mul] at ha
  have hr := u.orig.large
  have h2 := card_insert_le x (insert z A)
  have h3 := card_insert_le z A
  obtain ⟨w,hw,ho⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x (insert z A)).card < S.card by omega)
  have hc := hxz.all_loose v.rest hw (by grind) (by grind)
  have hwp : w ∉ P := by
    intro hp
    exact u.leftover hp hx (by grind) (v.inherit_pair (hc.1.2 x hx'))
  have hs' := (mem_sdiff.mp (v.core hw)).1
  rw [u.all] at hs'
  have hwr : w ∈ R := by grind
  exact v.far hy' hc.2 (u.inherit_pair (hy.1.2 w hwr))

theorem Cut.switch (v : Cut V E r q d h T m S U N 1 i) (hi : i ≤ 1)
    (hx : x ∈ P) (hx' : x ∈ S) (hy : Choice R M m y) (hz : Choice R M m z)
    (hneq : y ≠ z) (hy' : y ∈ V \ T) (hz' : z ∈ V \ T) : False := by
  have hyz := u.inherit_pair (hy.1.2 z hz.1.1)
  by_cases hY : y ∈ S
  · by_cases hZ : z ∈ S
    · have hxy : Apart S N x y := by
        refine ⟨hx',hY,?_,fun h => u.far hx hy.2 (v.inherit_pair h)⟩
        exact fun he => disjoint_left.mp u.empty hy.1.1 (he ▸ hx)
      have hn : x ≠ z := fun he => disjoint_left.mp u.empty hz.1.1 (he ▸ hx)
      have hu := (v.rest.miss_pair hi hxy).2.2 _ (rest_mem.mpr ⟨hZ,hn.symm,hneq.symm⟩)
      exact u.far hx hz.2 (v.inherit_pair (hu.2 x hx')).symm
    exact u.cross v hi hx hx' hz (by rw [v.isolated];exact mem_sdiff.mpr ⟨hz',hZ⟩) hy hY
  have hu : y ∈ U := by rw [v.isolated];exact mem_sdiff.mpr ⟨hy',hY⟩
  by_cases hZ : z ∈ S
  · exact u.cross v hi hx hx' hy hu hz hZ
  exact v.leftover hu (by rw [v.isolated];exact mem_sdiff.mpr ⟨hz',hZ⟩) hneq hyz

end
end CoverProduct
