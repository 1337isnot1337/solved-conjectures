import Conjectures.CoverProductAlternatives

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
variable (u : Cut V E r q d h A j R P M m 1)
include u

theorem Cut.skip (hx : x ∈ P) (hy : Choice R M m y) (he : e ∈ E)
    (hu : x ∈ e) : y ∉ e := fun h => u.far hx hy.2 ⟨e,he,hu,h⟩

theorem Cut.short (hx : x ∈ P) (hy : Choice R M m y) (he : e ∈ E)
    (hu : x ∈ e) : (e ∩ R).card + 2 ≤ d := by
  have hn := u.limited hx he hu
  by_contra! h
  have hyv := hy.1.1
  have hy' := u.skip hx hy he hu
  have hd : insert y (e ∩ R) ⊆ R := insert_subset hyv inter_subset_right
  have hc : (insert y (e ∩ R)).card = d := by
    rw [card_insert_of_notMem (by grind)]
    omega
  obtain ⟨T,ht,hp,hj⟩ := u.rest.avoid hd hc.le
  have hk := u.core
  have has : Disjoint A T := disjoint_left.mpr fun _ ha ht' => (mem_sdiff.mp (hk (ht ht'))).2 ha
  have hY : y ∉ T := fun h' => disjoint_left.mp hj h' (mem_insert_self _ _)
  have hT : Disjoint T (e ∩ R) := hj.mono_right (subset_insert _ _)
  have ha := u.matching.add (show Packed E r m T from ⟨hp.1.enlarge u.family,hp.2⟩) has
  rw [u.quotient] at ha
  have hs := union_subset u.sub (ht.trans (hk.trans sdiff_subset))
  have hr := u.rest.order
  have hl := hp.2
  have h1 := card_union_of_disjoint hT
  have h2 := card_sdiff_add_card_eq_card (union_subset ht (inter_subset_right : e ∩ R ⊆ R))
  obtain ⟨z,hz,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y} : Finset α).card < (R \ (T ∪ (e ∩ R))).card by rw [card_singleton];omega)
  have hZ := hk (mem_sdiff.mp hz).1
  have hY' := hk hyv
  have hm := u.orig.maximum ha hs he
  have hi := u.isolated
  rw [hi] at hx
  have hx' : x ∉ e ∩ R := by grind
  have hL : insert x (e ∩ R) ⊆ e \ (A ∪ T) := by
    intro w hw
    have : w ∈ T → w ∉ e ∩ R := fun h' => disjoint_left.mp hT h'
    grind
  have h3 := card_le_card hL
  rw [card_insert_of_notMem hx'] at h3
  have h4 := card_union_add_card_inter e (A ∪ T)
  have h5 := card_sdiff_add_card_inter e (A ∪ T)
  have h6 := ha.2
  have hyz := hy.1.2 z (mem_sdiff.mp hz).1
  exact u.orig.independent (ha.1.extend he) (union_subset (u.orig.sys.inside he) hs)
    (by omega) (by grind) (by grind) (show y ≠ z by grind) (u.inherit_pair hyz)

end
end CoverProduct
