import Conjectures.CoverProductCut

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
variable (u : Cut V E r q d h A j R P M m i)
include u

theorem Cut.leftover (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) : ¬ Adj E x y := by
  have hp : (m-1)*r + (r+i) ≤ R.card := by
    have hc := u.rest.order
    have hm := u.rest.pos
    have hl := Nat.mul_le_mul_right r hm
    rw [one_mul] at hl
    rw [Nat.sub_mul,one_mul]
    omega
  obtain ⟨T,ht,hT⟩ := pack u.rest.sys u.rest.dense (Subset.refl R) (.inl hp)
  obtain ⟨B,hb,hc,_,hB⟩ := u.rest.choose hT ht
  have hs := u.sub
  have hur := u.core
  have ha := u.matching.2
  have hn := u.quotient
  have ha' : Disjoint A B := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hur (hb h2))).2 h1
  have hi := u.isolated
  have hc' : Covers (A ∪ B) E (q+1) := by
    rw [← hn,Nat.add_assoc]
    exact u.matching.1.add (hc.enlarge u.family)
  have hu : A ∪ B ⊆ V := union_subset hs (hb.trans (hur.trans sdiff_subset))
  have hz : P ⊆ V \ (A ∪ B) := by rw [hi];grind
  exact u.orig.independent hc' hu
    (by rw [card_union_of_disjoint ha',ha,hB,← hn,Nat.add_mul,Nat.add_assoc])
    (hz hx) (hz hy) hne

theorem Cut.inherit_pair (he : Adj M x y) : Adj E x y := by
  obtain ⟨e,he,hx,hy⟩ := he
  exact ⟨e,u.family he,hx,hy⟩

theorem Cut.limited (hx : x ∈ P) (he : e ∈ E) (hu : x ∈ e) :
    (e ∩ R).card < d := by
  by_contra! h
  obtain ⟨D,hd,hc⟩ := exists_subset_card_eq h
  have hr : D ⊆ R := hd.trans inter_subset_right
  obtain ⟨T,ht,hp,hh⟩ := u.rest.avoid hr hc.le
  have hl := u.core
  have h1 : Disjoint A T := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hl (ht h2))).2 h1
  have hv : Packed E r m T := ⟨hp.1.enlarge u.family,hp.2⟩
  have hw := u.matching.add hv h1
  rw [u.quotient] at hw
  have hy := u.orig.maximum hw (union_subset u.sub (ht.trans (hl.trans sdiff_subset))) he
  have hP := u.isolated
  rw [hP] at hx
  have hn : x ∉ D := fun h => (mem_sdiff.mp hx).2 (hr h)
  have hs : insert x D ⊆ e \ (A ∪ T) := by
    intro y h
    have h' : y ∈ T → y ∉ D := fun h => disjoint_left.mp hh h
    grind
  have := card_le_card hs
  rw [card_insert_of_notMem hn,hc] at this
  omega

end
end CoverProduct
