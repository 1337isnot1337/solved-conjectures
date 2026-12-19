import Conjectures.CoverProductBad

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Bad.extend_pack (g : Bad V E r q d h) (hp : Packed E r j A)
    (ha : A ⊆ V) (hs : X ⊆ V) (hd : Disjoint A X) (hj : j ≤ q) (hc : X.card ≤ d) :
    ∃ B ⊆ V, Packed E r q B ∧ A ⊆ B ∧ Disjoint B X := by
  have hn := g.order
  have h1 := card_sdiff_add_card_eq_card (union_subset ha hs)
  rw [card_union_of_disjoint hd,hp.2] at h1
  have h2 : (q-j)*r+h ≤ (V \ (A ∪ X)).card := by
    have := Nat.mul_le_mul_right r hj
    rw [Nat.sub_mul]
    omega
  obtain ⟨T,ht,hT⟩ := packing g.sys g.dense sdiff_subset h2
  have hd' : Disjoint A T := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (ht hy)).2 (mem_union_left _ hx)
  have hd'' : Disjoint T X := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (ht hx)).2 (mem_union_right _ hy)
  have hb := hp.add hT hd'
  rw [Nat.add_sub_of_le hj] at hb
  exact ⟨A ∪ T,union_subset ha (ht.trans sdiff_subset),hb,subset_union_left,
    disjoint_union_left.mpr ⟨hd,hd''⟩⟩

theorem Bad.grow (g : Bad V E r q d h) (hp : Packed E r j A)
    (ha : A ⊆ V) (hj : j ≤ q) : ∃ B ⊆ V, Packed E r q B ∧ A ⊆ B := by
  obtain ⟨B,hb,ht,hd,_⟩ := g.extend_pack hp ha (empty_subset V) (by simp) hj (by simp)
  exact ⟨B,hb,ht,hd⟩

theorem Bad.avoid (g : Bad V E r q d h) (hs : X ⊆ V) (hc : X.card ≤ d) :
    ∃ B ⊆ V, Packed E r q B ∧ Disjoint B X := by
  obtain ⟨B,hb,ht,_,hd⟩ := g.extend_pack (pack_zero _ _) (empty_subset V) hs
    (by simp) (Nat.zero_le _) hc
  exact ⟨B,hb,ht,hd⟩

theorem Bad.choose (g : Bad V E r q d h) (hp : Packed E r q A) (ha : A ⊆ V) :
    ∃ B ⊆ V, Covers B E (q+1) ∧ A ⊆ B ∧ B.card = q*r+d := by
  have hn := g.order
  have hr : r ≤ q*r := by simpa using Nat.mul_le_mul_right r g.pos
  have hc := card_sdiff_add_card_eq_card ha
  rw [hp.2] at hc
  obtain ⟨e,he,hu⟩ := g.sys.partial_edge g.dense (sdiff_subset (t:=A))
    (by omega : (V \ A).card = d+h) g.small.le (by omega)
  have h1 : e ∩ (V \ A) = e \ A := by have := g.sys.inside he;ext;grind
  rw [h1] at hu
  have := g.maximum hp ha he
  have := hp.2
  have := card_union_add_card_inter e A
  have := card_sdiff_add_card_inter e A
  exact ⟨e ∪ A,union_subset (g.sys.inside he) ha,hp.1.extend he,subset_union_right,by omega⟩

end
end CoverProduct
