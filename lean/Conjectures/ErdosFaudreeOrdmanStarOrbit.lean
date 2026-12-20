import Conjectures.ErdosFaudreeOrdmanMasks

/-! A pair of masks is determined up to a relabeling by their sizes
and the size of the intersection. Empty masks are allowed. -/

namespace ErdosFaudreeOrdmanRectangle.Star
open Finset
noncomputable section

abbrev Mask (q : ℕ) := Finset (Fin q)
def left (q a : ℕ) := univ.filter fun c : Fin q => c.val < a
def right (q a b d : ℕ) :=
  univ.filter fun c : Fin q => c.val < d ∨ (a ≤ c.val ∧ c.val < a+b-d)

variable {q : ℕ}

private def tag (i j : Mask q) (k : Fin q) := (decide (k ∈ i),decide (k ∈ j))

private theorem size (i j : Mask q) (a : Bool × Bool) :
    Fintype.card {k : Fin q // tag i j k = a} =
      match a with
      | (true,true) => (i ∩ j).card
      | (true,false) => i.card - (i ∩ j).card
      | (false,true) => j.card - (i ∩ j).card
      | (false,false) => q - (i ∪ j).card := by
  rw [Fintype.card_subtype]
  rcases a with ⟨_|_,_|_⟩
  · have e : (univ.filter fun k => tag i j k = (false,false)) = univ \ (i ∪ j) := by
      ext
      simp [tag]
    simp [e,card_sdiff_of_subset (subset_univ _)]
  · have e : (univ.filter fun k => tag i j k = (false,true)) = j \ (i ∩ j) := by
      ext
      simp [tag]
      tauto
    rw [e,card_sdiff_of_subset inter_subset_right]
  · have e : (univ.filter fun k => tag i j k = (true,false)) = i \ (i ∩ j) := by
      ext
      simp [tag]
    rw [e,card_sdiff_of_subset inter_subset_left]
  · have e : (univ.filter fun k => tag i j k = (true,true)) = i ∩ j := by
      ext
      simp [tag]
    rw [e]

private theorem perm (i j u v : Mask q) (hi : i.card = u.card) (hj : j.card = v.card)
    (hd : (i ∩ j).card = (u ∩ v).card) :
    ∃ e : Fin q ≃ Fin q, i = u.map e.toEmbedding ∧ j = v.map e.toEmbedding := by
  have he (a : Bool × Bool) :
      Fintype.card {k : Fin q // tag u v k = a} = Fintype.card {k : Fin q // tag i j k = a} := by
    have eq : (i ∪ j).card = (u ∪ v).card := by
      have e := card_inter_add_card_union i j
      have f := card_inter_add_card_union u v
      omega
    rw [size,size,hi,hj,hd,eq]
  let f (a : Bool × Bool) := Fintype.equivOfCardEq (he a)
  let e := (Equiv.sigmaFiberEquiv (tag u v)).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv (tag i j)))
  have ht (k : Fin q) : tag i j (e k) = tag u v k := (f _ ⟨k,rfl⟩).property
  refine ⟨e,?_,?_⟩
  · ext k
    obtain ⟨k,rfl⟩ := e.surjective k
    have h := congrArg Prod.fst (ht k)
    simpa [tag] using h
  ext k
  obtain ⟨k,rfl⟩ := e.surjective k
  have h := congrArg Prod.snd (ht k)
  simpa [tag] using h

theorem orbit (i j : Mask q) :
    ∃ e : Fin q ≃ Fin q,
      i = (left q i.card).map e.toEmbedding ∧
      j = (right q i.card j.card (i ∩ j).card).map e.toEmbedding := by
  let a := i.card
  let b := j.card
  let d := (i ∩ j).card
  have hd : d ≤ a := card_le_card inter_subset_left
  have he : d ≤ b := card_le_card inter_subset_right
  have hq : a+b-d ≤ q := by
    have hl : (i ∪ j).card ≤ q := by simpa using card_le_univ (i ∪ j)
    have hf := card_inter_add_card_union i j
    unfold a b d
    omega
  have hr : left q a ∩ right q a b d = left q d := by
    ext
    simp [left,right]
    omega
  have hr' : left q a ∪ right q a b d = left q (a+b-d) := by
    ext
    simp [left,right]
    omega
  have sz (m : ℕ) : (left q m).card = min q m := Fin.card_filter_val_lt
  apply perm
  · change a = (left q a).card
    rw [sz]
    omega
  · have h := card_inter_add_card_union (left q a) (right q a b d)
    rw [hr,hr',sz,sz,sz] at h
    change b = (right q a b d).card
    omega
  change d = (left q a ∩ right q a b d).card
  rw [hr,sz]
  omega

end
end ErdosFaudreeOrdmanRectangle.Star
