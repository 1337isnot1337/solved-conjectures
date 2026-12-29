import WildThreeFills
import WildThreeSides

/-!
# Selected slots in the six labelled rows

Fix the set of team points required in selected slots. Comparing any
two admissible assignments gives independent permutations of the
selected and unselected slots. No assumption that the set of
admissible assignments is nonempty is needed.
-/

namespace WildFour.Factorization
open Finset

variable {V : Type*} {A B D : Finset V}

private theorem slot_injective (w : ThreeSlot ≃ ↥A) :
    Function.Injective (fun i => (w i : V)) :=
  fun _ _ eq => w.injective (Subtype.ext eq)

variable [DecidableEq V]

/-- The number of assignments putting exactly T into the slots S
is at most |S|! times (6−|S|)!. -/
theorem threeSlot_bound (A T : Finset V) (S : Finset ThreeSlot) :
    (univ.filter (fun w : ThreeSlot ≃ ↥A => S.image (fun i => (w i : V)) = T)).card ≤
      ThreeProfile.slots S.card := by
  let W := univ.filter (fun w : ThreeSlot ≃ ↥A => S.image (fun i => (w i : V)) = T)
  change W.card ≤ _
  rcases W.eq_empty_or_nonempty with empty | ⟨u,hu⟩
  · rw [empty, card_empty]
    exact Nat.zero_le _
  let g (w : ↥W) := w.val.trans u.symm
  have mem (w : ↥W) (i : ThreeSlot) : i ∈ S ↔ g w i ∈ S := by
    have test (v : ThreeSlot ≃ ↥A) (hv : v ∈ W) (j : ThreeSlot) :
        (v j : V) ∈ T ↔ j ∈ S := by
      rw [← (mem_filter.mp hv).2]
      exact (slot_injective v).mem_finset_image
    rw [← test w.val w.property, ← test u hu]
    simp only [g, Equiv.trans_apply, Equiv.apply_symm_apply]
  let f (w : ↥W) : Equiv.Perm ↥S × Equiv.Perm ↥(Sᶜ) :=
    ((g w).subtypeEquiv (mem w),
      (g w).subtypeEquiv (fun i => by simp only [mem_compl, mem w i]))
  have inj : Function.Injective f := by
    intro v w eq
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply u.symm.injective
    by_cases inside : i ∈ S
    · exact congrArg (fun e => (e.1 ⟨i,inside⟩).val) eq
    exact congrArg (fun e => (e.2 ⟨i,mem_compl.mpr inside⟩).val) eq
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_coe, Fintype.card_coe, card_compl] at bound
  have six : Fintype.card ThreeSlot = 6 := by simp [ThreeSlot]
  rw [six] at bound
  exact bound

/-- I chooses rows where the team contributes a pair, J those
where it contributes one point. -/
def selectedSlots (I J : Finset (Fin 2)) : Finset ThreeSlot :=
  (I ×ˢ (univ : Finset (Fin 2))).disjSum J

theorem selectedSlots_card (I J : Finset (Fin 2)) :
    (selectedSlots I J).card = 2*I.card + J.card := by
  simp [selectedSlots, Nat.mul_comm]

def slotPoints (w : ThreeSlot ≃ ↥A) (I J : Finset (Fin 2)) : Finset V :=
  (selectedSlots I J).image (fun i => (w i : V))

theorem slotPoints_card (w : ThreeSlot ≃ ↥A) (I J : Finset (Fin 2)) :
    (slotPoints w I J).card = 2*I.card + J.card := by
  rw [slotPoints, card_image_of_injective _ (slot_injective w), selectedSlots_card]

theorem slotPoints_subset (w : ThreeSlot ≃ ↥A) (I J : Finset (Fin 2)) :
    slotPoints w I J ⊆ A := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact (w i).property

private theorem mem_slotPoints (w : ThreeSlot ≃ ↥A) (I J : Finset (Fin 2)) (x : V) :
    x ∈ slotPoints w I J ↔
      (∃ i ∈ I, x = (w (.inl (i,0)) : V) ∨ x = (w (.inl (i,1)) : V)) ∨
      (∃ j ∈ J, x = (w (.inr j) : V)) := by
  rw [slotPoints, mem_image]
  constructor
  · rintro ⟨⟨i,k⟩ | j, h, rfl⟩
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact .inl ⟨i,(mem_product.mp (inl_mem_disjSum.mp h)).1,.inl rfl⟩
      exact .inl ⟨i,(mem_product.mp (inl_mem_disjSum.mp h)).1,.inr rfl⟩
    exact .inr ⟨j,inr_mem_disjSum.mp h,rfl⟩
  rintro (⟨i,hi,rfl | rfl⟩ | ⟨j,hj,rfl⟩)
  · exact ⟨.inl (i,0),inl_mem_disjSum.mpr (mem_product.mpr ⟨hi,mem_univ _⟩),rfl⟩
  · exact ⟨.inl (i,1),inl_mem_disjSum.mpr (mem_product.mpr ⟨hi,mem_univ _⟩),rfl⟩
  exact ⟨.inr j,inr_mem_disjSum.mpr hj,rfl⟩

def slotSide (w : ThreeFill A B D) (I J K : Finset (Fin 2)) : Finset V :=
  slotPoints w.1 I J ∪ slotPoints w.2.1 J K ∪ slotPoints w.2.2 K I

private theorem mem_slotSide (w : ThreeFill A B D) (I J K : Finset (Fin 2)) (x : V) :
    x ∈ slotSide w I J K ↔
      (∃ i ∈ I, x ∈ threeRow w.1 w.2.2 i) ∨
      (∃ j ∈ J, x ∈ threeRow w.2.1 w.1 j) ∨
      (∃ k ∈ K, x ∈ threeRow w.2.2 w.2.1 k) := by
  simp only [slotSide, mem_union, mem_slotPoints, threeRow, mem_insert, mem_singleton,
    and_or_left, exists_or]
  apply iff_of_eq
  ac_rfl

/-- A nonempty selection of rows is specified by three subsets of
the two labels. The three subsets cannot all be empty. -/
theorem slotSide_of_rows (w : ThreeFill A B D) {U : Finset (Finset V)}
    (sub : U ⊆ threeRows w) (pos : U.Nonempty) :
    ∃ I J K : Finset (Fin 2), I.card + J.card + K.card ≠ 0 ∧ U.biUnion id = slotSide w I J K := by
  let I := univ.filter (fun i => threeRow w.1 w.2.2 i ∈ U)
  let J := univ.filter (fun j => threeRow w.2.1 w.1 j ∈ U)
  let K := univ.filter (fun k => threeRow w.2.2 w.2.1 k ∈ U)
  have labels (T : Finset V) (h : T ∈ U) :
      (∃ i ∈ I, threeRow w.1 w.2.2 i = T) ∨
      (∃ j ∈ J, threeRow w.2.1 w.1 j = T) ∨
      (∃ k ∈ K, threeRow w.2.2 w.2.1 k = T) := by
    have rows := sub h
    simp only [threeRows, mem_union, mem_image, mem_univ, true_and, or_assoc] at rows
    rcases rows with ⟨i,rfl⟩ | ⟨j,rfl⟩ | ⟨k,rfl⟩
    · exact .inl ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · exact .inr (.inl ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
    exact .inr (.inr ⟨k,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
  refine ⟨I,J,K,?_,?_⟩
  · obtain ⟨T,hT⟩ := pos
    rcases labels T hT with ⟨i,hi,_⟩ | ⟨j,hj,_⟩ | ⟨k,hk,_⟩
    · have := card_pos.mpr (show I.Nonempty from ⟨i,hi⟩)
      omega
    · have := card_pos.mpr (show J.Nonempty from ⟨j,hj⟩)
      omega
    have := card_pos.mpr (show K.Nonempty from ⟨k,hk⟩)
    omega
  ext x
  rw [mem_slotSide, mem_biUnion]
  constructor
  · rintro ⟨T,hT,hx⟩
    rcases labels T hT with ⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨k,hk,rfl⟩
    · exact .inl ⟨i,hi,hx⟩
    · exact .inr (.inl ⟨j,hj,hx⟩)
    exact .inr (.inr ⟨k,hk,hx⟩)
  rintro (⟨i,hi,hx⟩ | ⟨j,hj,hx⟩ | ⟨k,hk,hx⟩)
  · exact ⟨_,(mem_filter.mp hi).2,hx⟩
  · exact ⟨_,(mem_filter.mp hj).2,hx⟩
  exact ⟨_,(mem_filter.mp hk).2,hx⟩

end WildFour.Factorization

/-!
## A union bound over the nonempty row selections

For each selection, first choose a closed set with the required
three team sizes. Its intersections with the teams specify three
independent assignment constraints. Finally sum the bounds over
the 63 nonempty subsets of the six rows, grouped by row counts.
-/

namespace WildFour.Factorization
open Finset ThreeProfile
open scoped Classical

variable {V C : Type*} [DecidableEq V] {A B D : Finset V}

private theorem slotSide_inter (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (w : ThreeFill A B D) (I J K : Finset (Fin 2)) :
    slotSide w I J K ∩ A = slotPoints w.1 I J ∧
    slotSide w I J K ∩ B = slotPoints w.2.1 J K ∧
    slotSide w I J K ∩ D = slotPoints w.2.2 K I := by
  have ha := slotPoints_subset w.1 I J
  have hb := slotPoints_subset w.2.1 J K
  have hd := slotPoints_subset w.2.2 K I
  simp only [slotSide, union_inter_distrib_right,
    inter_eq_left.mpr ha, inter_eq_left.mpr hb, inter_eq_left.mpr hd,
    disjoint_iff_inter_eq_empty.mp (ab.mono_left ha),
    disjoint_iff_inter_eq_empty.mp (ad.mono_left ha),
    disjoint_iff_inter_eq_empty.mp (ab.symm.mono_left hb),
    disjoint_iff_inter_eq_empty.mp (bd.mono_left hb),
    disjoint_iff_inter_eq_empty.mp (ad.symm.mono_left hd),
    disjoint_iff_inter_eq_empty.mp (bd.symm.mono_left hd),
    empty_union, union_empty, and_self]

private def assigned (A S : Finset V) (I J : Finset (Fin 2)) : Finset (ThreeSlot ≃ ↥A) :=
  univ.filter (fun w => slotPoints w I J = S ∩ A)

private theorem assigned_card (A S : Finset V) (I J : Finset (Fin 2)) :
    (assigned A S I J).card ≤ slots (2*I.card+J.card) := by
  rw [← selectedSlots_card]
  exact threeSlot_bound A (S ∩ A) (selectedSlots I J)

variable (F : Factorization V C) {z : V} {c : C} {L : ThreeProfile}

private noncomputable def closedLabels (z : V) (c : C) (A B D : Finset V)
    (I J K : Finset (Fin 2)) : Finset (ThreeFill A B D) :=
  univ.filter fun w => F.ThreeClosed z c (slotSide w I J K)

/-- For a specified choice of rows, bound the number of fillings
in which their union is closed. -/
private theorem closedLabels_card (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c L)
    (I J K : Finset (Fin 2)) :
    (F.closedLabels z c A B D I J K).card ≤
      L.coeff (2*I.card+J.card) (2*J.card+K.card) (2*K.card+I.card) *
      (slots (2*I.card+J.card) * slots (2*J.card+K.card) * slots (2*K.card+I.card)) := by
  let sides := (F.threeSides z c (A ∪ B ∪ D)).filter fun S =>
    threeSizes A B D S = (2*I.card+J.card, 2*J.card+K.card, 2*K.card+I.card)
  let choices (S : Finset V) :=
    assigned A S I J ×ˢ (assigned B S J K ×ˢ assigned D S K I)
  have cover : F.closedLabels z c A B D I J K ⊆ sides.biUnion choices := by
    intro w hw
    obtain ⟨ha,hb,hd⟩ := slotSide_inter ab ad bd w I J K
    refine mem_biUnion.mpr ⟨slotSide w I J K, mem_filter.mpr ⟨?_,?_⟩,?_⟩
    · exact (F.mem_threeSides).mpr ⟨union_subset_union (union_subset_union
        (slotPoints_subset _ _ _) (slotPoints_subset _ _ _)) (slotPoints_subset _ _ _),
        (mem_filter.mp hw).2⟩
    · rw [threeSizes, ha, hb, hd, slotPoints_card, slotPoints_card, slotPoints_card]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha.symm⟩, mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hb.symm⟩,mem_filter.mpr ⟨mem_univ _,hd.symm⟩⟩⟩
  rw [← F.threeSides_card ab ad bd hz h, Nat.mul_assoc (slots _)]
  refine (card_le_card cover).trans (card_biUnion_le_card_mul sides choices _ ?_)
  intro S _
  dsimp only [choices]
  rw [card_product, card_product]
  exact Nat.mul_le_mul (assigned_card _ _ _ _)
    (Nat.mul_le_mul (assigned_card _ _ _ _) (assigned_card _ _ _ _))

private def labelSets (x : ℕ) := powersetCard x (univ : Finset (Fin 2))

private noncomputable def closedBySize (z : V) (c : C) (A B D : Finset V)
    (x y t : ℕ) : Finset (ThreeFill A B D) :=
  if x+y+t = 0 then ∅ else
    (labelSets x ×ˢ (labelSets y ×ˢ labelSets t)).biUnion fun L =>
      F.closedLabels z c A B D L.1 L.2.1 L.2.2

private theorem closedBySize_card (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c L) (x y t : ℕ) :
    (F.closedBySize z c A B D x y t).card ≤
      if x+y+t = 0 then 0 else
        (Nat.choose 2 x * Nat.choose 2 y * Nat.choose 2 t) *
        L.coeff (2*x+y) (2*y+t) (2*t+x) * (slots (2*x+y)*slots (2*y+t)*slots (2*t+x)) := by
  unfold closedBySize
  split
  · exact le_of_eq card_empty
  have size : (labelSets x ×ˢ (labelSets y ×ˢ labelSets t)).card =
      Nat.choose 2 x * Nat.choose 2 y * Nat.choose 2 t := by
    simp [labelSets, card_product, card_powersetCard, Nat.mul_assoc]
  rw [← size, Nat.mul_assoc]
  apply card_biUnion_le_card_mul
  rintro ⟨I,J,K⟩ hIJK
  obtain ⟨hi,hj,hk⟩ := show I.card = x ∧ J.card = y ∧ K.card = t by
    simpa only [mem_product, labelSets, mem_powersetCard, subset_univ, true_and] using hIJK
  rw [← hi, ← hj, ← hk]
  exact F.closedLabels_card ab ad bd hz h I J K

/-- Union bound on the number of labelled fillings that have a
nonempty closed side avoiding the seed, for a fixed colour. -/
theorem spoiledSeven_card (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c L) :
    (univ.filter (fun w : ThreeFill A B D => F.SpoiledSeven z (threeRows w) c)).card ≤
      L.price := by
  have cover : univ.filter (fun w : ThreeFill A B D => F.SpoiledSeven z (threeRows w) c) ⊆
      (range 3).biUnion fun x => (range 3).biUnion fun y => (range 3).biUnion fun t =>
        F.closedBySize z c A B D x y t := by
    intro w hw
    obtain ⟨U,sub,pos,cl⟩ := (mem_filter.mp hw).2
    obtain ⟨I,J,K,ne,eq⟩ := slotSide_of_rows w sub pos
    have small (S : Finset (Fin 2)) : S.card ∈ range 3 :=
      mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ S))
    refine mem_biUnion.mpr ⟨_,small I,mem_biUnion.mpr ⟨_,small J,mem_biUnion.mpr
      ⟨_,small K,?_⟩⟩⟩
    rw [closedBySize, ite_eq_right ne]
    have self (S : Finset (Fin 2)) : S ∈ labelSets S.card :=
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
    rw [eq] at cl
    exact mem_biUnion.mpr ⟨(I,J,K),mem_product.mpr ⟨self I,mem_product.mpr ⟨self J,self K⟩⟩,
      mem_filter.mpr ⟨mem_univ _,cl⟩⟩
  unfold price
  refine (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun x _ => ?_))
  refine card_biUnion_le.trans (sum_le_sum fun y _ => ?_)
  exact card_biUnion_le.trans (sum_le_sum fun t _ => F.closedBySize_card ab ad bd hz h x y t)

end WildFour.Factorization
