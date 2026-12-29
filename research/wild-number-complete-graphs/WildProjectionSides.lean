import WildThreeSides
import WildProjectionPrice
import WildProjectionDefs

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C : Type*} [DecidableEq V]

def projectionMask {A : Finset V} (ix : ↥A ≃ Fin 6) (x : V) : ℕ :=
  if hx : x ∈ A then 2 ^ (ix ⟨x,hx⟩).val else 0

def projectedSize (y : V → ℕ) (B D S : Finset V) : ℕ × ℕ × ℕ :=
  (∑ x ∈ S, y x, (S ∩ B).card, (S ∩ D).card)

theorem projectedSize_sum (y : V → ℕ) (B D : Finset V) {K : Finset (Finset V)}
    (h : (K : Set (Finset V)).PairwiseDisjoint id) :
    projectedSize y B D (K.biUnion id) = ∑ P ∈ K, projectedSize y B D P := by
  have count (T : Finset V) : (K.biUnion id ∩ T).card = ∑ P ∈ K, (P ∩ T).card := by
    rw [biUnion_inter, card_biUnion]
    · rfl
    intro P hP Q hQ neq
    exact (h hP hQ neq).mono inter_subset_left inter_subset_left
  unfold projectedSize
  rw [sum_biUnion h, count B, count D]
  clear h count
  induction K using Finset.induction_on with
  | empty => rfl
  | @insert P K hp ih =>
    simp only [sum_insert hp, ← ih]
    rfl

variable (F : Factorization V C)

theorem projectedSides_coeff {z : V} {c : C} {U B D : Finset V}
    (y : V → ℕ) (hz : z ∉ U) (ws : List (ℕ × ℕ × ℕ))
    (words : (F.residual z c U).val.map (projectedSize y B D) = ws)
    (m q r : ℕ) :
    ((F.threeSides z c U).filter (fun S => projectedSize y B D S = (m,q,r))).card =
      ThreeProfile.countWeights ws (m,q,r) := by
  have counts : (F.threeSides z c U).val.map (projectedSize y B D) =
      (ws : Multiset (ℕ × ℕ × ℕ)).powerset.map Multiset.sum := by
    rw [← words, ← ThreeProfile.powerset_sums, F.threeSides_image hz,
      image_val_of_injOn (F.residual_union_inj hz c), Multiset.map_map]
    apply Multiset.map_congr rfl
    intro K hK
    exact projectedSize_sum y B D (F.residual_disjoint hz (mem_powerset.mp hK))
  rw [ThreeProfile.countWeights_eq, ← counts, Multiset.count_map]
  unfold Finset.card
  rw [filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr (fun _ _ => eq_comm))

theorem projectedSides_bound {z : V} {c : C} {U A B D T : Finset V}
    (y : V → ℕ) (outside : ∀ x, x ∉ A → y x = 0) (hz : z ∉ U)
    (ws : List (ℕ × ℕ × ℕ))
    (words : (F.residual z c U).val.map (projectedSize y B D) = ws)
    (q r : ℕ) :
    ((F.threeSides z c U).filter (fun S =>
      S ∩ A = T ∧ (S ∩ B).card = q ∧ (S ∩ D).card = r)).card ≤
      ThreeProfile.countWeights ws (∑ x ∈ T, y x, q, r) := by
  rw [← F.projectedSides_coeff y hz ws words]
  apply card_le_card
  intro S hS
  obtain ⟨hS,hA,hB,hD⟩ := mem_filter.mp hS
  refine mem_filter.mpr ⟨hS,?_⟩
  have hs : ∑ x ∈ S, y x = ∑ x ∈ S ∩ A, y x := by
    symm
    apply sum_subset inter_subset_left
    intro x hsx hx
    exact outside x (fun ha => hx (mem_inter.mpr ⟨hsx,ha⟩))
  simp only [projectedSize, hs, hA, hB, hD]


theorem projectionMask_outside {A : Finset V} (ix : ↥A ≃ Fin 6)
    {x : V} (hx : x ∉ A) : projectionMask ix x = 0 := by
  simp [projectionMask, hx]

theorem projectionMask_sum {A : Finset V} (ix : ↥A ≃ Fin 6) :
    ∑ x ∈ A, projectionMask ix x = 63 := by
  calc
    _ = ∑ x : ↥A, 2 ^ (ix x).val := by
      rw [← sum_attach]
      apply sum_congr rfl
      intro x _
      simp [projectionMask]
    _ = ∑ i : Fin 6, 2 ^ i.val := Equiv.sum_comp ix (fun i : Fin 6 => (2 : ℕ) ^ i.val)
    _ = 63 := by decide

theorem projectionMask_sum_le {A : Finset V} (ix : ↥A ≃ Fin 6) (S : Finset V) :
    ∑ x ∈ S, projectionMask ix x ≤ 63 := by
  have eq : ∑ x ∈ S ∩ A, projectionMask ix x = ∑ x ∈ S, projectionMask ix x := by
    apply sum_subset inter_subset_left
    intro x hs hx
    exact projectionMask_outside ix (fun ha => hx (mem_inter.mpr ⟨hs,ha⟩))
  rw [← eq, ← projectionMask_sum ix]
  exact sum_le_sum_of_subset inter_subset_right

theorem projectedWords_sum {z : V} {c : C} {U B D : Finset V}
    (y : V → ℕ) (hz : z ∉ U) (ws : List (ℕ × ℕ × ℕ))
    (words : (F.residual z c U).val.map (projectedSize y B D) = ws) :
    ws.sum = projectedSize y B D ((F.residual z c U).biUnion id) := by
  rw [projectedSize_sum y B D (F.residual_disjoint hz (Subset.refl _))]
  change (ws : Multiset (ℕ × ℕ × ℕ)).sum = _
  rw [← words]
  rfl

theorem projectedWords_sum_le {z : V} {c : C} {U B D : Finset V}
    (y : V → ℕ) (hz : z ∉ U) (ws : List (ℕ × ℕ × ℕ))
    (words : (F.residual z c U).val.map (projectedSize y B D) = ws)
    (hy : ∑ x ∈ U, y x ≤ 63) (hb : B.card ≤ 6) (hd : D.card ≤ 6) :
    ws.sum ≤ (63,6,6) := by
  rw [F.projectedWords_sum y hz ws words]
  have sub : (F.residual z c U).biUnion id ⊆ U :=
    biUnion_subset_iff_forall_subset.mpr (fun _ h => F.residual_subset h)
  exact ⟨(sum_le_sum_of_subset sub).trans hy,
    (card_le_card inter_subset_right).trans hb,
    (card_le_card inter_subset_right).trans hd⟩

theorem residual_card_le {z : V} {c : C} {U : Finset V} (hz : z ∉ U)
    (hu : ((F.residual z c U).biUnion id).card ≤ 18) :
    (F.residual z c U).card ≤ 9 := by
  have atom (P : Finset V) (hP : P ∈ F.residual z c U) :
      2 ≤ P.card + if P = {F.mate c z} then 1 else 0 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hP
    by_cases hm : F.mate c x = z
    · have eq : x = F.mate c z := by rw [← hm, F.invol]
      have pa : F.threeAtom z c x = {x} := by simp [threeAtom, oddMate, hm]
      rw [pa, eq]
      simp
    · have pair : (F.threeAtom z c x).card = 2 := by
        simp [threeAtom, oddMate, hm, Ne.symm (F.ne c x)]
      rw [pair]
      omega
  have total := sum_le_sum atom
  have disj := F.residual_disjoint (c := c) hz (Subset.refl _)
  rw [sum_add_distrib] at total
  have cards : ∑ P ∈ F.residual z c U, P.card = ((F.residual z c U).biUnion id).card :=
    (card_biUnion disj).symm
  rw [cards] at total
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at total
  have single : (∑ P ∈ F.residual z c U, if P = {F.mate c z} then 1 else 0) ≤ 1 := by
    simp only [sum_ite_eq']
    split_ifs <;> omega
  omega

theorem projectedWords_length_le {z : V} {c : C} {U B D : Finset V}
    (y : V → ℕ) (hz : z ∉ U) (ws : List (ℕ × ℕ × ℕ))
    (words : (F.residual z c U).val.map (projectedSize y B D) = ws)
    (hu : ((F.residual z c U).biUnion id).card ≤ 18) : ws.length ≤ 9 := by
  have eq := congrArg Multiset.card words
  simp only [Multiset.card_map, Multiset.coe_card] at eq
  rw [← eq]
  exact F.residual_card_le hz hu


theorem projectedWords_length_le_of_card {z : V} {c : C} {U B D : Finset V}
    (y : V → ℕ) (hz : z ∉ U) (ws : List (ℕ × ℕ × ℕ))
    (words : (F.residual z c U).val.map (projectedSize y B D) = ws)
    (hu : U.card ≤ 18) : ws.length ≤ 9 := by
  apply F.projectedWords_length_le y hz ws words
  apply (card_le_card (show (F.residual z c U).biUnion id ⊆ U from ?_)).trans hu
  exact biUnion_subset_iff_forall_subset.mpr (fun _ h => F.residual_subset h)

end WildFour.Factorization

/-!
# A union bound with the A assignment fixed

The selected A points are known before B and D are assigned.
For a closed side with those exact A points, its intersections with
B and D prescribe one subset to occupy the selected slots of each
team. We count those assignments and sum over nonempty row choices.
-/

namespace WildFour.Factorization
open Finset ThreeProfile
open scoped Classical

variable {V C : Type*} [DecidableEq V] {A B D : Finset V}

private theorem selected_mask (ix : ↥A ≃ Fin 6) (π : ThreeSlot ≃ Fin 6)
    (I J : Finset (Fin 2)) :
    (∑ x ∈ slotPoints (π.trans ix.symm) I J, projectionMask ix x) =
      ∑ i ∈ selectedSlots I J, 2^(π i).val := by
  have inj : Function.Injective (fun i => ((π.trans ix.symm) i : V)) :=
    fun _ _ eq => (π.trans ix.symm).injective (Subtype.ext eq)
  rw [slotPoints, sum_image inj.injOn]
  refine sum_congr rfl ?_
  intro i _
  change projectionMask ix (ix.symm (π i)) = _
  rw [projectionMask, dite_eq_left (ix.symm (π i)).property]
  exact congrArg (fun j : Fin 6 => (2 : ℕ)^j.val) (ix.apply_symm_apply (π i))

private theorem projected_inter (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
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

private def freeSlots (A S : Finset V) (I J : Finset (Fin 2)) : Finset (ThreeSlot ≃ ↥A) :=
  univ.filter (fun w => slotPoints w I J = S ∩ A)

private theorem freeSlots_card (A S : Finset V) (I J : Finset (Fin 2)) :
    (freeSlots A S I J).card ≤ slots (2*I.card+J.card) := by
  rw [← selectedSlots_card]
  exact threeSlot_bound A (S ∩ A) (selectedSlots I J)

variable (F : Factorization V C) {z : V} {c : C}

private noncomputable def projectedLoss (z : V) (c : C) (B D : Finset V)
    (p : ThreeSlot ≃ ↥A) (I J K : Finset (Fin 2)) :
    Finset ((ThreeSlot ≃ ↥B) × (ThreeSlot ≃ ↥D)) :=
  if I.card + J.card + K.card = 0 then ∅ else
    univ.filter fun w => F.ThreeClosed z c (slotSide (p,w) I J K)

private theorem projectedLoss_card (ix : ↥A ≃ Fin 6) (π : ThreeSlot ≃ Fin 6)
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D) (hz : z ∉ A ∪ B ∪ D)
    (ws : List (ℕ × ℕ × ℕ))
    (words : (F.residual z c (A ∪ B ∪ D)).val.map (projectedSize (projectionMask ix) B D) = ws)
    (I J K : Finset (Fin 2)) :
    (F.projectedLoss z c B D (π.trans ix.symm) I J K).card ≤
      144 * (if I.card + J.card + K.card = 0 then 0 else
        countWeights ws ((∑ i ∈ selectedSlots I J, 2^(π i).val), 2*J.card+K.card, 2*K.card+I.card) *
          (slots (2*J.card+K.card) * slots (2*K.card+I.card) / 144)) := by
  unfold projectedLoss
  split
  · exact Nat.zero_le _
  let T := slotPoints (π.trans ix.symm) I J
  let q := 2*J.card+K.card
  let r := 2*K.card+I.card
  let sides := (F.threeSides z c (A ∪ B ∪ D)).filter fun S =>
    S ∩ A = T ∧ (S ∩ B).card = q ∧ (S ∩ D).card = r
  let choices (S : Finset V) := freeSlots B S J K ×ˢ freeSlots D S K I
  have small (U : Finset (Fin 2)) : U.card ≤ 2 := by simpa using card_le_univ U
  have hq : q ≤ 6 := by have := small J; have := small K; omega
  have hr : r ≤ 6 := by have := small K; have := small I; omega
  rw [Nat.mul_left_comm (144 : ℕ), slots_scale q r hq hr]
  have cnt : sides.card ≤ countWeights ws ((∑ i ∈ selectedSlots I J, 2^(π i).val), q, r) := by
    rw [← selected_mask ix π I J]
    exact F.projectedSides_bound (A := A) (projectionMask ix)
      (fun _ => projectionMask_outside ix) hz ws words q r
  refine (card_le_card (t := sides.biUnion choices) ?_).trans
    ((card_biUnion_le_card_mul sides choices (slots q * slots r) ?_).trans
      (Nat.mul_le_mul_right _ cnt))
  · intro w hw
    obtain ⟨ha,hb,hd⟩ := projected_inter ab ad bd (π.trans ix.symm,w) I J K
    refine mem_biUnion.mpr ⟨slotSide (π.trans ix.symm,w) I J K,mem_filter.mpr ⟨?_,ha,?_,?_⟩,?_⟩
    · exact F.mem_threeSides.mpr ⟨union_subset_union (union_subset_union
        (slotPoints_subset _ _ _) (slotPoints_subset _ _ _)) (slotPoints_subset _ _ _),
        (mem_filter.mp hw).2⟩
    · rw [hb,slotPoints_card]
    · rw [hd,slotPoints_card]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb.symm⟩,
      mem_filter.mpr ⟨mem_univ _,hd.symm⟩⟩
  intro S _
  dsimp only [choices]
  rw [card_product]
  exact Nat.mul_le_mul (freeSlots_card _ _ _ _) (freeSlots_card _ _ _ _)

/-- For one colour, fixing the six A positions leaves at most the
conditional price times 144 spoiled labelled fillings of B and D. -/
theorem projected_spoiled_card (ix : ↥A ≃ Fin 6) (π : ThreeSlot ≃ Fin 6)
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D) (hz : z ∉ A ∪ B ∪ D)
    (ws : List (ℕ × ℕ × ℕ))
    (words : (F.residual z c (A ∪ B ∪ D)).val.map (projectedSize (projectionMask ix) B D) = ws) :
    (univ.filter fun w : (ThreeSlot ≃ ↥B) × (ThreeSlot ≃ ↥D) =>
      F.SpoiledSeven z (threeRows (π.trans ix.symm,w)) c).card ≤ 144 * projectionPrice π ws := by
  have cover : (univ.filter fun w : (ThreeSlot ≃ ↥B) × (ThreeSlot ≃ ↥D) =>
      F.SpoiledSeven z (threeRows (π.trans ix.symm,w)) c) ⊆
      univ.biUnion fun I => univ.biUnion fun J => univ.biUnion fun K =>
        F.projectedLoss z c B D (π.trans ix.symm) I J K := by
    intro w hw
    obtain ⟨U,sub,pos,cl⟩ := (mem_filter.mp hw).2
    obtain ⟨I,J,K,ne,eq⟩ := slotSide_of_rows (π.trans ix.symm,w) sub pos
    refine mem_biUnion.mpr ⟨I,mem_univ _,mem_biUnion.mpr ⟨J,mem_univ _,mem_biUnion.mpr
      ⟨K,mem_univ _,?_⟩⟩⟩
    rw [projectedLoss, ite_eq_right ne]
    rw [eq] at cl
    exact mem_filter.mpr ⟨mem_univ _,cl⟩
  rw [projectionPrice,mul_sum]
  refine (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun I _ => ?_))
  rw [mul_sum]
  refine card_biUnion_le.trans (sum_le_sum fun J _ => ?_)
  rw [mul_sum]
  exact card_biUnion_le.trans (sum_le_sum fun K _ =>
    F.projectedLoss_card ix π ab ad bd hz ws words I J K)

end WildFour.Factorization

/-!
# The price bound for either orientation of a layout

The retained atoms occupy at most eighteen points, and only the
unmatched point can form a singleton. Their total first coordinate
is at most 63. These bounds allow the packed coefficient calculation.
Reversing the row order exchanges the two free coordinates.
-/

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C : Type*} [DecidableEq V] {z : V}

theorem fast_spoiled_card (F : Factorization V C) {A B D : Finset V} {c : C}
    (ix : ↥A ≃ Fin 6) (π : ThreeSlot ≃ Fin 6)
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D) (hz : z ∉ A ∪ B ∪ D)
    (hb : B.card ≤ 6) (hd : D.card ≤ 6) (ws : List ProjAtom)
    (words : (F.residual z c (A ∪ B ∪ D)).val.map (projectedSize (projectionMask ix) B D) = ws) :
    (univ.filter fun w : (ThreeSlot ≃ ↥B) × (ThreeSlot ≃ ↥D) =>
      F.SpoiledSeven z (threeRows (π.trans ix.symm,w)) c).card ≤ 144 * fastPrice π ws := by
  have ha : A.card = 6 := by simpa using Fintype.card_congr ix
  have hu : (A ∪ B ∪ D).card ≤ 18 :=
    (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le A B) _).trans (by omega))
  have len := F.projectedWords_length_le_of_card (projectionMask ix) hz ws words hu
  have small := F.projectedWords_sum_le (projectionMask ix) hz ws words
    (projectionMask_sum_le ix _) hb hd
  rw [fastPrice_eq π len small]
  exact F.projected_spoiled_card ix π ab ad bd hz ws words

variable {F : Factorization V C} {M : Fin 3 → Finset V} {E : Fin 3 → C}
    {a : Fin 3 → V} {s : ProjSigs}

theorem ThreeHomes.failure_bound (h : F.ThreeHomes z M E)
    (seed : F.ProjSeed z M E a s) (ix : ↥(projErase M a 0) ≃ Fin 6)
    (c : C) (i : ProjMove) (ws : List ProjAtom)
    (words : (F.residual z c (projErase M a 0 ∪ projErase M a 1 ∪ projErase M a 2)).val.map
      (projectedSize (projectionMask ix) (projErase M a 1) (projErase M a 2)) = ws) :
    F.projFailures z (projErase M a) ix i c ≤
      144 * fastPrice (chargeLayout i.1) (if i.2 then ws.map projectionFlip else ws) := by
  let A := projErase M a 0
  let B := projErase M a 1
  let D := projErase M a 2
  have t := h.teams
  have ab : Disjoint A B := t.ab.mono (erase_subset _ _) (erase_subset _ _)
  have ad : Disjoint A D := t.ad.mono (erase_subset _ _) (erase_subset _ _)
  have bd : Disjoint B D := t.bd.mono (erase_subset _ _) (erase_subset _ _)
  have hz : z ∉ A ∪ B ∪ D := by
    simp [A,B,D,projErase,t.rootA,t.rootB,t.rootD]
  have hb : B.card ≤ 6 := by
    rw [show B = (M 1).erase (a 1) from rfl, card_erase_of_mem (seed.mem 1), t.sizeB]
  have hd : D.card ≤ 6 := by
    rw [show D = (M 2).erase (a 2) from rfl, card_erase_of_mem (seed.mem 2), t.sizeD]
  unfold projFailures
  split
  · have flip : (F.residual z c (A ∪ D ∪ B)).val.map (projectedSize (projectionMask ix) D B) =
        (ws.map projectionFlip : Multiset _) := by
      have eq := congrArg (Multiset.map projectionFlip) words
      rw [Multiset.map_map] at eq
      rw [union_right_comm]
      exact eq
    have root : z ∉ A ∪ D ∪ B := by rwa [union_right_comm]
    exact F.fast_spoiled_card ix _ ad ab bd.symm root hd hb _ flip
  exact F.fast_spoiled_card ix _ ab ad bd hz hb hd ws words

end WildFour.Factorization

/-! # Masks of atoms touching the labelled team -/

namespace WildFour.Factorization.ProjPlacement
open Finset

private def pairMasks (q : ProjPlacement) (j : Fin 3) : List ProjAtom :=
  (if q.left = j then [(3,0,0)] else []) ++
  (if q.right = j then [(12,0,0)] else []) ++
  (if j = 0 then [(16,0,0)] else [])

def crossMasks (S : Finset (Fin 6)) (b d : ℕ) : List ProjAtom :=
  ((List.finRange 6).filter (fun k => decide (k ∈ S))).map (fun k => (2^k.val,b,d))

def front (q : ProjPlacement) (j : Fin 3) : List ProjAtom :=
  pairMasks q j ++ crossMasks (q.bSet j) 1 0 ++ crossMasks (q.dSet j) 0 1

private theorem mem_optional (p : Prop) [Decidable p] (w v : ProjAtom) :
    w ∈ (if p then [v] else []) ↔ p ∧ w = v := by
  by_cases h : p <;> simp [h]

private theorem mem_pairMasks (q : ProjPlacement) (j : Fin 3) (w : ProjAtom) :
    w ∈ pairMasks q j ↔
      ((q.left = j ∧ w = (3,0,0)) ∨ (q.right = j ∧ w = (12,0,0))) ∨
      (j = 0 ∧ w = (16,0,0)) := by
  simp only [pairMasks, List.mem_append, mem_optional]

theorem mem_crossMasks (S : Finset (Fin 6)) (b d : ℕ) (w : ProjAtom) :
    w ∈ crossMasks S b d ↔ ∃ k ∈ S, (2^k.val,b,d) = w := by
  simp [crossMasks, List.mem_finRange]

theorem mem_front (q : ProjPlacement) (j : Fin 3) (w : ProjAtom) :
    w ∈ q.front j ↔
      ((((q.left = j ∧ w = (3,0,0)) ∨ (q.right = j ∧ w = (12,0,0))) ∨
        (j = 0 ∧ w = (16,0,0))) ∨ (∃ k ∈ q.bSet j, (2^k.val,1,0) = w)) ∨
        (∃ k ∈ q.dSet j, (2^k.val,0,1) = w) := by
  simp only [front, List.mem_append, mem_pairMasks, mem_crossMasks]

theorem nodup_crossMasks (S : Finset (Fin 6)) (b d : ℕ) :
    (crossMasks S b d).Nodup := by
  apply List.Nodup.map _ ((List.nodup_finRange _).filter _)
  intro i k e
  have pow : ∀ i k : Fin 6, (2 : ℕ)^i.val = 2^k.val → i = k := by decide
  exact pow i k (congrArg Prod.fst e)

theorem nodup_front (q : ProjPlacement) (j : Fin 3) : (q.front j).Nodup := by
  have pair : (pairMasks q j).Nodup := by
    unfold pairMasks
    split_ifs <;> decide
  have pair_zero (x : ProjAtom) (hx : x ∈ pairMasks q j) : x.2 = (0,0) := by
    rcases (mem_pairMasks q j x).mp hx with (⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩ <;> rfl
  have cross (S : Finset (Fin 6)) (b d : ℕ) (x : ProjAtom)
      (hx : x ∈ crossMasks S b d) : x.2 = (b,d) := by
    obtain ⟨_,_,rfl⟩ := (mem_crossMasks S b d x).mp hx
    rfl
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨pair,nodup_crossMasks _ _ _,?_⟩,
    nodup_crossMasks _ _ _,?_⟩
  · rintro x hx y hy rfl
    exact (by decide : (0,0) ≠ ((1,0) : ℕ × ℕ))
      ((pair_zero x hx).symm.trans (cross _ _ _ x hy))
  · rintro x hx y hy rfl
    rcases List.mem_append.mp hx with ha | hb
    · exact (by decide : (0,0) ≠ ((0,1) : ℕ × ℕ))
        ((pair_zero x ha).symm.trans (cross _ _ _ x hy))
    · exact (by decide : (1,0) ≠ ((0,1) : ℕ × ℕ))
        ((cross _ _ _ x hb).symm.trans (cross _ _ _ x hy))

theorem length_crossMasks (S : Finset (Fin 6)) (b d : ℕ) :
    (crossMasks S b d).length = S.card := by
  rw [crossMasks, List.length_map, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange 6).filter _)]
  apply congrArg Finset.card
  ext
  simp

theorem length_front {q : ProjPlacement} {T : ProjProfiles} {s : ProjSigs}
    (fit : q.Fits T s) (j : Fin 3) (miss : (T j).a = if j = 0 then 1 else 0) :
    (q.front j).length = (T j).aa + (T j).ab + (T j).ad + (T j).a := by
  simp only [front, List.length_append, pairMasks, length_crossMasks,
    fit.aa j, fit.ab j, fit.ad j, miss]
  split_ifs <;> simp only [List.length_cons,List.length_nil] <;> omega

end WildFour.Factorization.ProjPlacement

/-! # Individual projected pairs and singletons -/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)
    {A B D : Finset V} {z : V} {c : C}

theorem projectionMask_label (ix : ↥A ≃ Fin 6) (k : Fin 6) :
    projectionMask ix (projLabel ix k) = 2^k.val := by
  simp [projectionMask, projLabel]

theorem projected_pair (ab : Disjoint A B) (ad : Disjoint A D)
    (hz : z ∉ A ∪ B ∪ D) (ix : ↥A ≃ Fin 6) (k : Fin 6) {x : V}
    (hx : x ∈ A ∪ B ∪ D) (mate : F.mate c (projLabel ix k) = x) :
    ∃ P ∈ F.residual z c (A ∪ B ∪ D), (P ∩ A).Nonempty ∧
      projectedSize (projectionMask ix) B D P =
      (2^k.val + projectionMask ix x, if x ∈ B then 1 else 0, if x ∈ D then 1 else 0) := by
  have ha : projLabel ix k ∈ A := (ix.symm k).property
  have u : projLabel ix k ∈ A ∪ B ∪ D := mem_union_left _ (mem_union_left _ ha)
  have odd : F.oddMate z c (projLabel ix k) = x := by
    rw [oddMate, mate, ite_eq_right (show x ≠ z from fun e => hz (e ▸ hx))]
  have ne : projLabel ix k ≠ x := mate ▸ (F.ne c (projLabel ix k)).symm
  refine ⟨_, F.residual_of_mem u (odd.symm ▸ hx),
    ⟨_, mem_inter.mpr ⟨F.threeAtom_self _ _ _, ha⟩⟩, ?_⟩
  rw [threeAtom, odd, projectedSize, sum_pair ne, projectionMask_label]
  have count (T : Finset V) (disj : Disjoint A T) :
      (({projLabel ix k,x} : Finset V) ∩ T).card = if x ∈ T then 1 else 0 := by
    rw [← filter_mem_eq_inter, card_filter, sum_pair ne,
      ite_eq_right (disjoint_left.mp disj ha), zero_add]
  rw [count B ab, count D ad]

theorem projected_singleton (ab : Disjoint A B) (ad : Disjoint A D)
    (ix : ↥A ≃ Fin 6) (k : Fin 6) (mate : F.mate c z = projLabel ix k) :
    ∃ P ∈ F.residual z c (A ∪ B ∪ D), (P ∩ A).Nonempty ∧
      projectedSize (projectionMask ix) B D P = (2^k.val,0,0) := by
  have ha : projLabel ix k ∈ A := (ix.symm k).property
  have u : projLabel ix k ∈ A ∪ B ∪ D := mem_union_left _ (mem_union_left _ ha)
  have odd : F.oddMate z c (projLabel ix k) = projLabel ix k := by
    rw [oddMate, ← mate, F.invol, ite_eq_left rfl]
  refine ⟨_, F.residual_of_mem u (odd.symm ▸ u),
    ⟨_, mem_inter.mpr ⟨F.threeAtom_self _ _ _, ha⟩⟩, ?_⟩
  rw [threeAtom, odd, pair_eq_singleton, projectedSize, sum_singleton, projectionMask_label]
  have count (T : Finset V) (disj : Disjoint A T) :
      (({projLabel ix k} : Finset V) ∩ T).card = 0 := by
    rw [← filter_mem_eq_inter, card_filter, sum_singleton, ite_eq_right (disjoint_left.mp disj ha)]
  rw [count B ab, count D ad]

end WildFour.Factorization

/-! # Refining the profile of the first team

Each atom meeting the first team is represented individually. For atoms
missing it the prefix is zero, so the unconditioned profile still supplies
all multiplicities.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)
    {z : V} {c : C} {A B D : Finset V} {L : ThreeProfile}

theorem projected_refine (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c L)
    (ix : ↥A ≃ Fin 6) (front : List (ℕ × ℕ × ℕ)) (nd : front.Nodup)
    (len : front.length = L.aa + L.ab + L.ad + L.a)
    (hit : ∀ w ∈ front, ∃ P ∈ F.residual z c (A ∪ B ∪ D), (P ∩ A).Nonempty ∧
      projectedSize (projectionMask ix) B D P = w) :
    (F.residual z c (A ∪ B ∪ D)).val.map (projectedSize (projectionMask ix) B D) =
      ((front ++ List.replicate L.bb (0,2,0) ++ List.replicate L.dd (0,0,2) ++
        List.replicate L.bd (0,1,1) ++ List.replicate L.b (0,1,0) ++
        List.replicate L.d (0,0,1) : List (ℕ × ℕ × ℕ)) : Multiset _) := by
  let R := F.residual z c (A ∪ B ∪ D)
  let p (P : Finset V) := (P ∩ A).card = 0
  have first : (R.filter (fun P => ¬ p P)).val.map (projectedSize (projectionMask ix) B D) =
      (front : Multiset _) := by
    symm
    apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset (Multiset.coe_nodup.mpr nd)).mpr
      intro w hw
      obtain ⟨P,hP,ha,eq⟩ := hit w (Multiset.mem_coe.mp hw)
      exact Multiset.mem_map.mpr
        ⟨P, mem_filter.mpr ⟨hP, (card_pos.mpr ha).ne'⟩, eq⟩
    · rw [Multiset.card_map, Multiset.coe_card, ← card_def, card_filter, len]
      change (∑ P ∈ F.residual z c (A ∪ B ∪ D),
        if (threeSizes A B D P).1 ≠ 0 then 1 else 0) ≤ _
      rw [F.residual_weight ab ad bd hz h (fun t => if t.1 ≠ 0 then 1 else 0)]
      simp
  rw [← Multiset.filter_add_not p R.val, Multiset.map_add, ← filter_val, ← filter_val,
    add_comm, first]
  simp only [← Multiset.coe_add, add_assoc]
  congr 1
  have eq : (R.filter p).val.map (projectedSize (projectionMask ix) B D) =
      (R.filter p).val.map (threeSizes A B D) := by
    apply Multiset.map_congr rfl
    intro P hP
    have empty : (P ∩ A).card = 0 := (mem_filter.mp hP).2
    have zero : ∑ x ∈ P, projectionMask ix x = 0 := by
      apply sum_eq_zero
      intro x hx
      exact projectionMask_outside ix fun ha => (card_pos.mpr
        (show (P ∩ A).Nonempty from ⟨x,mem_inter.mpr ⟨hx,ha⟩⟩)).ne' empty
    simp only [projectedSize, threeSizes, empty, zero]
  rw [eq]
  apply Multiset.ext.mpr
  intro t
  rw [Multiset.count_map, ← filter_val, ← card_def, card_filter, sum_filter]
  change (∑ P ∈ F.residual z c (A ∪ B ∪ D),
    if (threeSizes A B D P).1 = 0 then (if t = threeSizes A B D P then 1 else 0) else 0) = _
  rw [F.residual_weight ab ad bd hz h
    (fun u => if u.1 = 0 then (if t = u then 1 else 0) else 0)]
  simp only [Multiset.count_add, Multiset.coe_replicate, Multiset.count_replicate,
    mul_ite, mul_one, mul_zero]
  simp [eq_comm, add_assoc]

end WildFour.Factorization
