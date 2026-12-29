import StarGreedyDefs

/-!
# One greedy order for all suffixes

As in StarNestedCost, count the distinct prefixes after each coordinate.
Choose a point of minimum conditional support at each step. The same
set of points of cost at most A must meet the required count in every
suffix, since a forced point bounds the cost of the point chosen.
-/

namespace Stars.Extras
open Finset Stars.Nested

variable {r n a A D : ℕ} {R : Finset (Fin r → Fin n)}
    {I X : Finset (Fin r)} {x : Fin r}

/-- A suffix Z with witnesses Y needs one small step for each size from
g − |Y| through g that the remaining part of Z still has to cross. -/
private def Covers (R : Finset (Fin r → Fin n)) (a A : ℕ) (I X : Finset (Fin r)) : Prop :=
  ∀ (Z Y : Finset (Fin r)) (g : ℕ), Z.card = a+g → Forces R a A Z Y →
    Y ⊆ Z → Disjoint I Y → Y.card < g →
    min g (I ∩ Z).card + Y.card + 1 ≤ g + (X ∩ Z).card

private theorem erase_inter_eq (I Z : Finset (Fin r)) (x : Fin r) :
    I.erase x ∩ Z = (I ∩ Z).erase x := by
  ext y
  simp

private theorem record_step (hx : x ∈ I) (sub : X ⊆ I.erase x)
    (rest : Covers R a A (I.erase x) X) : Covers R a A I (insert x X) := by
  intro Z Y g size force yz apart short
  have h := rest Z Y g size force yz (disjoint_of_subset_left (erase_subset _ _) apart) short
  rw [erase_inter_eq] at h
  by_cases hit : x ∈ Z
  · have fresh : x ∉ X ∩ Z := fun h => notMem_erase _ _ (sub (mem_inter.mp h).1)
    have eq : insert x X ∩ Z = insert x (X ∩ Z) := by
      ext y
      by_cases e : y = x <;> simp [e,hit]
    rw [eq,card_insert_of_notMem fresh]
    have := card_erase_add_one (mem_inter.mpr ⟨hx,hit⟩)
    omega
  rw [erase_eq_of_notMem (show x ∉ I ∩ Z from fun h => hit (mem_inter.mp h).2)] at h
  exact h.trans (Nat.add_le_add_left (card_le_card
    (inter_subset_inter (subset_insert x X) (Subset.refl Z))) _)

/-- If no point is cheap, no suffix is at a required size. -/
private theorem skip_step (none : ∀ y ∈ I, A < peak R Iᶜ y)
    (rest : Covers R a A (I.erase x) X) : Covers R a A I X := by
  intro Z Y g size force yz apart short
  have h := rest Z Y g size force yz (disjoint_of_subset_left (erase_subset _ _) apart) short
  have no : ¬ (g ≤ (I ∩ Z).card + Y.card ∧ (I ∩ Z).card ≤ g) := by
    intro within
    obtain ⟨y,hy,small⟩ := cheap_step size force yz apart within.1 within.2
    exact (none _ (mem_inter.mp hy).1).not_ge small
  rw [erase_inter_eq,card_erase_eq_ite] at h
  split at h <;> omega

/-- Induct on the still unknown set. The prefix records all previously
specified coordinates and the choice of the next point is independent
of the pair Z, Y used in the counting guarantee. -/
private theorem greedy_tail (free : ∀ T ⊆ I, T.Nonempty → ¬ safe R D T)
    (l : List (Fin r)) (known : l.toFinset = Iᶜ) :
    ∃ X ⊆ I, R.card ≤ (words R l).card * D^(I.card-X.card) * A^X.card ∧ Covers R a A I X := by
  induction I using Finset.strongInductionOn generalizing l with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | ne
    · refine ⟨∅,Subset.refl _,?_,?_⟩
      · simp only [card_empty,Nat.sub_zero,pow_zero,mul_one]
        simp only [compl_empty] at known
        apply le_of_eq
        symm
        apply card_image_of_injective
        intro x z eq
        exact funext fun i => List.map_eq_map_iff.mp eq i
          (List.mem_toFinset.mp (by rw [known]; exact mem_univ _))
      intro Z Y g _ _ _ _ short
      simp only [empty_inter,card_empty]
      omega
    obtain ⟨x,hx,best⟩ := exists_min_image I (peak R Iᶜ) ne
    have sub : I.erase x ⊆ I := erase_subset _ _
    obtain ⟨X,small,count,rest⟩ := ih _ (erase_ssubset hx)
      (fun T h => free T (h.trans sub)) (l ++ [x]) (by simp [known])
    have hsize := card_le_card small
    have erase := card_erase_add_one hx
    by_cases low : peak R Iᶜ x ≤ A
    · have fresh : x ∉ X := fun h => notMem_erase _ _ (small h)
      have step := words_step R l x (by rwa [known] : peak R l.toFinset x ≤ A)
      refine ⟨insert x X,insert_subset_iff.mpr ⟨hx,small.trans sub⟩,?_,record_step hx small rest⟩
      rw [card_insert_of_notMem fresh,show I.card-(X.card+1) = (I.erase x).card-X.card by omega,
        pow_succ]
      exact count.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ step)).trans_eq (by ac_rfl))
    obtain ⟨y,hy⟩ := not_forall.mp (free I (Subset.refl _) ne)
    obtain ⟨yi,cost⟩ := not_imp.mp hy
    have step := words_step R l x (show peak R l.toFinset x ≤ D by
      rw [known]
      exact (best y yi).trans (not_lt.mp cost))
    refine ⟨X,small.trans sub,?_,skip_step (fun y hy => (not_le.mp low).trans_le (best y hy)) rest⟩
    rw [show I.card-X.card = (I.erase x).card-X.card+1 by omega,pow_succ]
    exact count.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ step)).trans_eq (by ac_rfl))

/-- A single set of low-cost coordinates works for every forced suffix.
The conclusion also allows either of the two cost bounds to be zero. -/
theorem common_steps (free : ∀ T ⊆ I, T.Nonempty → ¬ safe R D T) :
    ∃ X ⊆ I, R.card ≤ n^(r-I.card) * D^(I.card-X.card) * A^X.card ∧
      ∀ (Z Y : Finset (Fin r)) (g : ℕ), Z.card = a+g → Forces R a A Z Y →
        Y ⊆ Z → Disjoint I Y → Y.card < g → g ≤ (I ∩ Z).card → Y.card < (X ∩ Z).card := by
  obtain ⟨X,sub,bound,cover⟩ := greedy_tail (a := a) (A := A) free Iᶜ.toList (toList_toFinset _)
  refine ⟨X,sub,?_,?_⟩
  · have start : (words R []).card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      obtain ⟨_,_,rfl⟩ := mem_image.mp hp
      obtain ⟨_,_,rfl⟩ := mem_image.mp hq
      rfl
    have alphabet (S : Finset (Fin r)) (x : Fin r) : peak R S x ≤ n :=
      Finset.sup_le fun _ _ => (card_le_univ _).trans_eq (Fintype.card_fin n)
    have cost := words_interval R Iᶜ.toList (Nat.zero_le _) le_rfl
      (fun _ _ _ z _ => alphabet _ z)
    rw [List.take_length,List.take_zero,Nat.sub_zero,length_toList,card_compl,
      Fintype.card_fin] at cost
    have init : (words R Iᶜ.toList).card ≤ n^(r-I.card) :=
      cost.trans ((Nat.mul_le_mul_right _ start).trans_eq (one_mul _))
    exact bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ init))
  intro Z Y g size force yz apart short enough
  have h := cover Z Y g size force yz apart short
  rw [min_eq_left enough] at h
  omega

end Stars.Extras
