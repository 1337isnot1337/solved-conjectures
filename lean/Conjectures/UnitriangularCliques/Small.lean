import Conjectures.UnitriangularCliques.Attach

/-!
# The matrices of smaller index are negligible

A noncommuting set of strictly upper triangular `n × n` matrices with `X^(n-2) = 0` has at most
`C q^(N - n - 1)` elements, where `N = n(n-1)/2` and `C` depends only on `n`.
-/

namespace UnitriangularCliques

open Finset Matrix

variable {F : Type*} [Field F] [Fintype F] {k δ : ℕ}

theorem half_bounds {q n : ℕ} (hn : 1 ≤ n) (hq : 2 * n ≤ q) :
    q ≤ 2 * (q - 1) ∧ q ≤ 2 * (q - n) := by omega

/-- Nullity two. -/
theorem card_nullity_two (hk : 2 ≤ k) (hq : 2 * (k + 1) ≤ Fintype.card F)
    (hδ : δ + 2 ≤ k - 1) (I : Finset (Matrix (Fin (k + 1)) (Fin (k + 1)) F))
    (hI : Noncomm (I : Set (Matrix (Fin (k + 1)) (Fin (k + 1)) F)))
    (hcls : ∀ X ∈ I, X ∈ Cls F (k + 1) (δ + 2) 2) :
    I.card * Fintype.card F ^ (k + 2) ≤
      8 * 3 ^ (k + 1) * Fintype.card F ^ (k + 1).choose 2 := by
  have hK : ∀ X ∈ I, LinearMap.ker X.mulVecLin ≤ LinearMap.range X.mulVecLin := fun X hX =>
    ker_le_range (hcls X hX).2.2.2 (by omega) (by
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show δ + 2 ≤ k + 1 - 2 by omega)
      rw [hs, pow_add, (hcls X hX).2.1, zero_mul])
  have h1 := card_mul_le_of_attached (δ := δ)
    (s := (Fintype.card F - 1) * Fintype.card F ^ δ * (Fintype.card F - (k + 1)) *
      (Fintype.card F - (k + 1))) I hI hcls (fun X => rowSpace X ⊔ colSpace X)
    (fun X hX => attached_sum (hcls X hX).1 (hK X hX))
    (fun X hX Y hY => sum_family (hcls X hX).1 (hK X hX) hY)
    (fun X hX => by
      obtain ⟨hSU, h0, h1, hr⟩ := hcls X hX
      obtain ⟨w₁, hw₁, w₂, hw₂, h⟩ := exists_sum hr (X ^ (δ + 1))
      exact le_ncard_family_two hSU h0 h1 (attached_sum hSU (hK X hX)) hw₁ hw₂ h)
  have h2 := ncard_cls_mul_le (F := F) (m := k + 1) (by omega) (δ + 2) 2 (by omega)
  rw [ite_eq_right (by omega), add_zero] at h2
  obtain ⟨h3, h4⟩ := half_bounds (by omega) hq
  set q := Fintype.card F
  have h5 := Nat.mul_le_mul h3 (Nat.mul_le_mul h4 h4)
  calc I.card * q ^ (k + 2) = I.card * q ^ δ * q ^ (k + 1 - (δ + 2)) * (q * (q * q)) := by
        rw [show k + 2 = δ + (k + 1 - (δ + 2)) + 3 by omega, pow_add, pow_add]; ring
    _ ≤ I.card * q ^ δ * q ^ (k + 1 - (δ + 2)) *
        (2 * (q - 1) * (2 * (q - (k + 1)) * (2 * (q - (k + 1))))) := Nat.mul_le_mul_left _ h5
    _ = 8 * (I.card * ((q - 1) * q ^ δ * (q - (k + 1)) * (q - (k + 1))) *
        q ^ (k + 1 - (δ + 2))) := by ring
    _ ≤ 8 * ((Cls F (k + 1) (δ + 2) 2).ncard * q ^ (k + 1 - (δ + 2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
    _ ≤ 8 * (3 ^ (k + 1) * q ^ (k + 1).choose 2) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

theorem card_nullity_three_aux {r : ℕ} (hr3 : 3 ≤ r) (hq : 2 * (k + 1) ≤ Fintype.card F)
    (hδ : δ + 2 ≤ k + 1) (I : Finset (Matrix (Fin (k + 1)) (Fin (k + 1)) F))
    (h1 : I.card * ((Fintype.card F - 1) * Fintype.card F ^ δ * (Fintype.card F - (k + 1))) ≤
      (Cls F (k + 1) (δ + 2) r).ncard) :
    I.card * Fintype.card F ^ (k + 2) ≤
      4 * 3 ^ (k + 1) * Fintype.card F ^ (k + 1).choose 2 := by
  have h2 := ncard_cls_mul_le (F := F) (m := k + 1) (by omega) (δ + 2) r (by omega)
  rw [ite_eq_left hr3] at h2
  obtain ⟨h3, h4⟩ := half_bounds (by omega) hq
  set q := Fintype.card F
  have h5 := Nat.mul_le_mul h3 h4
  calc I.card * q ^ (k + 2) = I.card * q ^ δ * q ^ (k + 1 - (δ + 2) + 1) * (q * q) := by
        rw [show k + 2 = δ + (k + 1 - (δ + 2) + 1) + 2 by omega, pow_add, pow_add]; ring
    _ ≤ I.card * q ^ δ * q ^ (k + 1 - (δ + 2) + 1) *
        (2 * (q - 1) * (2 * (q - (k + 1)))) := Nat.mul_le_mul_left _ h5
    _ = 4 * (I.card * ((q - 1) * q ^ δ * (q - (k + 1))) * q ^ (k + 1 - (δ + 2) + 1)) := by ring
    _ ≤ 4 * ((Cls F (k + 1) (δ + 2) r).ncard * q ^ (k + 1 - (δ + 2) + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
    _ ≤ 4 * (3 ^ (k + 1) * q ^ (k + 1).choose 2) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

/-- Nullity at least three. -/
theorem card_nullity_three {r : ℕ} (hr3 : 3 ≤ r) (hq : 2 * (k + 1) ≤ Fintype.card F)
    (hδ : δ + 2 ≤ k + 1) (I : Finset (Matrix (Fin (k + 1)) (Fin (k + 1)) F))
    (hI : Noncomm (I : Set (Matrix (Fin (k + 1)) (Fin (k + 1)) F)))
    (hcls : ∀ X ∈ I, X ∈ Cls F (k + 1) (δ + 2) r) :
    I.card * Fintype.card F ^ (k + 2) ≤
      8 * 3 ^ (k + 1) * Fintype.card F ^ (k + 1).choose 2 := by
  classical
  let p : Matrix (Fin (k + 1)) (Fin (k + 1)) F → Prop := fun X => ∃ z, X *ᵥ z = fstVec F k
  have hI1 : ∀ X ∈ I.filter p, X ∈ I := fun X hX => (mem_filter.1 hX).1
  have hI2 : ∀ X ∈ I.filter (fun X => ¬ p X), X ∈ I := fun X hX => (mem_filter.1 hX).1
  have h1 := card_mul_le_of_attached (δ := δ)
    (s := (Fintype.card F - 1) * Fintype.card F ^ δ * (Fintype.card F - (k + 1)))
    (I.filter p) (hI.mono (coe_subset.2 (filter_subset _ _))) (fun X hX => hcls X (hI1 X hX))
    rowSpace
    (fun X hX => by
      obtain ⟨z, hz⟩ := (mem_filter.1 hX).2
      exact attached_rowSpace (hcls X (hI1 X hX)).1 hz)
    (fun X hX Y hY => by
      obtain ⟨z, hz⟩ := (mem_filter.1 hX).2
      exact rowSpace_family hz hY)
    (fun X hX => by
      obtain ⟨z, hz⟩ := (mem_filter.1 hX).2
      obtain ⟨hSU, h0, h1, hr⟩ := hcls X (hI1 X hX)
      obtain ⟨w, hw, h⟩ := exists_rowSpace hr (by omega) (X ^ (δ + 1))
      exact le_ncard_family_one hSU h0 h1 (attached_rowSpace hSU hz) hw h)
  have h2 := card_mul_le_of_attached (δ := δ)
    (s := (Fintype.card F - 1) * Fintype.card F ^ δ * (Fintype.card F - (k + 1)))
    (I.filter fun X => ¬ p X) (hI.mono (coe_subset.2 (filter_subset _ _)))
    (fun X hX => hcls X (hI2 X hX)) smallRowSpace
    (fun X hX => attached_smallRowSpace (hcls X (hI2 X hX)).1)
    (fun X hX Y hY => smallRowSpace_family (hcls X (hI2 X hX)).1 hY)
    (fun X hX => by
      have hz : ∀ z, X *ᵥ z ≠ fstVec F k := fun z hz => (mem_filter.1 hX).2 ⟨z, hz⟩
      obtain ⟨hSU, h0, h1, hr⟩ := hcls X (hI2 X hX)
      have hX0 : X ≠ 0 := by
        rintro rfl
        exact h1 (zero_pow (by omega))
      obtain ⟨w, hw, h⟩ := exists_smallRowSpace hSU hX0 hz δ
      exact le_ncard_family_one hSU h0 h1 (attached_smallRowSpace hSU) hw h)
  have h3 := card_nullity_three_aux hr3 hq hδ _ h1
  have h4 := card_nullity_three_aux hr3 hq hδ _ h2
  rw [← card_filter_add_card_filter_not (s := I) p, add_mul]
  calc _ ≤ _ := Nat.add_le_add h3 h4
    _ = _ := by ring

omit [Fintype F] in
/-- Every nonzero matrix with `X^(n-2) = 0` lies in one of the classes. -/
theorem exists_cls (hk : 1 ≤ k) {X : Matrix (Fin (k + 1)) (Fin (k + 1)) F} (hX : StrictUpper X)
    (h0 : X ^ (k - 1) = 0) (hX0 : X ≠ 0) :
    ∃ δ r, δ + 2 ≤ k - 1 ∧ 2 ≤ r ∧ r ≤ k + 1 ∧ X ∈ Cls F (k + 1) (δ + 2) r := by
  classical
  have hex : ∃ d, X ^ d = 0 := ⟨_, h0⟩
  have h1 := Nat.find_spec hex
  have h2 := Nat.find_min' hex h0
  have h3 : 2 ≤ Nat.find hex := by
    by_contra! h
    interval_cases h4 : Nat.find hex
    · rw [pow_zero] at h1
      exact one_ne_zero h1
    · rw [pow_one] at h1
      exact hX0 h1
  have h5 := Matrix.rank_le_width X
  refine ⟨Nat.find hex - 2, k + 1 - X.rank, by omega, ?_, by omega, ?_⟩
  · exact two_le_nullity (X := X) (by omega) (by omega) h0
  · rw [Nat.sub_add_cancel h3]
    exact ⟨hX, h1, Nat.find_min hex (by omega), by omega⟩

/-- The bound for all matrices of smaller index, for `q ≥ 2n`. -/
theorem card_small_mul_le (hk : 2 ≤ k) (hq : 2 * (k + 1) ≤ Fintype.card F)
    (I : Finset (Matrix (Fin (k + 1)) (Fin (k + 1)) F))
    (hI : Noncomm (I : Set (Matrix (Fin (k + 1)) (Fin (k + 1)) F)))
    (hsub : ∀ X ∈ I, StrictUpper X ∧ X ^ (k - 1) = 0 ∧ X ≠ 0) :
    I.card * Fintype.card F ^ (k + 2) ≤
      (k + 2) ^ 2 * (8 * 3 ^ (k + 1)) * Fintype.card F ^ (k + 1).choose 2 := by
  classical
  let J : ℕ × ℕ → Finset (Matrix (Fin (k + 1)) (Fin (k + 1)) F) := fun p =>
    I.filter fun X => X ∈ Cls F (k + 1) (p.1 + 2) p.2 ∧ p.1 + 2 ≤ k - 1 ∧ 2 ≤ p.2
  have h1 : I ⊆ (range (k + 2) ×ˢ range (k + 2)).biUnion J := by
    intro X hX
    obtain ⟨hSU, h0, hne⟩ := hsub X hX
    obtain ⟨δ, r, h1, h2, h3, h4⟩ := exists_cls (by omega) hSU h0 hne
    exact mem_biUnion.2 ⟨(δ, r), mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩,
      mem_filter.2 ⟨hX, h4, h1, h2⟩⟩
  have h2 : ∀ p ∈ range (k + 2) ×ˢ range (k + 2), (J p).card * Fintype.card F ^ (k + 2) ≤
      8 * 3 ^ (k + 1) * Fintype.card F ^ (k + 1).choose 2 := by
    intro p _
    have hJ : Noncomm (J p : Set (Matrix (Fin (k + 1)) (Fin (k + 1)) F)) :=
      hI.mono (coe_subset.2 (filter_subset _ _))
    rcases (J p).eq_empty_or_nonempty with e | ⟨X, hX⟩
    · rw [e]; simp
    obtain ⟨-, -, h3, h4⟩ := mem_filter.1 hX
    have hcls : ∀ X ∈ J p, X ∈ Cls F (k + 1) (p.1 + 2) p.2 := fun X hX => (mem_filter.1 hX).2.1
    rcases eq_or_lt_of_le h4 with h5 | h5
    · rw [← h5] at hcls
      exact card_nullity_two hk hq h3 _ hJ hcls
    · exact card_nullity_three h5 hq (by omega) _ hJ hcls
  calc I.card * Fintype.card F ^ (k + 2)
      ≤ (∑ p ∈ range (k + 2) ×ˢ range (k + 2), (J p).card) * Fintype.card F ^ (k + 2) :=
        Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)
    _ ≤ ∑ _p ∈ range (k + 2) ×ˢ range (k + 2),
          8 * 3 ^ (k + 1) * Fintype.card F ^ (k + 1).choose 2 := by
        rw [sum_mul]; exact sum_le_sum h2
    _ = _ := by rw [sum_const, card_product, card_range, smul_eq_mul]; ring

theorem ncard_strictUpper_le (n : ℕ) : {X : Matrix (Fin n) (Fin n) F | StrictUpper X}.ncard ≤
    Fintype.card F ^ (n * n) := by
  refine (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans ?_
  classical
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  change Fintype.card (Fin n → Fin n → F) ≤ _
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]

/-- A constant depending only on the dimension `n = k + 1`. -/
def smallConst (k : ℕ) : ℕ :=
  1 + (k + 2) ^ 2 * (8 * 3 ^ (k + 1)) + (2 * (k + 1)) ^ ((k + 1) * (k + 1))

variable (F) in
/-- A noncommuting set of matrices with `X^(n-2) = 0` has at most `C q^(N-n-1)` elements, in
dimension `n = k + 1 ≥ 4`, where `C = smallConst k` depends only on `n`. -/
theorem ncMax_small_le (hk : 3 ≤ k) :
    ncMax {X : Matrix (Fin (k + 1)) (Fin (k + 1)) F | StrictUpper X ∧ X ^ (k - 1) = 0} ≤
      smallConst k * Fintype.card F ^ ((k + 1).choose 2 - (k + 2)) := by
  classical
  rw [smallConst]
  obtain ⟨-, I, hIs, hI, hIc⟩ := isNcMax_ncMax
    {X : Matrix (Fin (k + 1)) (Fin (k + 1)) F | StrictUpper X ∧ X ^ (k - 1) = 0}
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have hp : 0 < Fintype.card F ^ ((k + 1).choose 2 - (k + 2)) := pow_pos hq _
  rw [← hIc]
  rcases le_or_gt (2 * (k + 1)) (Fintype.card F) with h | h
  · have h1 := card_small_mul_le (by omega) h (I.erase 0)
      (hI.mono (coe_subset.2 (erase_subset _ _))) (fun X hX => by
        obtain ⟨h1, h2⟩ := mem_erase.1 hX
        exact ⟨(hIs h2).1, (hIs h2).2, h1⟩)
    have h2 : k + 2 ≤ (k + 1).choose 2 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have h3 : (j + 3 + 1).choose 2 = (j + 3).choose 2 + (j + 3) := by
        rw [Nat.choose_succ_succ' (j + 3) 1, Nat.choose_one_right, add_comm]
      have h4 : (3).choose 2 ≤ (j + 3).choose 2 := Nat.choose_le_choose 2 (by omega)
      have h5 : (3).choose 2 = 3 := rfl
      omega
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' h2
    rw [hs, Nat.add_sub_cancel] at hp ⊢
    rw [hs] at h1
    rw [pow_add _ s, ← mul_assoc] at h1
    have h3 := Nat.le_of_mul_le_mul_right h1 (pow_pos hq _)
    have h4 := pred_card_le_card_erase (s := I) (a := 0)
    calc I.card ≤ 1 + (I.erase 0).card := by omega
      _ ≤ Fintype.card F ^ s + (k + 2) ^ 2 * (8 * 3 ^ (k + 1)) * Fintype.card F ^ s +
          (2 * (k + 1)) ^ ((k + 1) * (k + 1)) * Fintype.card F ^ s :=
            (Nat.add_le_add hp h3).trans (Nat.le_add_right _ _)
      _ = _ := by ring
  · have h1 : I.card ≤ Fintype.card F ^ ((k + 1) * (k + 1)) := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard (fun X hX => (hIs hX).1) (Set.toFinite _)).trans
        (ncard_strictUpper_le _)
    calc I.card ≤ (2 * (k + 1)) ^ ((k + 1) * (k + 1)) * 1 := by
          rw [mul_one]; exact h1.trans (Nat.pow_le_pow_left h.le _)
      _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left _ _) hp

end UnitriangularCliques
