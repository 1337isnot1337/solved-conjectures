import Conjectures.IntersectingFamilyDegree.Large

/-!
# Full stars and the example with `n = 2k + 1`

The exact degrees of a full star and of the family that shows that the bound fails at `n = 2k + 1`.
-/

open Finset

namespace IntersectingFamilyDegree

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The full star: all `k`-sets that contain `z`. -/
def fullStar (k : ℕ) (z : α) : Finset (Finset α) := (powersetCard k univ).filter fun K => z ∈ K

lemma fullStar_intersecting (k : ℕ) (z : α) :
    (fullStar k z : Set (Finset α)).Intersecting := by
  intro K hK L hL hd
  exact disjoint_left.1 hd (mem_filter.1 (mem_coe.1 hK)).2 (mem_filter.1 (mem_coe.1 hL)).2

/-- The degree in a full star of a point other than its centre. -/
lemma degree_fullStar {k : ℕ} (hk : 2 ≤ k) {z i : α} (hi : i ≠ z) :
    degree (fullStar k z) i = (Fintype.card α - 2).choose (k - 2) := by
  rw [← card_univ, ← card_pair hi, ← card_supersets (subset_univ {i, z}) k
    (by rw [card_pair hi]; exact hk), degree, fullStar, filter_filter]
  congr 1
  refine filter_congr fun K _ => ?_
  rw [insert_subset_iff, singleton_subset_iff, and_comm]

/-- The degree of the centre of a full star. -/
lemma degree_fullStar_center {k : ℕ} (hk : 1 ≤ k) (z : α) :
    degree (fullStar k z) z = (Fintype.card α - 1).choose (k - 1) := by
  rw [← card_univ, ← card_singleton z, ← card_supersets (subset_univ {z}) k
    (by rw [card_singleton]; exact hk), degree, fullStar, filter_filter]
  congr 1
  refine filter_congr fun K _ => ?_
  rw [singleton_subset_iff, and_self]

/-- All `k`-subsets of `A`, and all `k`-sets through `z` that meet each of them. -/
def gapFamily (k : ℕ) (z : α) (A : Finset α) : Finset (Finset α) :=
  (powersetCard k univ).filter fun K => K ⊆ A ∨ (z ∈ K ∧ ∀ L ∈ powersetCard k A, ¬ Disjoint K L)

section Gap

variable {k : ℕ} {z : α} {A : Finset α}

omit [Fintype α] in
lemma meets_iff (hA : #A = k + 1) (K : Finset α) :
    (∀ L ∈ powersetCard k A, ¬ Disjoint K L) ↔ 2 ≤ #(K ∩ A) := by
  have hc : #(A \ K) + #(K ∩ A) = k + 1 := by
    rw [← hA, inter_comm]; exact card_sdiff_add_card_inter A K
  constructor
  · intro h
    by_contra hh
    obtain ⟨L, hL, hLc⟩ := exists_subset_card_eq (s := A \ K) (n := k) (by omega)
    exact h L (mem_powersetCard.2 ⟨hL.trans sdiff_subset, hLc⟩)
      (disjoint_left.2 fun x hx hxL => (mem_sdiff.1 (hL hxL)).2 hx)
  · intro h L hL hd
    rw [mem_powersetCard] at hL
    have : L ⊆ A \ K := fun x hx => mem_sdiff.2 ⟨hL.1 hx, fun hxK => disjoint_left.1 hd hxK hx⟩
    have := card_le_card this
    omega

lemma mem_gapFamily (hA : #A = k + 1) {K : Finset α} :
    K ∈ gapFamily k z A ↔ #K = k ∧ (K ⊆ A ∨ (z ∈ K ∧ 2 ≤ #(K ∩ A))) := by
  rw [gapFamily, mem_filter, mem_powersetCard, meets_iff hA]; simp

lemma gapFamily_intersecting (hk : 2 ≤ k) (hA : #A = k + 1) :
    (gapFamily k z A : Set (Finset α)).Intersecting := by
  -- two subsets of `A` with more than `k + 1` elements together meet
  have key : ∀ X Y : Finset α, k + 2 ≤ #(X ∩ A) + #(Y ∩ A) → ¬ Disjoint X Y := by
    intro X Y h hd
    have h1 := card_le_card (union_subset (inter_subset_right (s₁ := X) (s₂ := A))
      (inter_subset_right (s₁ := Y)))
    rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left hd)), hA] at h1
    omega
  intro K hK L hL
  rw [mem_coe, mem_gapFamily hA] at hK hL
  rcases hK.2 with h1 | h1 <;> rcases hL.2 with h2 | h2
  · refine key K L ?_
    rw [inter_eq_left.2 h1, inter_eq_left.2 h2, hK.1, hL.1]; omega
  · refine key K L ?_
    rw [inter_eq_left.2 h1, hK.1]; omega
  · refine key K L ?_
    rw [inter_eq_left.2 h2, hL.1]; omega
  · exact fun hd => disjoint_left.1 hd h1.1 h2.1

/-- The number of `k`-sets through `z` with a given trace on `A`. -/
lemma card_with_trace (hn : Fintype.card α = 2 * k + 1) (hA : #A = k + 1) (hz : z ∉ A)
    {S : Finset α} (hS : S ⊆ A) (hSk : #S + 1 ≤ k) :
    #((powersetCard k univ).filter fun K => z ∈ K ∧ K ∩ A = S)
      = (k - 1).choose (k - 1 - #S) := by
  obtain ⟨B, hB⟩ : ∃ B, B = univ \ insert z A := ⟨_, rfl⟩
  have hBc : #B = k - 1 := by
    rw [hB, card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hz, hn, hA]
    omega
  have hBm : ∀ x, x ∈ B ↔ x ≠ z ∧ x ∉ A := by intro x; rw [hB]; simp
  have hzS : z ∉ S := fun h => hz (hS h)
  rw [← hBc, ← card_powersetCard]
  refine card_bij' (fun K _ => K ∩ B) (fun L _ => insert z (S ∪ L)) ?_ ?_ ?_ ?_
  · intro K hK
    rw [mem_filter, mem_powersetCard] at hK
    refine mem_powersetCard.2 ⟨inter_subset_right, ?_⟩
    have e : K = insert z (S ∪ (K ∩ B)) := by
      ext x
      rw [mem_insert, mem_union, mem_inter, hBm, ← hK.2.2, mem_inter]
      by_cases hx : x = z
      · simp [hx, hK.2.1]
      · tauto
    have h1 : #K = #S + #(K ∩ B) + 1 := by
      conv_lhs => rw [e]
      rw [card_insert_of_notMem, card_union_of_disjoint]
      · exact disjoint_left.2 fun x hx hx' => ((hBm x).1 (mem_inter.1 hx').2).2 (hS hx)
      · rw [mem_union, not_or]
        exact ⟨hzS, fun h => ((hBm z).1 (mem_inter.1 h).2).1 rfl⟩
    omega
  · intro L hL
    rw [mem_powersetCard] at hL
    have hd : Disjoint S L := disjoint_left.2 fun x hx hx' => ((hBm x).1 (hL.1 hx')).2 (hS hx)
    have hzL : z ∉ S ∪ L := by
      rw [mem_union, not_or]; exact ⟨hzS, fun h => ((hBm z).1 (hL.1 h)).1 rfl⟩
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, mem_insert_self _ _, ?_⟩
    · rw [card_insert_of_notMem hzL, card_union_of_disjoint hd, hL.2]; omega
    · ext x
      rw [mem_inter, mem_insert, mem_union]
      constructor
      · rintro ⟨rfl | h1 | h1, h2⟩
        · exact absurd h2 hz
        · exact h1
        · exact absurd h2 ((hBm x).1 (hL.1 h1)).2
      · exact fun h => ⟨Or.inr (Or.inl h), hS h⟩
  · intro K hK
    rw [mem_filter] at hK
    ext x
    rw [mem_insert, mem_union, mem_inter, hBm, ← hK.2.2, mem_inter]
    by_cases hx : x = z
    · simp [hx, hK.2.1]
    · tauto
  · intro L hL
    rw [mem_powersetCard] at hL
    ext x
    rw [mem_inter, mem_insert, mem_union]
    constructor
    · rintro ⟨rfl | h1 | h1, h2⟩
      · exact absurd rfl ((hBm x).1 h2).1
      · exact absurd (hS h1) ((hBm x).1 h2).2
      · exact h1
    · exact fun h => ⟨Or.inr (Or.inr h), hL.1 h⟩

/-- Each point of `A` gains `k` sets over the full star and loses `k - 1`. -/
theorem degree_gapFamily (hk : 2 ≤ k) (hn : Fintype.card α = 2 * k + 1) (hA : #A = k + 1)
    (hz : z ∉ A) {a : α} (ha : a ∈ A) :
    degree (gapFamily k z A) a = (2 * k - 1).choose (k - 2) + 1 := by
  have haz : a ≠ z := fun h => hz (h ▸ ha)
  have hstar := degree_fullStar hk haz
  rw [hn, show 2 * k + 1 - 2 = 2 * k - 1 by omega] at hstar
  have h1 : #((powersetCard k A).filter fun K => {a} ⊆ K) = k := by
    rw [card_supersets (singleton_subset_iff.2 ha) k (by rw [card_singleton]; omega),
      card_singleton, hA, Nat.add_sub_cancel, Nat.choose_symm (by omega), Nat.choose_one_right]
  have h2 := card_with_trace hn hA hz (singleton_subset_iff.2 ha) (by rw [card_singleton]; omega)
  rw [card_singleton, Nat.choose_symm (by omega : 1 ≤ k - 1), Nat.choose_one_right] at h2
  -- the family through `a`, and the star through `a`
  have e1 : (gapFamily k z A).filter (fun K => a ∈ K)
      = (powersetCard k A).filter (fun K => {a} ⊆ K)
        ∪ (powersetCard k univ).filter fun K => (z ∈ K ∧ a ∈ K) ∧ 2 ≤ #(K ∩ A) := by
    ext K
    rw [mem_filter, mem_gapFamily hA, mem_union, mem_filter, mem_filter, mem_powersetCard,
      mem_powersetCard, singleton_subset_iff]
    have := subset_univ K
    tauto
  have e2 : (fullStar k z).filter (fun K => a ∈ K)
      = ((powersetCard k univ).filter fun K => (z ∈ K ∧ a ∈ K) ∧ 2 ≤ #(K ∩ A))
        ∪ (powersetCard k univ).filter fun K => z ∈ K ∧ K ∩ A = {a} := by
    ext K
    rw [fullStar, mem_filter, mem_filter, mem_union, mem_filter, mem_filter]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩
      by_cases h6 : 2 ≤ #(K ∩ A)
      · exact Or.inl ⟨h3, ⟨h4, h5⟩, h6⟩
      · refine Or.inr ⟨h3, h4, (eq_of_subset_of_card_le
          (singleton_subset_iff.2 (mem_inter.2 ⟨h5, ha⟩)) ?_).symm⟩
        rw [card_singleton]; omega
    · rintro (⟨h3, ⟨h4, h5⟩, -⟩ | ⟨h3, h4, h5⟩)
      · exact ⟨⟨h3, h4⟩, h5⟩
      · have : a ∈ K ∩ A := by rw [h5]; exact mem_singleton_self a
        exact ⟨⟨h3, h4⟩, (mem_inter.1 this).1⟩
  rw [degree, e2, card_union_of_disjoint, h2] at hstar
  · rw [degree, e1, card_union_of_disjoint, h1]
    · omega
    · rw [disjoint_left]
      intro K hK hK'
      exact hz ((mem_powersetCard.1 (mem_filter.1 hK).1).1 (mem_filter.1 hK').2.1.1)
  · rw [disjoint_left]
    intro K hK hK'
    have h3 := (mem_filter.1 hK).2.2
    rw [(mem_filter.1 hK').2.2, card_singleton] at h3
    omega

/-- The degree of the centre: `k²` sets of the full star are missing. -/
theorem degree_gapFamily_center (hk : 2 ≤ k) (hn : Fintype.card α = 2 * k + 1) (hA : #A = k + 1)
    (hz : z ∉ A) : degree (gapFamily k z A) z + k ^ 2 = (2 * k).choose (k - 1) := by
  have hstar := degree_fullStar_center (by omega : 1 ≤ k) z
  rw [hn, Nat.add_sub_cancel] at hstar
  obtain ⟨P, hP⟩ : ∃ P : Finset (Finset α), P = insert ∅ (A.image fun a => {a}) := ⟨_, rfl⟩
  have hPm : ∀ S : Finset α, S ∈ P ↔ S ⊆ A ∧ #S ≤ 1 := by
    intro S
    rw [hP, mem_insert, mem_image]
    constructor
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · simp
      · simp [ha]
    · rintro ⟨h1, h2⟩
      rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨a, h1 ha, eq_of_subset_of_card_le (singleton_subset_iff.2 ha) ?_⟩
        rw [card_singleton]; exact h2
  have e2 : (fullStar k z).filter (fun K => z ∈ K)
      = (gapFamily k z A).filter (fun K => z ∈ K)
        ∪ P.biUnion fun S => (powersetCard k univ).filter fun K => z ∈ K ∧ K ∩ A = S := by
    ext K
    rw [fullStar, mem_filter, mem_filter, mem_union, mem_filter, mem_gapFamily hA, mem_biUnion,
      mem_powersetCard]
    constructor
    · rintro ⟨⟨h3, h4⟩, -⟩
      by_cases h6 : 2 ≤ #(K ∩ A)
      · exact Or.inl ⟨⟨h3.2, Or.inr ⟨h4, h6⟩⟩, h4⟩
      · exact Or.inr ⟨K ∩ A, (hPm _).2 ⟨inter_subset_right, by omega⟩,
          mem_filter.2 ⟨mem_powersetCard.2 h3, h4, rfl⟩⟩
    · rintro (⟨⟨h3, -⟩, h4⟩ | ⟨S, -, h3⟩)
      · exact ⟨⟨⟨subset_univ _, h3⟩, h4⟩, h4⟩
      · rw [mem_filter, mem_powersetCard] at h3
        exact ⟨⟨h3.1, h3.2.1⟩, h3.2.1⟩
  have h7 : #(P.biUnion fun S => (powersetCard k univ).filter fun K => z ∈ K ∧ K ∩ A = S)
      = k ^ 2 := by
    rw [card_biUnion, sum_congr rfl fun S hS => card_with_trace hn hA hz ((hPm S).1 hS).1
      (by have := ((hPm S).1 hS).2; omega), hP, sum_insert, sum_image]
    · simp only [card_empty, card_singleton, Nat.sub_zero, Nat.choose_self, sum_const, hA,
        smul_eq_mul]
      rw [Nat.choose_symm (by omega : 1 ≤ k - 1), Nat.choose_one_right]
      obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    · intro a _ b _ h; exact singleton_injective h
    · rw [mem_image]
      rintro ⟨a, -, h⟩
      exact singleton_ne_empty a h
    · intro S _ S' _ hSS
      rw [Function.onFun, disjoint_left]
      intro K hK hK'
      exact hSS ((mem_filter.1 hK).2.2.symm.trans (mem_filter.1 hK').2.2)
  rw [degree, e2, card_union_of_disjoint, h7] at hstar
  · exact hstar
  · rw [disjoint_left]
    intro K hK hK'
    obtain ⟨S, hS, hKS⟩ := mem_biUnion.1 hK'
    rw [mem_filter, mem_gapFamily hA] at hK
    have h8 := (mem_filter.1 hKS).2.2
    rcases hK.1.2 with h9 | h9
    · exact hz (h9 hK.2)
    · have := ((hPm S).1 hS).2
      rw [h8] at h9; omega

/-- The degree of the centre exceeds the bound for `k ≥ 4`. -/
theorem lt_degree_gapFamily_center (hk : 4 ≤ k) (hn : Fintype.card α = 2 * k + 1)
    (hA : #A = k + 1) (hz : z ∉ A) :
    (2 * k - 1).choose (k - 2) < degree (gapFamily k z A) z := by
  have h1 := degree_gapFamily_center (by omega) hn hA hz
  have h2 := Nat.choose_succ_succ' (2 * k - 1) (k - 2)
  rw [show 2 * k - 1 + 1 = 2 * k by omega, show k - 2 + 1 = k - 1 by omega] at h2
  have h3 : (2 * k - 1).choose 3 ≤ (2 * k - 1).choose (k - 1) :=
    choose_mono_half (by omega) (by omega)
  have h4 : k ^ 2 < (2 * k - 1).choose 3 := by
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 4 := ⟨k - 4, by omega⟩
    have h5 := Nat.descFactorial_eq_factorial_mul_choose (2 * (q + 4) - 1) 3
    rw [show 2 * (q + 4) - 1 = 2 * q + 7 by omega] at h5 ⊢
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero,
      show 2 * q + 7 - 2 = 2 * q + 5 by omega, show 2 * q + 7 - 1 = 2 * q + 6 by omega,
      show (3).factorial = 6 by rfl] at h5
    nlinarith
  omega

end Gap

end IntersectingFamilyDegree
