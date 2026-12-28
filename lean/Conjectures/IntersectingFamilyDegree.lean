import Mathlib.Data.Multiset.Sort
import Conjectures.IntersectingFamilyDegree.Examples
import Conjectures.IntersectingFamilyDegree.FixedRank

/-!
# The `(k+2)`-nd largest degree of an intersecting family

For a family `F` of `k`-subsets of `[n]`, the degree of a point is the number of members that contain
it, and `nthDegree F j` is the `j`-th entry of the decreasing list of all degrees, with ties.

* `degree_bound`: for all large `k` and every `n ≥ 2k + 2`, the `(k+2)`-nd largest degree of an
  intersecting family is at most `(n-2).choose (k-2)`.
* `nthDegree_fullStar`: a full star attains equality.
* `bound_fails`: at `n = 2k + 1` the bound fails for every `k ≥ 4`.
* `exists_absolute_constant`: an absolute constant `M` works in `n ≥ 2k + M` for all ranks `k ≥ 1`.
* `three_le_of_absolute_constant`: every such `M` is at least three.

All statements are proved without unproved hypotheses.
-/

open Finset

namespace IntersectingFamilyDegree

variable {n : ℕ}

/-- The degrees of all points in decreasing order, with ties. -/
def degreeSeq (F : Finset (Finset (Fin n))) : List ℕ :=
  ((univ : Finset (Fin n)).val.map (degree F)).sort (· ≥ ·)

/-- The `j`-th largest degree, for `1 ≤ j ≤ n`. -/
def nthDegree (F : Finset (Finset (Fin n))) (j : ℕ) : ℕ := (degreeSeq F).getD (j - 1) 0

/-- In a decreasing list the entry with index `j` exceeds `B` exactly if more than `j` entries do. -/
lemma lt_getD_iff {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (B j : ℕ) :
    B < l.getD j 0 ↔ j < l.countP (B < ·) := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    by_cases ha : B < a
    · rw [List.countP_cons_of_pos (by simpa using ha)]
      cases j with
      | zero => simpa using ha
      | succ j => rw [List.getD_cons_succ, ih hl.2]; omega
    · have h0 : l.countP (B < ·) = 0 := by
        rw [List.countP_eq_zero]
        intro b hb
        have := hl.1 b hb
        simp only [decide_eq_true_eq]; omega
      rw [List.countP_cons_of_neg (by simpa using ha), h0]
      cases j with
      | zero => simpa using ha
      | succ j => rw [List.getD_cons_succ, ih hl.2, h0]; omega

/-- The `j`-th largest degree exceeds `B` exactly if at least `j` points have degree above `B`. -/
theorem lt_nthDegree_iff (F : Finset (Finset (Fin n))) (B : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    B < nthDegree F j ↔ j ≤ #(univ.filter fun i => B < degree F i) := by
  have h1 : (degreeSeq F).countP (B < ·) = #(univ.filter fun i => B < degree F i) := by
    rw [← Multiset.coe_countP, degreeSeq, Multiset.sort_eq, Multiset.countP_map]
    rfl
  have h2 : (degreeSeq F).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  rw [nthDegree, lt_getD_iff h2, h1]
  omega

lemma nthDegree_le_of_not {F : Finset (Finset (Fin n))} {k : ℕ} (hk : F ⊆ powersetCard k univ)
    (hI : (F : Set (Finset (Fin n))).Intersecting)
    (h : ∀ T : Finset (Fin n), ¬ Counterexample F T k) :
    nthDegree F (k + 2) ≤ (n - 2).choose (k - 2) := by
  by_contra hh
  rw [not_le, lt_nthDegree_iff F _ (by omega)] at hh
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hh
  exact h T ⟨hk, hI, hTc, fun i hi => by
    rw [Fintype.card_fin]; exact (mem_filter.1 (hT hi)).2⟩

/-- **The sharp eventual degree bound.** For every sufficiently large `k` and every `n ≥ 2k + 2`,
the `(k+2)`-nd largest degree of an intersecting family of `k`-subsets of `[n]` is at most
`(n-2).choose (k-2)`. -/
theorem degree_bound : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n ≥ 2 * k + 2,
    ∀ F ⊆ powersetCard k (univ : Finset (Fin n)), (F : Set (Finset (Fin n))).Intersecting →
      nthDegree F (k + 2) ≤ (n - 2).choose (k - 2) := by
  obtain ⟨k₀, h⟩ := no_counterexample
  refine ⟨k₀, fun k hk n hn F hF hI => nthDegree_le_of_not hF hI fun T => ?_⟩
  exact h hk (by rw [Fintype.card_fin]; exact hn)

/-- **Equality.** The full star is an intersecting family of `k`-sets and attains the bound. -/
theorem nthDegree_fullStar {k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 2 ≤ n) (z : Fin n) :
    fullStar k z ⊆ powersetCard k univ ∧ (fullStar k z : Set (Finset (Fin n))).Intersecting ∧
      nthDegree (fullStar k z) (k + 2) = (n - 2).choose (k - 2) := by
  have hdeg : ∀ i, i ≠ z → degree (fullStar k z) i = (n - 2).choose (k - 2) := fun i hi => by
    rw [degree_fullStar hk hi, Fintype.card_fin]
  refine ⟨filter_subset _ _, fullStar_intersecting k z, le_antisymm ?_ ?_⟩
  · by_contra hh
    rw [not_le, lt_nthDegree_iff _ _ (by omega)] at hh
    have h1 : (univ.filter fun i => (n - 2).choose (k - 2) < degree (fullStar k z) i) ⊆ {z} := by
      intro i hi
      rw [mem_singleton]
      by_contra hiz
      exact absurd (mem_filter.1 hi).2 (by rw [hdeg i hiz]; exact lt_irrefl _)
    have := card_le_card h1
    rw [card_singleton] at this
    omega
  · have hpos : 0 < (n - 2).choose (k - 2) := Nat.choose_pos (by omega)
    have h1 : (n - 2).choose (k - 2) - 1 < nthDegree (fullStar k z) (k + 2) := by
      rw [lt_nthDegree_iff _ _ (by omega)]
      have h2 : univ.erase z
          ⊆ univ.filter fun i => (n - 2).choose (k - 2) - 1 < degree (fullStar k z) i := by
        intro i hi
        rw [mem_filter, hdeg i (mem_erase.1 hi).1]
        exact ⟨mem_univ _, by omega⟩
      have := card_le_card h2
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
      omega
    omega

/-- **The bound fails at `n = 2k + 1`** for every `k ≥ 4`: the family `gapFamily k z A` is
intersecting and its `(k+2)`-nd largest degree exceeds `(n-2).choose (k-2)`. -/
theorem bound_fails {k : ℕ} (hk : 4 ≤ k) {z : Fin (2 * k + 1)} {A : Finset (Fin (2 * k + 1))}
    (hA : #A = k + 1) (hz : z ∉ A) :
    gapFamily k z A ⊆ powersetCard k univ ∧
      (gapFamily k z A : Set (Finset (Fin (2 * k + 1)))).Intersecting ∧
      (2 * k + 1 - 2).choose (k - 2) < nthDegree (gapFamily k z A) (k + 2) := by
  refine ⟨filter_subset _ _, gapFamily_intersecting (by omega) hA, ?_⟩
  rw [lt_nthDegree_iff _ _ (by omega), show 2 * k + 1 - 2 = 2 * k - 1 by omega]
  have h1 : insert z A ⊆ univ.filter fun i => (2 * k - 1).choose (k - 2)
      < degree (gapFamily k z A) i := by
    intro i hi
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_insert.1 hi with rfl | hi
    · exact lt_degree_gapFamily_center hk (Fintype.card_fin _) hA hz
    · rw [degree_gapFamily (by omega) (Fintype.card_fin _) hA hz hi]; omega
  have := card_le_card h1
  rw [card_insert_of_notMem hz, hA] at this
  omega

/-- The failure at `n = 2k + 1` for all sufficiently large `k`, without reference to the family. -/
theorem bound_fails_eventually : ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∃ F ⊆ powersetCard k (univ : Finset (Fin (2 * k + 1))),
      (F : Set (Finset (Fin (2 * k + 1)))).Intersecting ∧
      (2 * k + 1 - 2).choose (k - 2) < nthDegree F (k + 2) := by
  refine ⟨4, fun k hk => ?_⟩
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin (2 * k + 1))).erase 0) (n := k + 1) (by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
  exact ⟨_, bound_fails hk hAc fun h => (mem_erase.1 (hA h)).1 rfl⟩

/-- For `k = 1` the third largest degree is zero. -/
lemma nthDegree_rank_one {F : Finset (Finset (Fin n))} (hF : F ⊆ powersetCard 1 univ)
    (hI : (F : Set (Finset (Fin n))).Intersecting) : nthDegree F (1 + 2) = 0 := by
  by_contra hh
  have h1 := (lt_nthDegree_iff F 0 (by omega : 1 ≤ 1 + 2)).1 (Nat.pos_of_ne_zero hh)
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega :
    1 < #(univ.filter fun i => 0 < degree F i))
  have hmem : ∀ x, x ∈ univ.filter (fun i => 0 < degree F i) → {x} ∈ F := by
    intro x hx
    obtain ⟨K, hK⟩ := card_pos.1 (mem_filter.1 hx).2
    rw [mem_filter] at hK
    obtain ⟨y, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 (hF hK.1)).2
    rw [mem_singleton.1 hK.2]; exact hK.1
  exact hI (mem_coe.2 (hmem i hi)) (mem_coe.2 (hmem j hj)) (disjoint_singleton.2 hij)

/-- **An absolute constant.** There is an `M` such that the bound holds for all `k ≥ 1` and all
`n ≥ 2k + M`. For `k = 1` the right side is zero by convention. -/
theorem exists_absolute_constant : ∃ M : ℕ, ∀ k ≥ 1, ∀ n ≥ 2 * k + M,
    ∀ F ⊆ powersetCard k (univ : Finset (Fin n)), (F : Set (Finset (Fin n))).Intersecting →
      nthDegree F (k + 2) ≤ if k = 1 then 0 else (n - 2).choose (k - 2) := by
  obtain ⟨k₀, h⟩ := degree_bound
  refine ⟨k₀ ^ 3 + 2, fun k hk n hn F hF hI => ?_⟩
  split_ifs with h1
  · subst h1; exact (nthDegree_rank_one hF hI).le
  · rcases le_or_gt k₀ k with h2 | h2
    · exact h k h2 n (by omega) F hF hI
    · refine nthDegree_le_of_not hF hI fun T hT => hT.absurd_of_cube (by omega) ?_
      have := Nat.pow_le_pow_left h2.le 3
      rw [Fintype.card_fin]; omega

/-- The bound also fails for `k = 3` and `n = 7`, so `bound_fails` holds for every `k ≥ 3`. -/
theorem bound_fails_of_three_le {k : ℕ} (hk : 3 ≤ k) {z : Fin (2 * k + 1)}
    {A : Finset (Fin (2 * k + 1))} (hA : #A = k + 1) (hz : z ∉ A) :
    gapFamily k z A ⊆ powersetCard k univ ∧
      (gapFamily k z A : Set (Finset (Fin (2 * k + 1)))).Intersecting ∧
      (2 * k + 1 - 2).choose (k - 2) < nthDegree (gapFamily k z A) (k + 2) := by
  rcases hk.eq_or_lt with rfl | hk
  · refine ⟨filter_subset _ _, gapFamily_intersecting (by omega) hA, ?_⟩
    have hc := degree_gapFamily_center (by omega) (Fintype.card_fin _) hA hz
    have h6 : Nat.choose (2 * 3) (3 - 1) = 15 := by decide
    have h5 : Nat.choose (2 * 3 - 1) (3 - 2) = 5 := by decide
    rw [h6] at hc
    rw [show 2 * 3 + 1 - 2 = 2 * 3 - 1 by omega, h5, lt_nthDegree_iff _ _ (by omega)]
    have h1 : insert z A ⊆ univ.filter fun i => 5 < degree (gapFamily 3 z A) i := by
      intro i hi
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_insert.1 hi with rfl | hi
      · omega
      · rw [degree_gapFamily (by omega) (Fintype.card_fin _) hA hz hi, h5]; omega
    have := card_le_card h1
    rwa [card_insert_of_notMem hz, hA] at this
  · exact bound_fails hk hA hz

/-- The subset of `Fin 10` whose elements are the positions of the binary digits one of `m`. -/
def bitSet (m : ℕ) : Finset (Fin 10) := univ.filter fun i => m.testBit i

/-- The blocks of a `2-(6,3,2)` design on `{0, …, 5}` as binary numbers: `012`, `013`, `024`,
`035`, `045`, `125`, `134`, `145`, `234` and `235`. -/
def designBlocks : List ℕ := [7, 11, 21, 41, 49, 38, 26, 50, 28, 44]

/-- The binary numbers of the members of `designFamily`. -/
def designCodes : Finset ℕ := (range 1024).filter fun m =>
  #(bitSet m) = 4 ∧ (m < 64 ∨ m % 64 ∈ designBlocks)

/-- Example 5.2 of Huang and Rao with `k = 4` and `n = 10`: all four-element subsets of
`{0, …, 5}`, and all blocks of the design with one further point. -/
def designFamily : Finset (Finset (Fin 10)) := designCodes.image bitSet

lemma bitSet_injOn : Set.InjOn bitSet designCodes := by
  intro a ha b hb h
  have ha' := mem_range.1 (mem_filter.1 (mem_coe.1 ha)).1
  have hb' := mem_range.1 (mem_filter.1 (mem_coe.1 hb)).1
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 10
  · have h1 := Finset.ext_iff.1 h ⟨i, hi⟩
    rw [bitSet, bitSet, mem_filter_univ, mem_filter_univ] at h1
    exact Bool.eq_iff_iff.2 h1
  · have h2 : 1024 ≤ 2 ^ i := by
      calc 1024 = 2 ^ 10 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (ha'.trans_le h2), Nat.testBit_lt_two_pow (hb'.trans_le h2)]

lemma degree_designFamily (i : Fin 10) :
    degree designFamily i = if i.1 < 6 then 30 else 10 := by
  have h1 : degree designFamily i = #(designCodes.filter fun m => m.testBit i) := by
    rw [degree, designFamily, filter_image, card_image_of_injOn
      (bitSet_injOn.mono (by exact_mod_cast filter_subset _ _))]
    exact congrArg card (filter_congr fun m _ => by simp only [bitSet, mem_filter_univ])
  rw [h1]
  revert i
  decide +kernel

/-- The bound fails for `k = 4` and `n = 2k + 2`: the sixth largest degree is `30`, and
`(10 - 2).choose (4 - 2)` is `28`. -/
theorem designFamily_exceeds :
    designFamily ⊆ powersetCard 4 univ ∧
      (designFamily : Set (Finset (Fin 10))).Intersecting ∧
      nthDegree designFamily (4 + 2) = 30 := by
  refine ⟨?_, ?_, le_antisymm ?_ ?_⟩
  · intro K hK
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hK
    exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hm).2.1⟩
  · have h : ∀ a ∈ designCodes, ∀ b ∈ designCodes,
        ∃ i : Fin 10, a.testBit i = true ∧ b.testBit i = true := by decide +kernel
    intro K hK L hL hd
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hK)
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hL)
    obtain ⟨i, h1, h2⟩ := h a ha b hb
    exact disjoint_left.1 hd (mem_filter.2 ⟨mem_univ _, h1⟩) (mem_filter.2 ⟨mem_univ _, h2⟩)
  · rw [← not_lt, lt_nthDegree_iff _ _ (by omega)]
    simp only [degree_designFamily]; decide
  · refine Nat.succ_le_of_lt ((lt_nthDegree_iff _ 29 (by omega)).2 ?_)
    simp only [degree_designFamily]; decide

/-- Every constant `M` that works for all ranks, as in `exists_absolute_constant`, is at least
three. -/
theorem three_le_of_absolute_constant {M : ℕ} (hM : ∀ k ≥ 1, ∀ n ≥ 2 * k + M,
    ∀ F ⊆ powersetCard k (univ : Finset (Fin n)), (F : Set (Finset (Fin n))).Intersecting →
      nthDegree F (k + 2) ≤ if k = 1 then 0 else (n - 2).choose (k - 2)) : 3 ≤ M := by
  by_contra h
  obtain ⟨h1, h2, h3⟩ := designFamily_exceeds
  have := hM 4 (by omega) 10 (by omega) _ h1 h2
  rw [h3] at this
  exact absurd this (by decide)

end IntersectingFamilyDegree
