/-
Sums of two and of three different elements of a finite set of integers, and the higher
orders.

* `Main`: `two_le_three`, `eq_iff`, `two_lt_three`, `family_counts`.
* `Asymptotic`: `pair_triple_bound`, `tendsto_min_ratio`, `min_ratio_error`.
* `Uniform`: `card_S_le`, `uniform_growth`, `strict_growth`.
* `Examples`: `block_order_counts`, `limsup_min_ratio_le`.
-/
import Conjectures.PetrovPairTripleSums.Main
import Conjectures.PetrovPairTripleSums.Asymptotic
import Conjectures.PetrovPairTripleSums.Uniform
import Conjectures.PetrovPairTripleSums.Examples

/-! ### Smaller remarks of the written pages -/

namespace PetrovPairTripleSums

open Finset Filter

/-- The `2 n - 3` pair sums that meet an endpoint are different. -/
theorem two_mul_sub_three_le_W_two (A : Finset ℤ) : 2 * A.card - 3 ≤ W 2 A := by
  rcases lt_or_ge A.card 2 with h | h
  · omega
  have hne : A.Nonempty := card_pos.1 (by omega)
  set a := A.min' hne with ha
  set d := A.max' hne with hd
  have had : a < d := min'_lt_max'_of_card A (by omega)
  have haA : a ∈ A := min'_mem _ _
  have hdA : d ∈ A := max'_mem _ _
  set X := (A.erase a).image (a + ·) with hX
  set Y := ((A.erase a).erase d).image (d + ·) with hY
  have hXc : X.card = A.card - 1 := by
    rw [hX, card_image_of_injective _ (add_right_injective a), card_erase_of_mem haA]
  have hYc : Y.card = A.card - 2 := by
    have : d ∈ A.erase a := mem_erase.2 ⟨had.ne', hdA⟩
    rw [hY, card_image_of_injective _ (add_right_injective d), card_erase_of_mem this,
      card_erase_of_mem haA]
    omega
  have hXY : Disjoint X Y := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    obtain ⟨y, hy, e⟩ := mem_image.1 hv'
    rw [mem_erase] at hx
    rw [mem_erase, mem_erase] at hy
    have h1 : x ≤ d := le_max' _ _ hx.2
    have h2 : a ≤ y := min'_le _ _ hy.2.2
    have h3 := hy.2.1
    omega
  have hsub : X ∪ Y ⊆ S 2 A := by
    intro v hv
    rw [mem_S_two]
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      rw [mem_erase] at hx
      exact ⟨a, haA, x, hx.2, hx.1.symm, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
      rw [mem_erase, mem_erase] at hy
      exact ⟨d, hdA, y, hy.2.2, hy.1.symm, rfl⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hXY] at this
  rw [W]
  omega

/-- The comparison at the first step. -/
theorem W_one_le_W_two (A : Finset ℤ) (hA : 3 ≤ A.card) : W 1 A ≤ W 2 A := by
  have h := two_mul_sub_three_le_W_two A
  have e : W 1 A = A.card := by rw [W, S_one]
  omega

/-- Taking complements: the orders `k` and `n - k` have the same number of sums. -/
theorem W_compl (A : Finset ℤ) (k : ℕ) (hk : k ≤ A.card) : W (A.card - k) A = W k A := by
  have key : ∀ j ≤ A.card,
      S (A.card - j) A = (S j A).image (fun s => (∑ x ∈ A, x) - s) := by
    intro j hj
    ext v
    rw [mem_image]
    constructor
    · intro hv
      obtain ⟨T, hT, hTc, rfl⟩ := mem_S.1 hv
      refine ⟨∑ x ∈ A \ T, x, mem_S.2 ⟨A \ T, sdiff_subset, ?_, rfl⟩, ?_⟩
      · rw [card_sdiff_of_subset hT]; omega
      · have := sum_sdiff (f := fun x : ℤ => x) hT
        omega
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨T, hT, hTc, rfl⟩ := mem_S.1 hs
      refine mem_S.2 ⟨A \ T, sdiff_subset, ?_, ?_⟩
      · rw [card_sdiff_of_subset hT]; omega
      · have := sum_sdiff (f := fun x : ℤ => x) hT
        omega
  rw [W, key k hk, card_image_of_injective _ sub_right_injective, W]

/-- At five elements the pair and triple counts agree. -/
theorem W_two_eq_W_three_of_card_five (A : Finset ℤ) (hA : A.card = 5) : W 2 A = W 3 A := by
  have h := W_compl A 2 (by omega)
  rw [hA] at h
  exact h.symm

/-- Strict growth at every fixed order for all sufficiently large sets (Tao's theorem, which the
written pages quote). -/
theorem eventually_W_lt (k : ℕ) (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ A : Finset ℤ, N ≤ A.card → W k A < W (k + 1) A :=
  ⟨k * 2 ^ (12 * k ^ 2) + 1, fun A hA => strict_growth k hk A (by omega)⟩

/-- The uniform estimate as a lower bound for the minimal ratio. -/
theorem le_minRatio (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    1 + 1 / (2 : ℝ) ^ (12 * k ^ 2) - k / n ≤ minRatio k n := by
  obtain ⟨A, hA, h⟩ := exists_minRatio k n
  rw [← h]
  have hW : 0 < W k A := by
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show k ≤ A.card by omega)
    exact card_pos.2 ⟨_, mem_S.2 ⟨T, hT, hc, rfl⟩⟩
  rw [le_div_iff₀ (by exact_mod_cast hW), ← hA]
  exact uniform_growth k hk A (by omega)

/-- The six points of the family are listed in increasing order. -/
theorem family_increasing {i j : ℤ} (hi : 0 < i) (hj : 0 < j) :
    [0, i, i + j, 3 * i + j, 3 * i + 2 * j, 4 * i + 2 * j].Pairwise (· < ·) := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
  omega

/-- The hand check `i = j = 1`. -/
theorem family_one_one_sums :
    S 2 (family 1 1) = Icc 1 11 ∧ S 3 (family 1 1) = Icc 3 15 \ {4, 14} := by
  decide

/-- The hand check `i = 1`, `j = 2`. -/
theorem family_one_two_sums :
    S 2 (family 1 2) = Icc 1 15 \ {2, 14} ∧ S 3 (family 1 2) = Icc 4 20 \ {5, 7, 17, 19} := by
  decide

end PetrovPairTripleSums
