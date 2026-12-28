import Conjectures.IntersectingShadowThreshold.Threshold
import Conjectures.IntersectingShadowThreshold.Cascade
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.NormNum

/-!
# Intersecting shadow thresholds: a nonintegral constant

Section 7 of the written proof: for `t = 2`, `j = 1`, `w = 5` the threshold is `3007 + 1/35`.
Here `d = 8`, `m = 14` and `γ = 7/6`.

The upper bound follows the written reduction to the complements of the missing eight-sets.
The case distinction is replaced by one double count, the cascade bound for shadows, and a
finite check.
-/

namespace IntersectingShadowThreshold

open Finset
open scoped FinsetFamily

lemma ratio_example : widthRatio 2 1 5 = 7 / 6 := by
  have h1 : (2 + 2 * 5).choose (2 + 5 - 1) = 924 := by decide +kernel
  have h2 : (2 + 2 * 5).choose (2 + 5) = 792 := by decide +kernel
  rw [widthRatio, h1, h2]; norm_num

lemma choose_example : (2 + 2 * 5 + 2).choose (2 + 5 + 1) = 3003 := by decide +kernel

/-! ### The construction -/

/-- The eight-sets on fourteen points with at least two points in `[7]`. -/
def exampleA : Finset (Finset ℕ) := (powersetCard 8 (range 14)).filter fun X => 2 ≤ #(X ∩ range 7)

lemma card_exampleA : 2996 ≤ #exampleA := by
  have h1 : (powersetCard 8 (range 14)).filter (fun X => ¬ 2 ≤ #(X ∩ range 7)) ⊆
      (range 7).image fun i => insert i (Ico 7 14) := by
    intro X hX
    obtain ⟨hX, h2⟩ := mem_filter.1 hX
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 hX
    have h5 := card_sdiff_add_card_inter X (range 7)
    have h6 : X \ range 7 ⊆ Ico 7 14 := by
      intro a ha
      obtain ⟨h7, h8⟩ := mem_sdiff.1 ha
      have := mem_range.1 (h3 h7)
      rw [mem_range] at h8
      exact mem_Ico.2 ⟨by omega, this⟩
    have h7 := card_le_card h6
    rw [Nat.card_Ico] at h7
    have h8 : #(X ∩ range 7) = 1 := by omega
    obtain ⟨i, hi⟩ := card_eq_one.1 h8
    have hiX : i ∈ X ∩ range 7 := by rw [hi]; exact mem_singleton_self i
    refine mem_image.2 ⟨i, (mem_inter.1 hiX).2, ?_⟩
    have h9 := eq_of_subset_of_card_le h6 (by rw [Nat.card_Ico]; omega)
    rw [← h9, insert_eq, ← hi, union_comm, sdiff_union_inter]
  have h2 := (card_le_card h1).trans card_image_le
  have h3 := card_filter_add_card_filter_not (s := powersetCard 8 (range 14))
    (fun X => 2 ≤ #(X ∩ range 7))
  have h4 : #(powersetCard 8 (range 14)) = 3003 := by
    rw [card_powersetCard, card_range]; decide +kernel
  rw [card_range] at h2
  unfold exampleA
  omega

lemma shadow_le_of_two {𝒜 : Finset (Finset ℕ)}
    (h : ∀ X ∈ 𝒜, X ∈ powersetCard 8 (range 14) ∧ 2 ≤ #(X ∩ range 7)) : #(∂^[1] 𝒜) ≤ 3431 := by
  have h1 : ∂^[1] 𝒜 ⊆ (powersetCard 7 (range 14)).erase (Ico 7 14) := by
    intro S hS
    obtain ⟨X, hX, h2, h3⟩ := mem_shadow_iterate_iff_exists_mem_card_add.1 hS
    obtain ⟨hX, h4⟩ := h X hX
    obtain ⟨h5, h6⟩ := mem_powersetCard.1 hX
    have hS7 : #S = 7 := by omega
    refine mem_erase.2 ⟨?_, mem_powersetCard.2 ⟨h2.trans h5, hS7⟩⟩
    rintro rfl
    have h7 := card_sdiff_add_card_inter X (range 7)
    have h8 : Ico 7 14 ⊆ X \ range 7 := fun a ha => by
      refine mem_sdiff.2 ⟨h2 ha, ?_⟩
      have := mem_Ico.1 ha
      rw [mem_range]; omega
    have h9 := card_le_card h8
    rw [Nat.card_Ico] at h9
    omega
  refine (card_le_card h1).trans ?_
  have h2 : (14 : ℕ).choose 7 = 3432 := by decide +kernel
  rw [card_erase_of_mem, card_powersetCard, card_range, h2]
  · refine mem_powersetCard.2 ⟨fun a ha => ?_, by simp⟩
    exact mem_range.2 (mem_Ico.1 ha).2

lemma shadow_exampleA : #(∂^[1] exampleA) ≤ 3431 :=
  shadow_le_of_two fun _ hX => mem_filter.1 hX

lemma shadow_exampleB : #(∂^[1] ({range 7} : Finset (Finset ℕ))) = 7 := by decide +kernel

lemma pair_example : Pair 2 1 5 7 exampleA {range 7} := by
  have hA : (2996 : ℝ) ≤ #exampleA := by exact_mod_cast card_exampleA
  have hsA : (#(∂^[1] exampleA) : ℝ) ≤ 3431 := by exact_mod_cast shadow_exampleA
  refine ⟨filter_subset _ _, ?_, by norm_num, by norm_num, ?_, singleton_nonempty _, ?_, ?_, ?_⟩
  · rw [singleton_subset_iff, mem_powersetCard]
    exact ⟨range_mono (by norm_num), by simp⟩
  · exact card_pos.1 (by have := card_exampleA; omega)
  · unfold excess; rw [ratio_example]; linarith
  · unfold excess; rw [ratio_example, shadow_exampleB]; norm_num
  · refine tInt_union.2 ⟨?_, ?_, ?_⟩
    · exact (full_tInt_example).mono (filter_subset _ _)
    · intro X hX Y hY
      rw [mem_singleton.1 hX, mem_singleton.1 hY]; simp
    · intro X hX Y hY
      rw [mem_singleton.1 hY]; exact (mem_filter.1 hX).2
where
  full_tInt_example : TInt 2 (powersetCard 8 (range 14)) := by
    intro X hX Y hY
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hX
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 hY
    have h5 := card_union_add_card_inter X Y
    have h6 := card_le_card (union_subset h1 h3)
    rw [card_range] at h6
    omega

/-! ### The finite checks -/

/-- The check for fewer than 84 missing eight-sets. With `c = cascade ℓ h` the numbers
`h, p` stand for `|ℬ|` and the number of missing shadow sets. -/
lemma check_small : ∀ ℓ ∈ Icc 2 7, ∀ h ∈ Icc 1 35, ∀ p ∈ range 36,
    let c := cascade ℓ h
    let q := max ((c * (15 - ℓ).choose (7 - ℓ) + (6 : ℕ).choose (ℓ - 1) - 1) /
      (6 : ℕ).choose (ℓ - 1)) (cascade 7 p)
    q < 84 → 16002 * h + 210 * p * h ≤ 210 * c * q + 846 * c := by
  decide +kernel

lemma check_size : ∀ ℓ ∈ Icc 2 7,
    84 * (6 : ℕ).choose (ℓ - 1) ≤ cascade ℓ 36 * (15 - ℓ).choose (7 - ℓ) := by
  decide +kernel

lemma check_large : ∀ p ∈ range 330, 715 + 10 * p ≤ 14 * max 84 (cascade 7 p) := by
  decide +kernel

/-! ### The upper bound -/

section Upper

variable {ℓ : ℕ} {𝒜 ℬ : Finset (Finset ℕ)}

/-- Complements of the missing eight-sets. -/
def missing (𝒜 : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (powersetCard 6 (range 14)).filter fun Z => range 14 \ Z ∉ 𝒜

/-- The seven-sets all of whose six-subsets lie in `missing 𝒜`. -/
def closedSets (𝒜 : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (powersetCard 7 (range 14)).filter fun Z => ∀ x ∈ Z, Z.erase x ∈ missing 𝒜

lemma card_add_missing (hA : 𝒜 ⊆ powersetCard 8 (range 14)) : #𝒜 + #(missing 𝒜) ≤ 3003 := by
  have hinj : Set.InjOn (range 14 \ ·) (missing 𝒜 : Set (Finset ℕ)) := by
    intro X hX Y hY he
    have hX := (mem_powersetCard.1 (mem_filter.1 hX).1).1
    have hY := (mem_powersetCard.1 (mem_filter.1 hY).1).1
    simp only at he
    rw [← Finset.sdiff_sdiff_eq_self hX, he, Finset.sdiff_sdiff_eq_self hY]
  rw [← card_image_of_injOn hinj, ← card_union_of_disjoint]
  · have h1 : 𝒜 ∪ (missing 𝒜).image (range 14 \ ·) ⊆ powersetCard 8 (range 14) := by
      refine union_subset hA fun X hX => ?_
      obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hX
      obtain ⟨h2, h3⟩ := mem_powersetCard.1 (mem_filter.1 hZ).1
      exact mem_powersetCard.2 ⟨sdiff_subset, by rw [card_sdiff_of_subset h2, h3, card_range]⟩
    have h2 := card_le_card h1
    have h3 : (14 : ℕ).choose 8 = 3003 := by decide +kernel
    rwa [card_powersetCard, card_range, h3] at h2
  · refine disjoint_left.2 fun X hX hX' => ?_
    obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hX'
    exact (mem_filter.1 hZ).2 hX

lemma shadow_add_closed (𝒜 : Finset (Finset ℕ)) :
    3432 ≤ #(∂^[1] 𝒜) + #(closedSets 𝒜) := by
  have h1 : powersetCard 7 (range 14) ⊆ ∂^[1] 𝒜 ∪ (closedSets 𝒜).image (range 14 \ ·) := by
    intro Z hZ
    obtain ⟨h2, h3⟩ := mem_powersetCard.1 hZ
    by_cases hS : Z ∈ ∂^[1] 𝒜
    · exact mem_union_left _ hS
    · refine mem_union_right _ (mem_image.2 ⟨range 14 \ Z, ?_, Finset.sdiff_sdiff_eq_self h2⟩)
      have hc : #(range 14 \ Z) = 7 := by rw [card_sdiff_of_subset h2, h3, card_range]
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨sdiff_subset, hc⟩, fun x hx => ?_⟩
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨(erase_subset _ _).trans sdiff_subset, ?_⟩, ?_⟩
      · rw [card_erase_of_mem hx, hc]
      · intro hmem
        apply hS
        obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
        have e : range 14 \ (range 14 \ Z).erase x = insert x Z := by
          ext a
          have := @h2 a
          simp only [mem_sdiff, mem_erase, mem_insert]
          by_cases hax : a = x
          · subst hax; simp [hx1]
          · simp only [hax]; tauto
        rw [e] at hmem
        exact mem_shadow_iff_insert_mem.2 ⟨x, hx2, hmem⟩
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : (14 : ℕ).choose 7 = 3432 := by decide +kernel
  rw [card_powersetCard, card_range, h3] at h2
  exact h2.trans (Nat.add_le_add_left card_image_le _)

lemma closed_sized (𝒜 : Finset (Finset ℕ)) : (closedSets 𝒜 : Set (Finset ℕ)).Sized 7 :=
  sized_of_subset (filter_subset _ _)

lemma shadow_closed_subset (𝒜 : Finset (Finset ℕ)) : ∂ (closedSets 𝒜) ⊆ missing 𝒜 := by
  intro S hS
  obtain ⟨Z, hZ, x, hx, rfl⟩ := mem_shadow_iff.1 hS
  exact (mem_filter.1 hZ).2 x hx

/-- Six-sets containing all but at most one point of a member of `ℬ` are complements of missing
eight-sets. -/
lemma mem_missing (h : Pair 2 1 5 ℓ 𝒜 ℬ) {Y Z : Finset ℕ} (hY : Y ∈ ℬ)
    (hZ : Z ∈ powersetCard 6 (range 14)) (hc : #(Y \ Z) ≤ 1) : Z ∈ missing 𝒜 := by
  refine mem_filter.2 ⟨hZ, fun hA => ?_⟩
  have h1 := h.int _ (mem_union_left _ hA) Y (mem_union_right _ hY)
  have h2 : (range 14 \ Z) ∩ Y ⊆ Y \ Z := by
    intro a; simp only [mem_inter, mem_sdiff]; tauto
  have := card_le_card h2
  omega

/-- Double counting of pairs `S ⊆ Z` with `S ∈ ∂ℬ` and `Z ∈ missing 𝒜`. -/
lemma double_count (h : Pair 2 1 5 ℓ 𝒜 ℬ) :
    #(∂^[1] ℬ) * (15 - ℓ).choose (7 - ℓ) ≤ #(missing 𝒜) * (6 : ℕ).choose (ℓ - 1) := by
  have hℓ1 := h.le
  have hℓ2 := h.lt
  refine card_mul_le_card_mul (fun S Z => S ⊆ Z) (fun S hS => ?_) (fun Z hZ => ?_)
  · obtain ⟨Y, hY, h1, h2⟩ := mem_shadow_iterate_iff_exists_sdiff.1 hS
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 (h.subB hY)
    have h5 := card_sdiff_add_card_eq_card h1
    have hS14 : S ⊆ range 14 := h1.trans h3
    have h6 : #(powersetCard (7 - ℓ) (range 14 \ S)) = (15 - ℓ).choose (7 - ℓ) := by
      rw [card_powersetCard, card_sdiff_of_subset hS14, card_range]
      congr 1; omega
    rw [← h6]
    refine card_le_card_of_injOn (S ∪ ·) ?_ ?_
    · intro V hV
      obtain ⟨h7, h8⟩ := mem_powersetCard.1 hV
      have hd : Disjoint S V := disjoint_left.2 fun a ha hb => (mem_sdiff.1 (h7 hb)).2 ha
      rw [mem_coe, mem_bipartiteAbove]
      refine ⟨mem_missing h hY (mem_powersetCard.2
        ⟨union_subset hS14 (h7.trans sdiff_subset), ?_⟩) ?_, subset_union_left⟩
      · rw [card_union_of_disjoint hd]; omega
      · rw [← h2]; exact card_le_card (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
    · intro V hV W hW he
      have hd : ∀ V ∈ powersetCard (7 - ℓ) (range 14 \ S), Disjoint S V := fun V hV =>
        disjoint_left.2 fun a ha hb => (mem_sdiff.1 ((mem_powersetCard.1 hV).1 hb)).2 ha
      simp only at he
      rw [← union_sdiff_cancel_left (hd V hV), he, union_sdiff_cancel_left (hd W hW)]
  · have h1 : #(powersetCard (ℓ - 1) Z) = (6 : ℕ).choose (ℓ - 1) := by
      rw [card_powersetCard, (mem_powersetCard.1 (mem_filter.1 hZ).1).2]
    rw [← h1]
    refine card_le_card fun S hS => ?_
    rw [mem_bipartiteBelow] at hS
    exact mem_powersetCard.2 ⟨hS.2, (sized_of_subset h.subB).shadow_iterate hS.1⟩

/-- The inequality `143/2 + p - Rq ≤ (141/35)(R - 7/6)`, equivalent to `(3) ≤ 3007 + 1/35`
after the reduction (15). -/
lemma key_example (h : Pair 2 1 5 ℓ 𝒜 ℬ) :
    143 / 2 + (#(closedSets 𝒜) : ℝ) - (#(∂^[1] ℬ) : ℝ) / #ℬ * #(missing 𝒜) ≤
      141 / 35 * ((#(∂^[1] ℬ) : ℝ) / #ℬ - 7 / 6) := by
  have hℓ1 := h.le
  have hℓ2 := h.lt
  have hdc := double_count h
  have hBsz := sized_of_subset h.subB
  have hclosed : ∀ a, a ≤ #(closedSets 𝒜) → cascade 7 a ≤ #(missing 𝒜) := fun a ha =>
    (cascade_le (by norm_num) (closed_sized 𝒜) ha).trans (card_le_card (shadow_closed_subset 𝒜))
  have hcB : ∀ a, a ≤ #ℬ → cascade ℓ a ≤ #(∂^[1] ℬ) := fun a ha =>
    cascade_le (by omega) hBsz ha
  have hgap := (h.gap (by norm_num) (by norm_num)).2
  rw [← widthRatio_eq 5 (by norm_num : 1 ≤ 2), ratio_example] at hgap
  have hB0 : (0 : ℝ) < #ℬ := by exact_mod_cast h.neB.card_pos
  have hBpos := h.neB.card_pos
  set p := #(closedSets 𝒜) with hp
  set q := #(missing 𝒜) with hq
  set e := #(∂^[1] ℬ) with he
  set b := #ℬ with hb
  have hℓm : ℓ ∈ Icc 2 7 := mem_Icc.2 ⟨hℓ1, by omega⟩
  by_cases hq84 : q < 84
  · have hB6 : 0 < (6 : ℕ).choose (ℓ - 1) := Nat.choose_pos (by omega)
    have hA6 : 0 < (15 - ℓ).choose (7 - ℓ) := Nat.choose_pos (by omega)
    have hb36 : b < 36 := by
      by_contra hn
      have h1 := check_size ℓ hℓm
      have h2 := Nat.mul_le_mul_right ((15 - ℓ).choose (7 - ℓ)) (hcB 36 (not_lt.1 hn))
      have h3 := h1.trans (h2.trans hdc)
      have := Nat.le_of_mul_le_mul_right h3 hB6
      omega
    have hp36 : p < 36 := by
      by_contra hn
      have h1 := hclosed 36 (not_lt.1 hn)
      have h2 : cascade 7 36 = 84 := by decide +kernel
      omega
    have h1 := check_small ℓ hℓm b (mem_Icc.2 ⟨hBpos, by omega⟩) p (mem_range.2 hp36)
    have h2 := hcB b le_rfl
    set c := cascade ℓ b
    set q₀ := max ((c * (15 - ℓ).choose (7 - ℓ) + (6 : ℕ).choose (ℓ - 1) - 1) /
      (6 : ℕ).choose (ℓ - 1)) (cascade 7 p) with hq₀
    have hq₀q : q₀ ≤ q := by
      refine max_le ?_ (hclosed p le_rfl)
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hB6, Nat.succ_mul]
      have := (Nat.mul_le_mul_right ((15 - ℓ).choose (7 - ℓ)) h2).trans hdc
      omega
    have h3 := h1 (by omega)
    have h3' : (16002 : ℝ) * b + 210 * p * b ≤ 210 * c * q₀ + 846 * c := by exact_mod_cast h3
    have h4 : (c : ℝ) ≤ e := by exact_mod_cast h2
    have h5 : (q₀ : ℝ) ≤ q := by exact_mod_cast hq₀q
    have h6 : (c : ℝ) * q₀ ≤ e * q := mul_le_mul h4 h5 (by positivity) (by positivity)
    have h7 : (16002 : ℝ) * b + 210 * p * b ≤ 210 * (e * q) + 846 * e := by linarith
    have e1 : (e : ℝ) / b * b = e := div_mul_cancel₀ _ hB0.ne'
    refine le_of_mul_le_mul_right ?_ hB0
    set r : ℝ := (e : ℝ) / b
    rw [← e1] at h7
    nlinarith
  · have hr : (7 : ℝ) / 5 ≤ (e : ℝ) / b := by
      rw [le_div_iff₀ hB0]; push_cast at hgap; linarith
    have hq' : (84 : ℝ) ≤ q := by exact_mod_cast not_lt.1 hq84
    suffices (143 : ℝ) / 2 + p ≤ 7 / 5 * q by
      have := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ q)
      linarith
    by_cases hp330 : p < 330
    · have h1 := check_large p (mem_range.2 hp330)
      have h2 : max 84 (cascade 7 p) ≤ q := max_le (not_lt.1 hq84) (hclosed p le_rfl)
      have h3 : 715 + 10 * p ≤ 14 * q := h1.trans (Nat.mul_le_mul_left _ h2)
      have h3' : (715 : ℝ) + 10 * p ≤ 14 * q := by exact_mod_cast h3
      linarith
    · have h1 := local_count (j := 1) (closed_sized 𝒜) (r := 14)
        (ground_of_subset (filter_subset _ _))
      have h2 : (#(∂ (closedSets 𝒜)) : ℝ) ≤ q := by
        exact_mod_cast card_le_card (shadow_closed_subset 𝒜)
      have h3 : (330 : ℝ) ≤ p := by exact_mod_cast not_lt.1 hp330
      norm_num at h1
      rw [← hp] at h1
      linarith

theorem pairValue_example_le (h : Pair 2 1 5 ℓ 𝒜 ℬ) : pairValue 2 1 5 𝒜 ℬ ≤ 3007 + 1 / 35 := by
  have h1 : (#𝒜 : ℝ) + #(missing 𝒜) ≤ 3003 := by exact_mod_cast card_add_missing h.subA
  have h2 : (3432 : ℝ) ≤ #(∂^[1] 𝒜) + #(closedSets 𝒜) := by exact_mod_cast shadow_add_closed 𝒜
  have hk := key_example h
  obtain ⟨hw, hg⟩ := h.gap (by norm_num) (by norm_num)
  have h3 := (inv_le_of_gap hw le_rfl (by norm_num) h.neB hg).1
  rw [← widthRatio_eq 5 (by norm_num : 1 ≤ 2), ratio_example] at h3
  rw [pairValue, excess, ratio_example]
  set r : ℝ := (#(∂^[1] ℬ) : ℝ) / #ℬ
  rw [← le_sub_iff_add_le', div_le_iff₀ h3]
  nlinarith

end Upper

/-- **The example of Section 7**: for `t = 2`, `j = 1`, `w = 5` the threshold is `3007 + 1/35`. -/
theorem threshold_example : threshold 2 1 5 = 3007 + 1 / 35 := by
  apply le_antisymm
  · rcases (threshold_isGreatest 2 1 5).1 with h | ⟨𝒜, ℬ, ℓ, h, he⟩
    · rw [h, choose_example]; norm_num
    · rw [he]; exact pairValue_example_le h
  · refine le_trans ?_ (pairValue_le_threshold pair_example)
    have hA : (2996 : ℝ) ≤ #exampleA := by exact_mod_cast card_exampleA
    have hsA : (#(∂^[1] exampleA) : ℝ) ≤ 3431 := by exact_mod_cast shadow_exampleA
    rw [pairValue, excess, ratio_example, shadow_exampleB, card_singleton]
    have e : ((7 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) - 7 / 6 = 35 / 6 := by norm_num
    rw [e]
    linarith

end IntersectingShadowThreshold
