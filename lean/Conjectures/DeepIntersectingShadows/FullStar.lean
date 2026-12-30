import Conjectures.DeepIntersectingShadows.Bridge

/-!
# Theorems 1 and 2
-/

open Finset

namespace DeepIntersectingShadows

/-- The score of the last candidate, the full star. -/
lemma c_last {t r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r + 1) :
    c t r k r = ((2 * r + t).choose r : ℤ) - (2 * r + t + 1).choose (r + 1 - k) := by
  have h1 : ∀ x y : ℕ, ch 1 ((x : ℤ) - y) = (if y = x then 1 else 0) +
      if y + 1 = x then 1 else 0 := fun x y => by
    rcases lt_trichotomy x y with h | rfl | h
    · rw [ch_of_neg _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · simp [ch]
    · by_cases h' : y + 1 = x
      · subst h'
        rw [show ((y + 1 : ℕ) : ℤ) - y = (1 : ℕ) by push_cast; ring, ch_natCast]; simp
      · rw [ch_of_gt (by push_cast; omega), ite_eq_right (by omega), ite_eq_right h']; rfl
  have h2 : ∀ x : ℕ, t + r + 1 ≤ x → ∑ j ∈ Icc (t + r) (t + 2 * r),
      ((t + 2 * r).choose j : ℤ) * ch 1 ((x : ℤ) - j) = (t + 2 * r + 1).choose x := by
    intro x hx
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    simp_rw [h1, mul_add, mul_ite, mul_one, mul_zero, add_left_inj]
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', Nat.choose_succ_succ]
    push_cast
    have h3 : ∀ z, t + r ≤ z → (if z ∈ Icc (t + r) (t + 2 * r) then ((t + 2 * r).choose z : ℤ)
        else 0) = (t + 2 * r).choose z := fun z hz => by
      split_ifs with h
      · rfl
      · rw [mem_Icc] at h
        rw [Nat.choose_eq_zero_of_lt (by omega)]; rfl
    rw [h3 y (by omega), h3 (y + 1) (by omega), add_comm]
  have h3 : ∑ j ∈ Icc (t + r) (t + 2 * r), ((t + 2 * r).choose j : ℤ) *
      ch 1 (((r + t : ℕ) : ℤ) - j) = (t + 2 * r).choose (t + r) := by
    rw [sum_eq_single_of_mem (t + r) (by simp; omega)]
    · rw [h1]; simp [add_comm]
    · intro j hj hne
      rw [mem_Icc] at hj
      rw [h1, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  have h4 := h2 (r + t + k) (by omega)
  rw [c, show 2 * r + 1 - 2 * r = 1 by omega]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, h3]
  push_cast at h4 ⊢
  rw [h4, Nat.choose_symm_of_eq_add (by omega : t + 2 * r = (t + r) + r),
    Nat.choose_symm_of_eq_add (by omega : t + 2 * r + 1 = (r + t + k) + (r + 1 - k)),
    show t + 2 * r = 2 * r + t by ring]

/-- The full star with centre `x`. -/
def fullStar (n r : ℕ) (x : Fin n) : Finset (Finset (Fin n)) :=
  univ.filter fun A => #A = r + 1 ∧ x ∈ A

lemma card_fullStar (n r : ℕ) (x : Fin n) : #(fullStar n r x) = (n - 1).choose r := by
  have : fullStar n r x = (powersetCard r (univ.erase x)).image (insert x) := by
    ext A
    simp only [fullStar, mem_filter, mem_univ, true_and, mem_image, mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨A.erase x, ⟨erase_subset_erase _ (subset_univ _), by
        rw [card_erase_of_mem h2, h1]; rfl⟩, insert_erase h2⟩
    · rintro ⟨B, ⟨h1, h2⟩, rfl⟩
      have : x ∉ B := fun h => by simpa using h1 h
      exact ⟨by rw [card_insert_of_notMem this, h2], mem_insert_self _ _⟩
  rw [this, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]
  intro A hA B hB h
  have h1 : x ∉ A := fun h => by simpa using (mem_powersetCard.1 (mem_coe.1 hA)).1 h
  have h2 : x ∉ B := fun h => by simpa using (mem_powersetCard.1 (mem_coe.1 hB)).1 h
  rw [← erase_insert h1, ← erase_insert h2, h]

lemma score_fullStar {n r k : ℕ} (hk : 1 ≤ k) (hrn : r + 1 ≤ n) (x : Fin n) :
    score (r + 1 - k) (fullStar n r x) = ((n - 1).choose r : ℤ) - n.choose (r + 1 - k) := by
  have : falling (r + 1 - k) (fullStar n r x) = powersetCard (r + 1 - k) univ := by
    ext B
    rw [mem_falling, mem_powersetCard_univ]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨A, h1, -, h3⟩ := exists_subsuperset_card_eq (s := insert x B) (t := univ) (n := r + 1)
      (subset_univ _) (by have := card_insert_le x B; omega) (by simpa using hrn)
    exact ⟨A, by simp [fullStar, h3, h1 (mem_insert_self _ _)], (subset_insert _ _).trans h1⟩
  rw [score, this, card_fullStar, card_powersetCard, card_univ, Fintype.card_fin]

/-- A marked set of `n - 1` points marks a full star. -/
lemma few_eq_fullStar {n r : ℕ} {B : Finset (Fin n)} (hB : #B + 1 = n) :
    ∃ x, few n r r B = fullStar n r x := by
  have h1 : #Bᶜ = 1 := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨x, hx⟩ := card_eq_one.1 h1
  refine ⟨x, ?_⟩
  ext A
  rw [mem_few, fullStar, mem_filter]
  simp only [mem_univ, true_and, and_congr_right_iff]
  intro hA
  have h2 := card_sdiff_add_card_inter A B
  have h3 : A \ B = A ∩ {x} := by rw [← hx, sdiff_eq_inter_compl]
  by_cases h : x ∈ A
  · have h4 : #(A \ B) = 1 := by rw [h3, inter_singleton_of_mem h]; rfl
    simp only [h, iff_true]; omega
  · have h4 : #(A \ B) = 0 := by rw [h3, inter_singleton_of_notMem h]; rfl
    simp only [h, iff_false]; omega

/-- Theorem 1 in the parameters `r`, `t`, `k`. -/
theorem full_star_aux {t r k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k) (hkr : k ≤ r)
    (h : 2 * r ≤ (t - 1) * (k - 1)) :
    g (2 * r + t + 1) r k = c t r k r ∧
    ∀ G : Finset (Finset (Fin (2 * r + t + 1))),
      (G : Set (Finset (Fin (2 * r + t + 1)))).Sized (r + 1) →
      (G : Set (Finset (Fin (2 * r + t + 1)))).Intersecting →
      score (r + 1 - k) G = g (2 * r + t + 1) r k →
      ∃ x, G = fullStar (2 * r + t + 1) r x := by
  have hinc : ∀ j < r, c t r k j < c t r k (j + 1) := fun j hj =>
    c_lt hj hk (by omega) (by omega)
  have hg := g_eq_of_unimodal (t := t) (r := r) (k := k) (by omega) (by omega) le_rfl
    (fun j hj => (hinc j hj).le) (fun j h1 h2 => by omega)
  refine ⟨hg, fun G h1 h2 h3 => ?_⟩
  have hmax : ∀ T, Adm t (range (2 * r + t + 1)) T → W (r + t) k 0 T ≤ c t r k r := fun T hT =>
    hg ▸ W_le_g (by omega) (by omega) hT
  obtain ⟨B, hB1, hB2, hB3⟩ := unique_of_shifted (i := r) (by omega) le_rfl (Or.inr ht)
    (Or.inl rfl) (by omega) hmax (fun T hT hs hW => ⟨range (t + 2 * r), range_mono (by omega),
      card_range _, shifted_full (by omega) hk hinc hT hs hW hmax⟩) (toT G)
    (adm_toT (by omega) h1 h2) (by rw [W_toT (by omega) h1, h3, hg])
  obtain ⟨B', h4, h5⟩ := eq_few h1 hB1 hB2 hB3
  obtain ⟨x, hx⟩ := few_eq_fullStar (r := r) (B := B') (by omega)
  exact ⟨x, by rw [h5, hx]⟩

/-- **Theorem 1.** Put `t = n - 2 r - 1`. If `(t - 1) (k - 1) ≥ 2 r`, then the largest score is that
of a full star, and the full stars are the only optimizers. -/
theorem theorem_one {n r k : ℕ} (hk : 2 ≤ k) (hkr : k ≤ r) (hn : 2 * r + 3 ≤ n)
    (h : 2 * r ≤ (n - 2 * r - 1 - 1) * (k - 1)) :
    IsGreatest (scores n r k) (((n - 1).choose r : ℤ) - n.choose (r + 1 - k)) ∧
    ∀ G : Finset (Finset (Fin n)), (G : Set (Finset (Fin n))).Sized (r + 1) →
      (G : Set (Finset (Fin n))).Intersecting →
      (score (r + 1 - k) G = ((n - 1).choose r : ℤ) - n.choose (r + 1 - k) ↔
        ∃ x, G = fullStar n r x) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 2 * r + t + 1 := ⟨n - 2 * r - 1, by omega⟩
  rw [show 2 * r + t + 1 - 2 * r - 1 = t by omega] at h
  obtain ⟨h1, h2⟩ := full_star_aux (by omega) hk hkr h
  rw [c_last (by omega) (by omega)] at h1
  rw [show 2 * r + t + 1 - 1 = 2 * r + t by omega, ← h1]
  refine ⟨isGreatest_g _ _ _, fun G h3 h4 => ⟨h2 G h3 h4, ?_⟩⟩
  rintro ⟨x, rfl⟩
  rw [score_fullStar (by omega) (by omega), h1]
  rfl

/-- **Theorem 2.** The largest score lies between the largest candidate score and the sum of the
first candidate score and all positive increments. -/
theorem theorem_two {n r k t : ℕ} (hkr : k ≤ r + 1) (ht : 1 ≤ t) (hn : n = 2 * r + t + 1) :
    IsGreatest (scores n r k) (g n r k) ∧ (∀ i ≤ r, c t r k i ≤ g n r k) ∧
    g n r k ≤ c t r k 0 + ∑ i ∈ Icc 1 r, max 0 (c t r k i - c t r k (i - 1)) := by
  subst hn
  refine ⟨isGreatest_g _ _ _, fun i hi => c_le_g ht hkr hi, (g_le_increments ht hkr).trans_eq ?_⟩
  congr 1
  have h := sum_Ico_add' (fun j => max 0 (c t r k j - c t r k (j - 1))) 0 r 1
  simp only [Nat.add_sub_cancel] at h
  rw [range_eq_Ico, h]
  rfl

end DeepIntersectingShadows
