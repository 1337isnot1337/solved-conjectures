import Conjectures.BksSkewNormality.Lines

/-!
# A dominant row

When all but `a` cells of a skew diagram lie in one row and `a` is a small part of the number of
cells, the first row of the random shape exceeds this row by `o(a)`, in probability.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

variable {s : Diagram}

/-! ## The number of tableaux -/

theorem Prof.row_le {m l : ℕ → ℕ} (hp : Prof s m l) {i₀ i : ℕ} (hi : i ≠ i₀) :
    l i ≤ m i + (s.filter fun p => p.1 ≠ i₀).card := by
  have h1 : BksSkewNormality.rowSize s i ≤ (s.filter fun p => p.1 ≠ i₀).card := by
    refine card_le_card fun p hpp => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hpp
    exact mem_filter.2 ⟨h1, by omega⟩
  rw [hp.rowSize] at h1; omega

theorem dominant_count (hs : skew s) (i₀ : ℕ) {a : ℕ} (ha : (s.filter fun p => p.1 ≠ i₀).card = a)
    (hL : 3 * a ≤ s.card) :
    (s.card - 2 * a).choose a * nx (s.filter fun p => p.1 ≠ i₀) ≤ nx s := by
  obtain ⟨m, l, hp⟩ := hs.exists_prof
  set Y := s.filter fun p => p.1 ≠ i₀ with hY
  have hrow : l i₀ - m i₀ + a = s.card := by
    rw [← hp.rowSize, ← ha, rowSize, card_filter_add_card_filter_not]
  have hle : ∀ i, i ≠ i₀ → l i ≤ m i + a := fun i hi => ha ▸ hp.row_le hi
  let seg : ℕ → ℕ → Diagram := fun x y => (Ico x y).image fun j => (i₀, j)
  have hseg : ∀ x y i j, (i, j) ∈ seg x y ↔ i = i₀ ∧ x ≤ j ∧ j < y := fun x y i j => by
    simp only [seg, mem_image, mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h, rfl, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨j, h, rfl, rfl⟩
  have hY' : ∀ i j, (i, j) ∈ Y ↔ (m i ≤ j ∧ j < l i) ∧ i ≠ i₀ := fun i j => by
    rw [hY, mem_filter, hp.mem]
  set A := seg (m i₀) (m i₀ + a)
  set B := seg (l i₀ - a) (l i₀)
  set M := seg (m i₀ + a) (l i₀ - a)
  have hA : A ⊆ s := fun ⟨i, j⟩ h => by
    obtain ⟨rfl, h1, h2⟩ := (hseg _ _ _ _).1 h
    exact (hp.mem _ _).2 ⟨h1, by omega⟩
  -- the comparisons with the other rows
  have habove : ∀ i j, i < i₀ → (i, j) ∈ s → l i₀ - a ≤ j := fun i j hi h => by
    have h1 := (hp.mem _ _).1 h
    have h2 := hle i hi.ne
    have h3 : l i₀ ≤ l i := hp.al hi.le
    omega
  have hbelow : ∀ i j, i₀ < i → (i, j) ∈ s → j < m i₀ + a := fun i j hi h => by
    have h1 := (hp.mem _ _).1 h
    have h2 := hle i hi.ne'
    have h3 : m i ≤ m i₀ := hp.am hi.le
    omega
  have s1 : nx (s \ A) ≤ nx s := nx_lower hA fun ⟨i, j⟩ h1 ⟨i', j'⟩ h2 h3 => by
    obtain ⟨rfl, h4, h5⟩ := (hseg _ _ _ _).1 h2
    obtain ⟨h6, h7⟩ := Prod.mk_le_mk.1 h3
    have h8 := (hp.mem _ _).1 h1
    rcases h6.lt_or_eq with h9 | rfl
    · have := habove i j h9 h1; omega
    · exact (hseg _ _ _ _).2 ⟨rfl, h8.1, by omega⟩
  have s2 : nx ((s \ A) \ B) ≤ nx (s \ A) := nx_upper fun ⟨i, j⟩ h1 ⟨i', j'⟩ h2 h3 => by
    obtain ⟨rfl, h4, h5⟩ := (hseg _ _ _ _).1 h1
    obtain ⟨h6, h7⟩ := Prod.mk_le_mk.1 h3
    have h8 := (hp.mem _ _).1 (mem_sdiff.1 h2).1
    rcases h6.lt_or_eq with h9 | rfl
    · have := hbelow i' j' h9 (mem_sdiff.1 h2).1; omega
    · exact (hseg _ _ _ _).2 ⟨rfl, by omega, h8.2⟩
  have e : (s \ A) \ B = M ∪ Y := by
    ext ⟨i, j⟩
    rw [mem_sdiff, mem_sdiff, mem_union, hseg, hseg, hseg, hY', hp.mem]
    by_cases hi : i = i₀
    · subst hi; simp only [true_and, ne_eq, not_true, and_false, or_false]; omega
    · simp [hi]
  have hMc : M.card = s.card - 3 * a := by
    rw [card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2, Nat.card_Ico]; omega
  have s3 := nx_union (A := M) (B := Y) (disjoint_left.2 fun ⟨i, j⟩ h1 h2 => by
    exact ((hY' _ _).1 h2).2 ((hseg _ _ _ _).1 h1).1) fun ⟨i, j⟩ h1 ⟨i', j'⟩ h2 => by
      obtain ⟨rfl, h4, h5⟩ := (hseg _ _ _ _).1 h1
      have h6 := (mem_filter.1 h2).1
      have h7 : i' ≠ i := (mem_filter.1 h2).2
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨h8, h9⟩ := Prod.mk_le_mk.1 h
        have := hbelow i' j' (lt_of_le_of_ne h8 h7.symm) h6; omega
      · obtain ⟨h8, h9⟩ := Prod.mk_le_mk.1 h
        have := habove i' j' (lt_of_le_of_ne h8 h7) h6; omega
  rw [hMc, ha, show s.card - 3 * a + a = s.card - 2 * a by omega,
    ← Nat.choose_symm_of_eq_add (show s.card - 2 * a = a + (s.card - 3 * a) by omega), ← e, ← mul_assoc] at s3
  refine (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (nx_pos M))).trans ?_
  exact s3.trans (s2.trans s1)

/-! ## Counting masks -/

theorem desc_ratio {n a : ℕ} (h : a ≤ n) : ∀ k, a.descFactorial k * n ^ k ≤ n.descFactorial k * a ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h1 : (a - k) * n ≤ (n - k) * a := by
      rcases le_total a k with h2 | h2
      · rw [Nat.sub_eq_zero_of_le h2]; simp
      · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h2
        obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [show k + x + y - k = x + y by omega, Nat.add_sub_cancel_left]; nlinarith
    calc _ = (a.descFactorial k * n ^ k) * ((a - k) * n) := by ring
      _ ≤ (n.descFactorial k * a ^ k) * ((n - k) * a) := Nat.mul_le_mul (desc_ratio h k) h1
      _ = _ := by ring

/-- The sets of `a` times with a given set of `j` times half filled. -/
theorem half_count {n a : ℕ} (h : a ≤ n) (hn : 0 < n) (J : Finset (Fin n)) :
    (((powersetCard a (univ : Finset (Fin n))).filter fun O => J.card ≤ 2 * (O ∩ J).card).card : ℝ) ≤
      (2 * √((a : ℝ) / n)) ^ J.card * n.choose a := by
  set h' := (J.card + 1) / 2 with hh
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((powersetCard a (univ : Finset (Fin n))).filter
      fun O => J.card ≤ 2 * (O ∩ J).card).card ≤
        ∑ H ∈ powersetCard h' J, ((powersetCard a (univ : Finset (Fin n))).filter fun O => H ⊆ O).card := by
    refine (card_le_card fun O hO => ?_).trans card_biUnion_le
    obtain ⟨h2, h3⟩ := mem_filter.1 hO
    obtain ⟨H, h4, h5⟩ := exists_subset_card_eq (show h' ≤ (O ∩ J).card by omega)
    exact mem_biUnion.2 ⟨H, mem_powersetCard.2 ⟨h4.trans inter_subset_right, h5⟩,
      mem_filter.2 ⟨h2, h4.trans inter_subset_left⟩⟩
  have h2 : ∀ H ∈ powersetCard h' J,
      (((powersetCard a (univ : Finset (Fin n))).filter fun O => H ⊆ O).card : ℝ) ≤
        ((a : ℝ) / n) ^ h' * n.choose a := by
    intro H hH
    have h3 := (mem_powersetCard.1 hH).2
    by_cases ha : h' ≤ a
    · have h4 : ((powersetCard a (univ : Finset (Fin n))).filter fun O => H ⊆ O).card ≤
          (n - h').choose (a - h') := by
        have : (powersetCard (a - h') (univ \ H)).card = (n - h').choose (a - h') := by
          rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), h3, card_univ, Fintype.card_fin]
        rw [← this]
        refine card_le_card_of_injOn (fun O => O \ H) (fun O hO => ?_) fun O hO O' hO' e => ?_
        · obtain ⟨h5, h6⟩ := mem_filter.1 (mem_coe.1 hO)
          refine mem_coe.2 (mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl, ?_⟩)
          rw [card_sdiff_of_subset h6, h3, (mem_powersetCard.1 h5).2]
        · have h5 := (mem_filter.1 (mem_coe.1 hO)).2
          have h6 := (mem_filter.1 (mem_coe.1 hO')).2
          simp only at e
          rw [← sdiff_union_of_subset h5, e, sdiff_union_of_subset h6]
      have h5 : (n - h').choose (a - h') * n ^ h' ≤ n.choose a * a ^ h' := by
        have h6 := Nat.choose_mul (n := n) ha
        have h7 := desc_ratio h h'
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h7
        have h8 : 0 < h'.factorial * n.choose h' :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (ha.trans h))
        refine Nat.le_of_mul_le_mul_left ?_ h8
        calc _ = h'.factorial * (n.choose h' * (n - h').choose (a - h')) * n ^ h' := by ring
          _ = n.choose a * (h'.factorial * a.choose h' * n ^ h') := by rw [← h6]; ring
          _ ≤ n.choose a * (h'.factorial * n.choose h' * a ^ h') := Nat.mul_le_mul_left _ h7
          _ = _ := by ring
      have h5' : ((n - h').choose (a - h') : ℝ) * (n : ℝ) ^ h' ≤ n.choose a * (a : ℝ) ^ h' := by
        exact_mod_cast h5
      have h4' : (((powersetCard a (univ : Finset (Fin n))).filter fun O => H ⊆ O).card : ℝ) ≤
          (n - h').choose (a - h') := by exact_mod_cast h4
      refine h4'.trans ?_
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    · rw [filter_eq_empty_iff.2 fun O hO hO' => ?_]
      · simp only [card_empty, Nat.cast_zero]; positivity
      · have := card_le_card hO'
        rw [h3, (mem_powersetCard.1 hO).2] at this; omega
  have h3 : ((a : ℝ) / n) ^ h' ≤ √((a : ℝ) / n) ^ J.card := by
    have h4 : (a : ℝ) / n ≤ 1 := (div_le_one hn').2 (by exact_mod_cast h)
    have h5 : √((a : ℝ) / n) ≤ 1 := Real.sqrt_le_one.2 h4
    calc _ = √((a : ℝ) / n) ^ (2 * h') := by rw [pow_mul, Real.sq_sqrt (by positivity)]
      _ ≤ _ := pow_le_pow_of_le_one (Real.sqrt_nonneg _) h5 (by omega)
  calc _ ≤ ∑ H ∈ powersetCard h' J,
        (((powersetCard a (univ : Finset (Fin n))).filter fun O => H ⊆ O).card : ℝ) := by
          exact_mod_cast h1
    _ ≤ ∑ _H ∈ powersetCard h' J, ((a : ℝ) / n) ^ h' * n.choose a := sum_le_sum h2
    _ = J.card.choose h' * (((a : ℝ) / n) ^ h' * n.choose a) := by
        rw [sum_const, nsmul_eq_mul, card_powersetCard]
    _ ≤ 2 ^ J.card * (√((a : ℝ) / n) ^ J.card * n.choose a) := by
        gcongr
        exact_mod_cast Nat.choose_le_two_pow _ _
    _ = _ := by rw [mul_pow]; ring

theorem choose_shift {n a : ℕ} (h : 6 * a ≤ n) (hn : 0 < n) :
    (n.choose a : ℝ) ≤ (n - 2 * a).choose a * Real.exp (4 * a / n) ^ a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ k ≤ a, (n.descFactorial k : ℝ) ≤
      (n - 2 * a).descFactorial k * Real.exp (4 * a / n) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
      have h1 : ((n - k : ℕ) : ℝ) ≤ (n - 2 * a - k : ℕ) * Real.exp (4 * a / n) := by
        have h2 := Real.add_one_le_exp (4 * (a : ℝ) / n)
        have h3 : ((n - k : ℕ) : ℝ) = (n - 2 * a - k : ℕ) + 2 * a := by
          exact_mod_cast (show n - k = n - 2 * a - k + 2 * a by omega)
        have h4 : (n : ℝ) ≤ 2 * (n - 2 * a - k : ℕ) := by
          exact_mod_cast (show n ≤ 2 * (n - 2 * a - k) by omega)
        have h5 : (2 * a : ℝ) ≤ (n - 2 * a - k : ℕ) * (4 * a / n) := by
          rw [mul_div_assoc', le_div_iff₀ hn']
          nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
        have h6 : (0 : ℝ) ≤ (n - 2 * a - k : ℕ) := Nat.cast_nonneg _
        rw [h3]; nlinarith
      push_cast
      calc _ ≤ ((n - 2 * a - k : ℕ) * Real.exp (4 * a / n)) *
            ((n - 2 * a).descFactorial k * Real.exp (4 * a / n) ^ k) :=
              mul_le_mul h1 (ih (by omega)) (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
  have h1 := key a le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h1
  push_cast at h1
  have h2 : (0 : ℝ) < a.factorial := by positivity
  refine le_of_mul_le_mul_left ?_ h2
  linarith

/-! ## The excess of the first row -/

/-- The times of the cells outside row `i₀`. -/
noncomputable def outs (i₀ : ℕ) (f : Filling s) : Finset (Fin s.card) :=
  univ.filter fun t => (f t).val.1 ≠ i₀

theorem excess (f : Filling s) {i₀ : ℕ} (h : (outs i₀ f).card < rowSize (V f) 0) :
    ∃ j k : ℕ, j ≤ s.card ∧ k ≤ s.card ∧ rowSize (V f) 0 + j + k ≤ rowSize s i₀ +
      2 * (outs i₀ f ∩ univ.filter fun t => t.val < j).card +
        2 * (outs i₀ f ∩ univ.filter fun t => s.card - k ≤ t.val).card := by
  obtain ⟨φ, hφ, hc⟩ := exists_col f 1
  rw [topSum_one] at hc
  set P := univ.filter fun t => (φ t).isSome = true
  set O := outs i₀ f with hO
  have hsome : ∀ t ∈ P, φ t = some 0 := fun t ht => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (mem_filter.1 ht).2
    rw [hc, Subsingleton.elim c 0]
  have hOmem : ∀ t, t ∉ O ↔ (f t).val.1 = i₀ := fun t => by simp [hO, outs]
  have hne : (P \ O).Nonempty := by
    rw [sdiff_nonempty]; intro h1; have := card_le_card h1; omega
  obtain ⟨t₁, h1, h2⟩ := exists_min_image _ id hne
  obtain ⟨t₂, h3, h4⟩ := exists_max_image _ id hne
  simp only [id] at h2 h4
  have hR : (univ \ O).card = rowSize s i₀ := by
    rw [rowSize, ← card_cells f fun q => q.1 = i₀]
    congr 1; ext t; simp only [mem_sdiff, mem_univ, true_and, mem_filter]; exact hOmem t
  refine ⟨t₁.val, s.card - 1 - t₂.val, by omega, by omega, ?_⟩
  have h12 := h2 t₂ h3
  set A := univ.filter fun t : Fin s.card => t.val < t₁.val with hA
  set B := univ.filter fun t : Fin s.card => s.card - (s.card - 1 - t₂.val) ≤ t.val with hB
  have hBm : ∀ t, t ∈ B ↔ t₂ < t := fun t => by
    rw [hB, mem_filter, Fin.lt_def]; have := t₂.2; simp only [mem_univ, true_and]; omega
  have hAm : ∀ t, t ∈ A ↔ t < t₁ := fun t => by rw [hA, mem_filter, Fin.lt_def]; simp
  have hAc : A.card = t₁.val := by
    rw [hA, Fin.card_filter_val_lt]; have := t₁.2; omega
  have hBc : B.card = s.card - 1 - t₂.val := by
    rw [show B = Ioi t₂ by ext t; rw [hBm, mem_Ioi], Fin.card_Ioi]
  have hdis : Disjoint A B := disjoint_left.2 fun t h5 h6 => by
    rw [hAm] at h5; rw [hBm] at h6; exact absurd (h5.trans_le h12) (not_lt.2 h6.le)
  -- the coloured times
  have hP : P ⊆ (O ∩ A) ∪ (O ∩ B) ∪ ((univ \ O) \ (A ∪ B)) := by
    intro t ht
    by_cases htO : t ∈ O
    · have e1 := (hOmem t₁).1 (mem_sdiff.1 h1).2
      have e2 := (hOmem t₂).1 (mem_sdiff.1 h3).2
      have e3 : (f t).val.1 ≠ i₀ := fun h => (hOmem t).2 h htO
      rcases lt_or_ge t t₁ with h5 | h5
      · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨htO, (hAm t).2 h5⟩))
      · rcases lt_or_ge t₂ t with h6 | h6
        · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨htO, (hBm t).2 h6⟩))
        · have h7 : t₁ ≠ t := by rintro rfl; exact e3 e1
          have h8 : t ≠ t₂ := by rintro rfl; exact e3 e2
          have h9 := hφ t₁ t (lt_of_le_of_ne h5 h7) 0 (hsome _ (mem_sdiff.1 h1).1) (hsome _ ht)
          have h10 := hφ t t₂ (lt_of_le_of_ne h6 h8) 0 (hsome _ ht) (hsome _ (mem_sdiff.1 h3).1)
          omega
    · refine mem_union_right _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, htO⟩, fun h5 => ?_⟩)
      have h6 : t ∈ P \ O := mem_sdiff.2 ⟨ht, htO⟩
      rcases mem_union.1 h5 with h7 | h7
      · exact absurd ((hAm t).1 h7) (not_lt.2 (h2 t h6))
      · exact absurd ((hBm t).1 h7) (not_lt.2 (h4 t h6))
  have h5 := (card_le_card hP).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h6 : ((univ \ O) \ (A ∪ B)).card + ((A \ O).card + (B \ O).card) = (univ \ O).card := by
    rw [← card_union_of_disjoint (hdis.mono sdiff_subset sdiff_subset),
      ← card_sdiff_add_card_eq_card (s := (A \ O) ∪ (B \ O)) (t := univ \ O)
        (union_subset (sdiff_subset_sdiff (subset_univ _) subset_rfl)
          (sdiff_subset_sdiff (subset_univ _) subset_rfl))]
    congr 2
    ext t; simp only [mem_sdiff, mem_union, mem_univ, true_and]; tauto
  have h7 := card_sdiff_add_card_inter A O
  have h8 := card_sdiff_add_card_inter B O
  rw [inter_comm] at h7 h8
  rw [← hc]; omega

/-- The first row of the random shape exceeds a dominant row by a small part of the other cells. -/
theorem dominant {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hs : skew s) (i₀ : ℕ) {a : ℕ} (ha0 : 0 < a)
    (ha : (s.filter fun p => p.1 ≠ i₀).card = a) (hδ : (a : ℝ) ≤ ε ^ 2 / 576 * s.card) :
    (((tabs s).filter fun f => (rowSize s i₀ : ℝ) + ε * a < rowSize (V f) 0).card : ℝ) ≤
      ε * nx s := by
  set n := s.card with hn
  set Y := s.filter fun p => p.1 ≠ i₀ with hY
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
  have han : a ≤ n := ha ▸ card_le_card (filter_subset _ _)
  have hn0 : 0 < n := ha0.trans_le han
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h6 : 6 * a ≤ n := by
    have : (6 * a : ℝ) ≤ n := by
      have : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
      nlinarith
    exact_mod_cast this
  have hrow : rowSize s i₀ + a = n := by
    rw [← ha, hn, rowSize, card_filter_add_card_filter_not]
  set q := 2 * √((a : ℝ) / n) with hq
  have hq2 : q ^ 2 = 4 * a / n := by rw [hq, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ ε / 12 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hq2, div_le_iff₀ hn']; nlinarith
  set u := ⌈ε * a / 2⌉₊ with hu
  have hu1 : 1 ≤ u := Nat.ceil_pos.2 (by positivity)
  have hu2 : ε * a / 2 ≤ u := Nat.le_ceil _
  -- the bad masks
  let pre : ℕ → Finset (Fin n) := fun j => univ.filter fun t => t.val < j
  let suf : ℕ → Finset (Fin n) := fun j => univ.filter fun t => n - j ≤ t.val
  have hpre : ∀ j ≤ n, (pre j).card = j := fun j hj => by
    simp only [pre]; rw [Fin.card_filter_val_lt]; omega
  have hsuf : ∀ j ≤ n, (suf j).card = j := fun j hj => by
    have h1 : (suf j).card + (pre (n - j)).card = n := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun t => n - j ≤ t.val
      simp only [not_le, card_univ, Fintype.card_fin] at this
      exact this
    rw [hpre _ (Nat.sub_le _ _)] at h1; omega
  let half : Finset (Fin n) → Finset (Finset (Fin n)) := fun J =>
    (powersetCard a (univ : Finset (Fin n))).filter fun O => J.card ≤ 2 * (O ∩ J).card
  set BM := (Ico u (n + 1)).biUnion fun j => half (pre j) ∪ half (suf j) with hBM
  have hBMc : (BM.card : ℝ) ≤ 4 * q ^ u * n.choose a := by
    have h1 : (BM.card : ℝ) ≤ ∑ j ∈ Ico u (n + 1), 2 * (q ^ j * n.choose a) := by
      have h2 : BM.card ≤ ∑ j ∈ Ico u (n + 1), ((half (pre j)).card + (half (suf j)).card) :=
        card_biUnion_le.trans (sum_le_sum fun j _ => card_union_le _ _)
      refine (Nat.cast_le.2 h2).trans ?_
      push_cast
      refine sum_le_sum fun j hj => ?_
      have hj' : j ≤ n := by have := (mem_Ico.1 hj).2; omega
      have h3 : ((half (pre j)).card : ℝ) ≤ q ^ (pre j).card * n.choose a :=
        half_count han hn0 (pre j)
      have h4 : ((half (suf j)).card : ℝ) ≤ q ^ (suf j).card * n.choose a :=
        half_count han hn0 (suf j)
      rw [hpre j hj'] at h3; rw [hsuf j hj'] at h4
      linarith
    rw [← mul_sum, ← sum_mul] at h1
    have h2 : ∑ j ∈ Ico u (n + 1), q ^ j ≤ 2 * q ^ u := by
      have h3 : ∀ m, ∑ j ∈ range m, q ^ j ≤ 2 - 2 * q ^ m := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [sum_range_succ, pow_succ]
          have : 0 < q ^ m := by positivity
          nlinarith
      rw [sum_Ico_eq_sum_range]
      simp only [pow_add]
      rw [← mul_sum, mul_comm (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ((h3 _).trans ?_) (by positivity)
      have : 0 < q ^ (n + 1 - u) := by positivity
      linarith
    have h3 : (0 : ℝ) ≤ n.choose a := Nat.cast_nonneg _
    nlinarith
  -- the injection
  have hinj : ((tabs s).filter fun f => (rowSize s i₀ : ℝ) + ε * a < rowSize (V f) 0).card ≤
      BM.card * nx Y := by
    rw [nx_eq, ← card_product]
    have hYe : Y = s.filter fun p => p.1 ∉ ({i₀} : Finset ℕ) := by
      rw [hY]; ext p; simp
    refine card_le_card_of_injOn (fun f => (outs i₀ f, res {i₀} f)) (fun f hf => ?_) ?_
    · obtain ⟨hf, hb⟩ := mem_filter.1 (mem_coe.1 hf)
      have hO : (outs i₀ f).card = a := by rw [← ha, hY]; exact card_cells f fun p => p.1 ≠ i₀
      have h1 : rowSize s i₀ < rowSize (V f) 0 := by
        have : (rowSize s i₀ : ℝ) < rowSize (V f) 0 := by
          have : 0 < ε * a := by positivity
          linarith
        exact_mod_cast this
      obtain ⟨j, k, hj, hk, h2⟩ := excess f (i₀ := i₀) (by rw [hO]; omega)
      refine mem_coe.2 (mem_product.2 ⟨?_, by rw [hYe]; exact res_mem _ hf⟩)
      have hOm : outs i₀ f ∈ powersetCard a (univ : Finset (Fin n)) :=
        mem_powersetCard.2 ⟨subset_univ _, hO⟩
      have hle : ∀ J : Finset (Fin n), (outs i₀ f ∩ J).card ≤ J.card := fun J =>
        card_le_card inter_subset_right
      have h3 := hle (pre j); have h4 := hle (suf k)
      rw [hpre j hj] at h3; rw [hsuf k hk] at h4
      have h2' : rowSize (V f) 0 + j + k ≤ rowSize s i₀ + 2 * (outs i₀ f ∩ pre j).card +
          2 * (outs i₀ f ∩ suf k).card := h2
      have h2'' : (rowSize (V f) 0 : ℝ) + j + k ≤ rowSize s i₀ + 2 * (outs i₀ f ∩ pre j).card +
          2 * (outs i₀ f ∩ suf k).card := by exact_mod_cast h2'
      by_cases h5 : j + u ≤ 2 * (outs i₀ f ∩ pre j).card
      · refine mem_biUnion.2 ⟨j, mem_Ico.2 ⟨by omega, by omega⟩, mem_union_left _
          (mem_filter.2 ⟨hOm, by dsimp only; rw [hpre j hj]; omega⟩)⟩
      by_cases h6 : k + u ≤ 2 * (outs i₀ f ∩ suf k).card
      · refine mem_biUnion.2 ⟨k, mem_Ico.2 ⟨by omega, by omega⟩, mem_union_right _
          (mem_filter.2 ⟨hOm, by dsimp only; rw [hsuf k hk]; omega⟩)⟩
      · exfalso
        have h7 : 2 * ((outs i₀ f ∩ pre j).card : ℝ) + 1 ≤ j + u := by exact_mod_cast not_le.1 h5
        have h8 : 2 * ((outs i₀ f ∩ suf k).card : ℝ) + 1 ≤ k + u := by exact_mod_cast not_le.1 h6
        have h9 := Nat.ceil_lt_add_one (show 0 ≤ ε * a / 2 by positivity)
        rw [← hu] at h9
        linarith
    · intro f hf f' hf' e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine pat_res_inj hs {i₀} (mem_filter.1 (mem_coe.1 hf)).1 (mem_filter.1 (mem_coe.1 hf')).1
        (funext fun t => ?_) e2
      have h1 : (f t).val.1 ≠ i₀ ↔ (f' t).val.1 ≠ i₀ := by
        have := Finset.ext_iff.1 e1 t
        simpa [outs] using this
      unfold pat
      by_cases h2 : (f t).val.1 = i₀
      · have h3 : (f' t).val.1 = i₀ := by by_contra h; exact h1.2 h h2
        rw [dite_eq_left (by simp [h2]), dite_eq_left (by simp [h3])]
        exact congrArg some (Subtype.ext (h2.trans h3.symm))
      · rw [dite_eq_right (by simpa using h2), dite_eq_right (by simpa using h1.1 h2)]
  have hcount := dominant_count hs i₀ ha (by omega)
  have hcount' : ((n - 2 * a).choose a : ℝ) * nx Y ≤ nx s := by exact_mod_cast hcount
  have hsh := choose_shift h6 hn0
  rw [← hq2] at hsh
  have hexp : Real.exp (q ^ 2) ^ a ≤ Real.exp 1 ^ u := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 : q ^ 2 ≤ ε / 2 := by nlinarith
    calc _ ≤ (a : ℝ) * (ε / 2) := by gcongr
      _ ≤ _ := by linarith
  have h3q : 4 * (q * Real.exp 1) ^ u ≤ ε := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h2 : q * Real.exp 1 ≤ ε / 4 := by nlinarith [Real.exp_pos 1]
    have h3 : (q * Real.exp 1) ^ u ≤ (q * Real.exp 1) ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by linarith) hu1
    rw [pow_one] at h3; linarith
  calc _ ≤ (BM.card : ℝ) * nx Y := by exact_mod_cast hinj
    _ ≤ 4 * q ^ u * ((n - 2 * a).choose a * Real.exp (q ^ 2) ^ a) * nx Y := by
        refine mul_le_mul_of_nonneg_right (hBMc.trans ?_) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hsh (by positivity)
    _ ≤ 4 * q ^ u * ((n - 2 * a).choose a * Real.exp 1 ^ u) * nx Y := by gcongr
    _ = 4 * (q * Real.exp 1) ^ u * ((n - 2 * a).choose a * nx Y) := by rw [mul_pow]; ring
    _ ≤ ε * nx s := mul_le_mul h3q hcount' (by positivity) hε.le

end BksSkewNormality
