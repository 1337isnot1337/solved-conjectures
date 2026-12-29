import Conjectures.BksSkewNormality.GreeneV

/-!
# Separating long rows

For a skew diagram and a number `b`, some rows longer than `b` are separated from the other rows at
a small cost in the number of standard tableaux.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

/-! ## Factorials -/

theorem exp_inv_le (r : ℕ) : Real.exp (1 / ((r : ℝ) + 1)) * r ≤ r + 1 := by
  have h0 : (0 : ℝ) < r + 1 := by positivity
  have h1 := Real.add_one_le_exp (-(1 / ((r : ℝ) + 1)))
  have h2 : -(1 / ((r : ℝ) + 1)) + 1 = r / (r + 1) := by field_simp; ring
  rw [h2, div_le_iff₀ h0] at h1
  calc _ ≤ Real.exp (1 / ((r : ℝ) + 1)) * (Real.exp (-(1 / ((r : ℝ) + 1))) * (r + 1)) := by gcongr
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; simp

theorem factorial_upper (r : ℕ) : (r.factorial : ℝ) * Real.exp r ≤ r ^ r * (r + 1) ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := exp_inv_le r
    have h2 := exp_inv_le (r + 1)
    push_cast at h2
    have h3 : Real.exp 1 = Real.exp (1 / ((r : ℝ) + 1)) ^ r * Real.exp (1 / ((r : ℝ) + 1)) := by
      rw [← pow_succ, ← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    have h4 : Real.exp (1 / ((r : ℝ) + 1)) ≤ Real.exp (1 / ((r : ℝ) + 1 + 1)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
    have h5 : Real.exp (1 / ((r : ℝ) + 1)) ^ r * r ^ r ≤ ((r : ℝ) + 1) ^ r := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 r
    have h6 : Real.exp (1 / ((r : ℝ) + 1)) * ((r : ℝ) + 1) ^ 2 ≤ ((r : ℝ) + 1 + 1) ^ 2 := by
      calc _ ≤ Real.exp (1 / ((r : ℝ) + 1 + 1)) ^ 2 * ((r : ℝ) + 1) ^ 2 := by gcongr
        _ = (Real.exp (1 / ((r : ℝ) + 1 + 1)) * (r + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 2
    rw [Nat.factorial_succ]; push_cast
    rw [Real.exp_add]
    calc (r + 1 : ℝ) * r.factorial * (Real.exp r * Real.exp 1) =
          (r + 1) * Real.exp 1 * (r.factorial * Real.exp r) := by ring
      _ ≤ (r + 1) * Real.exp 1 * (r ^ r * (r + 1) ^ 2) := by gcongr
      _ = (r + 1) * (Real.exp (1 / ((r : ℝ) + 1)) ^ r * r ^ r) *
          (Real.exp (1 / ((r : ℝ) + 1)) * (r + 1) ^ 2) := by rw [h3]; ring
      _ ≤ (r + 1) * (r + 1) ^ r * (r + 1 + 1) ^ 2 := by gcongr
      _ = _ := by rw [pow_succ]; ring

theorem factorial_drop (u d : ℕ) :
    (u.factorial : ℝ) * ((u + d : ℕ) : ℝ) ^ d ≤ Real.exp 1 ^ d * (u + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : ((u + d + 1 : ℕ) : ℝ) ^ d ≤ Real.exp 1 * ((u + d : ℕ) : ℝ) ^ d := by
      rcases Nat.eq_zero_or_pos (u + d) with h | h
      · have : d = 0 := by omega
        subst this; simp
      · have h2 : (0 : ℝ) < ((u + d : ℕ) : ℝ) := by exact_mod_cast h
        have h3 : ((u + d + 1 : ℕ) : ℝ) ≤ Real.exp (1 / (u + d : ℕ)) * (u + d : ℕ) := by
          have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 / ((u + d : ℕ) : ℝ))) h2.le
          rw [add_mul, one_div, inv_mul_cancel₀ h2.ne'] at this
          push_cast at this ⊢; rw [one_div]; linarith
        calc _ ≤ (Real.exp (1 / (u + d : ℕ)) * (u + d : ℕ)) ^ d := by gcongr
          _ = Real.exp (d * (1 / (u + d : ℕ))) * ((u + d : ℕ) : ℝ) ^ d := by
              rw [mul_pow, ← Real.exp_nat_mul]
          _ ≤ _ := by
              gcongr
              rw [mul_one_div, div_le_one h2]; push_cast; linarith [(Nat.cast_nonneg u : (0:ℝ) ≤ u)]
    have h4 : ((u + (d + 1)).factorial : ℝ) = (u + d + 1 : ℕ) * (u + d).factorial := by
      rw [← add_assoc, Nat.factorial_succ]; push_cast; ring
    rw [h4, ← add_assoc, pow_succ, pow_succ]
    calc _ = u.factorial * ((u + d + 1 : ℕ) : ℝ) ^ d * (u + d + 1 : ℕ) := by ring
      _ ≤ u.factorial * (Real.exp 1 * ((u + d : ℕ) : ℝ) ^ d) * (u + d + 1 : ℕ) := by gcongr
      _ = (u.factorial * ((u + d : ℕ) : ℝ) ^ d) * Real.exp 1 * (u + d + 1 : ℕ) := by ring
      _ ≤ (Real.exp 1 ^ d * (u + d).factorial) * Real.exp 1 * (u + d + 1 : ℕ) := by gcongr
      _ = _ := by ring

/-! ## Hook products by rows -/

theorem prod_arms (S : Finset ℕ) (R : ℕ) :
    ∏ j ∈ S, ((S.filter fun j' => j < j').card + 1 + R) = S.card.factorial * (R + S.card).choose S.card := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => lt_irrefl _ (ha a h)
    rw [prod_insert hn, card_insert_of_notMem hn, Nat.ascFactorial_succ, ← ih]
    have h1 : (insert a S).filter (fun j' => a < j') = S := by
      ext x; simp only [mem_filter, mem_insert]
      exact ⟨fun h => h.1.resolve_left (by omega), fun h => ⟨Or.inr h, ha x h⟩⟩
    rw [h1]
    congr 1
    · omega
    · refine prod_congr rfl fun j hj => ?_
      have := ha j hj
      rw [filter_insert, ite_eq_right (by omega)]

theorem hook_rows {E : Diagram} {X : Finset ℕ} (hX : ∀ p ∈ E, p.1 ∈ X) :
    ∏ x ∈ E, (hd E x + 1) ≤
      ∏ i ∈ X, ((rowSize E i).factorial * (X.card + rowSize E i).choose (rowSize E i)) := by
  rw [← prod_fiberwise_of_maps_to (t := X) (g := Prod.fst) hX]
  refine prod_le_prod fun i _ => ?_
  let S := (E.filter fun q => q.1 = i).image Prod.snd
  have hS : S.card = rowSize E i := card_image_of_injOn fun a ha b hb h => Prod.ext
    ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) h
  have memS : ∀ j, j ∈ S ↔ (i, j) ∈ E := fun j => by
    simp only [S, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h1, rfl⟩, rfl⟩; exact h1
    · intro h; exact ⟨(i, j), ⟨h, rfl⟩, rfl⟩
  rw [← hS, ← prod_arms, prod_image fun a ha b hb h => Prod.ext
    ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) h]
  refine prod_le_prod fun x hx => ?_
  obtain ⟨hx, rfl⟩ := mem_filter.1 hx
  have h1 : hset E x ⊆ ((S.filter fun j' => x.2 < j').image fun j => (x.1, j)) ∪
      X.image fun i => (i, x.2) := by
    intro y hy
    obtain ⟨hy, h | h⟩ := mem_filter.1 hy
    · refine mem_union_left _ (mem_image.2 ⟨y.2, mem_filter.2 ⟨(memS _).2 ?_, h.2⟩, ?_⟩)
      · rw [← h.1]; exact hy
      · rw [← h.1]
    · exact mem_union_right _ (mem_image.2 ⟨y.1, hX y hy, by rw [← h.1]⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := card_image_le (s := S.filter fun j' => x.2 < j') (f := fun j => (x.1, j))
  have h4 := card_image_le (s := X) (f := fun i => (i, x.2))
  unfold hd; omega

/-! ## Selecting rows -/

/-- All rows from `i` to `i'` are longer than `b`. -/
def Run (s : Diagram) (b i i' : ℕ) : Prop := ∀ x, min i i' ≤ x → x ≤ max i i' → b < rowSize s x

theorem Run.symm {s : Diagram} {b i i' : ℕ} (h : Run s b i i') : Run s b i' i := fun x h1 h2 =>
  h x (by rwa [min_comm]) (by rwa [max_comm])

theorem Run.trans {s : Diagram} {b i i' i'' : ℕ} (h : Run s b i i') (h' : Run s b i' i'') :
    Run s b i i'' := fun x h1 h2 => by
  by_cases h3 : min i i' ≤ x ∧ x ≤ max i i'
  · exact h x h3.1 h3.2
  · exact h' x (by omega) (by omega)

/-- The selected rows. -/
noncomputable def sel (s : Diagram) (b : ℕ) : Finset ℕ :=
  (s.image Prod.fst).filter fun i => ∃ i₀, Run s b i i₀ ∧ 2 * b ≤ rowSize s i₀

/-- The separation of the selected rows. -/
theorem separate {s : Diagram} (hs : skew s) (b : ℕ) :
    (∀ i ∈ sel s b, b < rowSize s i) ∧
    skew (s.filter fun p => p.1 ∉ sel s b) ∧
    (∀ i, rowSize (s.filter fun p => p.1 ∉ sel s b) i ≤ 2 * b) ∧
    ∃ u : ℕ → ℕ, (∀ i ∈ sel s b, u i ≤ rowSize s i ∧ rowSize s i ≤ u i + 2 * b) ∧
      ((s.filter fun p => p.1 ∉ sel s b).card + ∑ i ∈ sel s b, u i).factorial *
          nx (s.filter fun p => p.1 ∉ sel s b) ≤
        nx s * ((s.filter fun p => p.1 ∉ sel s b).card.factorial *
          ∏ i ∈ sel s b, ((u i).factorial * ((sel s b).card + s.card) ^ (sel s b).card)) := by
  obtain ⟨m, l, hp⟩ := hs.exists_prof
  set X := sel s b with hX
  have hsel : ∀ i, i ∈ X ↔ ∃ i₀, Run s b i i₀ ∧ 2 * b ≤ rowSize s i₀ := fun i => by
    rw [hX, sel, mem_filter]
    refine and_iff_right_of_imp ?_
    rintro ⟨i₀, h1, _⟩
    have := h1 i (by omega) (by omega)
    obtain ⟨p, hp⟩ := card_pos.1 (show 0 < rowSize s i by omega)
    obtain ⟨h2, h3⟩ := mem_filter.1 hp
    exact mem_image.2 ⟨p, h2, h3⟩
  have hb : ∀ i ∈ X, b < rowSize s i := fun i hi => by
    obtain ⟨i₀, h1, _⟩ := (hsel i).1 hi
    exact h1 i (by omega) (by omega)
  have hrun : ∀ i i', i ∈ X → Run s b i i' → i' ∈ X := fun i i' hi h => by
    obtain ⟨i₀, h1, h2⟩ := (hsel i).1 hi
    exact (hsel i').2 ⟨i₀, h.symm.trans h1, h2⟩
  have hself : ∀ i ∈ X, Run s b i i := fun i hi x h1 h2 => by
    obtain rfl : x = i := by omega
    exact hb x hi
  -- the extreme columns of a run
  have hHL : ∀ i, ∃ H L, i ∈ X → (∀ i', Run s b i i' → l i' ≤ H ∧ L ≤ m i') ∧
      (∃ i₁, Run s b i i₁ ∧ H = l i₁) ∧ ∃ i₂, Run s b i i₂ ∧ L = m i₂ := by
    intro i
    by_cases hi : i ∈ X
    swap
    · exact ⟨0, 0, fun h => absurd h hi⟩
    have fin : (((s.image Prod.fst).filter fun i' => Run s b i i')).Nonempty :=
      ⟨i, mem_filter.2 ⟨(mem_filter.1 hi).1, hself i hi⟩⟩
    have memc : ∀ i', Run s b i i' → i' ∈ (s.image Prod.fst).filter fun i' => Run s b i i' :=
      fun i' h => mem_filter.2 ⟨(mem_filter.1 (hrun i i' hi h)).1, h⟩
    obtain ⟨i₁, h1, h2⟩ := exists_max_image _ l fin
    obtain ⟨i₂, h3, h4⟩ := exists_min_image _ m fin
    exact ⟨l i₁, m i₂, fun _ => ⟨fun i' h => ⟨h2 i' (memc i' h), h4 i' (memc i' h)⟩,
      ⟨i₁, (mem_filter.1 h1).2, rfl⟩, i₂, (mem_filter.1 h3).2, rfl⟩⟩
  choose H L hHL using hHL
  have hrow : ∀ i, rowSize s i = l i - m i := hp.rowSize
  have hHeq : ∀ i i', i ∈ X → Run s b i i' → H i = H i' ∧ L i = L i' := fun i i' hi h => by
    obtain ⟨h1, ⟨a, h2, h3⟩, c, h4, h5⟩ := hHL i hi
    obtain ⟨h1', ⟨a', h2', h3'⟩, c', h4', h5'⟩ := hHL i' (hrun i i' hi h)
    have e1 := (h1' a (h.symm.trans h2)).1; have e2 := (h1 a' (h.trans h2')).1
    have e3 := (h1' c (h.symm.trans h4)).2; have e4 := (h1 c' (h.trans h4')).2
    omega
  have hgap : ∀ i ∈ X, L i + 2 * b ≤ H i := fun i hi => by
    obtain ⟨i₀, h1, h2⟩ := (hsel i).1 hi
    have h3 := (hHL i hi).1 i₀ h1
    have := hrow i₀; have := hp.le i₀; omega
  have hup : ∀ i ∈ X, ∀ i₀ j, i₀ < i → ¬ Run s b i i₀ → (i₀, j) ∈ s → H i ≤ j + b := by
    intro i hi i₀ j hlt hn hj
    simp only [Run, not_forall, not_lt] at hn
    obtain ⟨x, h1, h2, h3⟩ := hn
    obtain ⟨_, ⟨i₁, h4, h5⟩, _⟩ := hHL i hi
    have h6 : x < i₁ := by
      by_contra hc
      have h7 : x ≠ i := by rintro rfl; have := hb x hi; omega
      have := h4 x (by omega) (by omega); omega
    have h7 := hp.al h6.le
    have h8 := hp.am (show i₀ ≤ x by omega)
    have h9 := (hp.mem i₀ j).1 hj
    have := hrow x; have := hp.le x; omega
  have hdn : ∀ i ∈ X, ∀ i₀ j, i < i₀ → ¬ Run s b i i₀ → (i₀, j) ∈ s → j < L i + b := by
    intro i hi i₀ j hlt hn hj
    simp only [Run, not_forall, not_lt] at hn
    obtain ⟨x, h1, h2, h3⟩ := hn
    obtain ⟨_, _, i₁, h4, h5⟩ := hHL i hi
    have h6 : i₁ < x := by
      by_contra hc
      have h7 : x ≠ i := by rintro rfl; have := hb x hi; omega
      have := h4 x (by omega) (by omega); omega
    have h7 := hp.am h6.le
    have h8 := hp.al (show x ≤ i₀ by omega)
    have h9 := (hp.mem i₀ j).1 hj
    have := hrow x; have := hp.le x; omega
  set Y := s.filter fun p => p.1 ∉ X with hY
  let I := s.filter fun p => p.1 ∈ X ∧ p.2 < L p.1 + b
  let F := s.filter fun p => p.1 ∈ X ∧ H p.1 ≤ p.2 + b
  let E := s.filter fun p => p.1 ∈ X ∧ L p.1 + b ≤ p.2 ∧ p.2 + b < H p.1
  have hskY : skew Y := by
    rintro ⟨i₀, j₀⟩ hp' ⟨i₁, j₁⟩ hr ⟨i, j⟩ hpq hqr
    obtain ⟨h1, h2⟩ := mem_filter.1 hp'
    obtain ⟨h3, h4⟩ := mem_filter.1 hr
    refine mem_filter.2 ⟨hs _ h1 _ h3 _ hpq hqr, fun hi => ?_⟩
    obtain ⟨a1, a2⟩ := Prod.mk_le_mk.1 hpq
    obtain ⟨a3, a4⟩ := Prod.mk_le_mk.1 hqr
    have b1 : ¬ Run s b i i₀ := fun h => h2 (hrun _ _ hi h)
    have b2 : ¬ Run s b i i₁ := fun h => h4 (hrun _ _ hi h)
    have c1 := hup i hi i₀ j₀ (lt_of_le_of_ne a1 (by rintro rfl; exact h2 hi)) b1 h1
    have c2 := hdn i hi i₁ j₁ (lt_of_le_of_ne a3 (by rintro rfl; exact h4 hi)) b2 h3
    have := hgap i hi; omega
  have hskE : skew E := by
    rintro ⟨i₀, j₀⟩ hp' ⟨i₁, j₁⟩ hr ⟨i, j⟩ hpq hqr
    obtain ⟨h1, h2, h3, h3'⟩ := mem_filter.1 hp'
    obtain ⟨h4, h5, h6, h6'⟩ := mem_filter.1 hr
    simp only at h2 h3 h3' h5 h6 h6'
    obtain ⟨a1, a2⟩ := Prod.mk_le_mk.1 hpq
    obtain ⟨a3, a4⟩ := Prod.mk_le_mk.1 hqr
    have b1 : Run s b i₀ i₁ := by
      by_contra hn
      have hlt : i₀ < i₁ := lt_of_le_of_ne (a1.trans a3) (by rintro rfl; exact hn (hself _ h2))
      have := hdn i₀ h2 i₁ j₁ hlt hn h4
      omega
    have b2 : Run s b i₀ i := fun x hx1 hx2 => b1 x (by omega) (by omega)
    have e1 := hHeq _ _ h2 b1; have e2 := hHeq _ _ h2 b2
    refine mem_filter.2 ⟨hs _ h1 _ h4 _ hpq hqr, hrun _ _ h2 b2, ?_, ?_⟩ <;> simp only <;> omega
  have hYrow : ∀ i, rowSize Y i ≤ 2 * b := fun i => by
    by_cases hi : i ∈ X
    · rw [rowSize, card_eq_zero.2]
      · exact Nat.zero_le _
      · rw [filter_eq_empty_iff]; rintro p hp' rfl; exact (mem_filter.1 hp').2 hi
    · have h1 : rowSize Y i ≤ rowSize s i := card_le_card (filter_subset_filter _ (filter_subset _ _))
      by_contra hc
      refine hi ((hsel i).2 ⟨i, fun x h2 h3 => ?_, by omega⟩)
      obtain rfl : x = i := by omega
      omega
  -- the count
  have hrowE : ∀ i ∈ X, rowSize s i ≤ rowSize E i + 2 * b := fun i hi => by
    have h1 : (s.filter fun q => q.1 = i) ⊆ (E.filter fun q => q.1 = i) ∪
        (((Ico (L i) (L i + b)).image fun j => (i, j)) ∪ (Ico (H i - b) (H i)).image fun j => (i, j)) := by
      rintro ⟨i', j⟩ hq
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      simp only at h2; subst h2
      have h3 := (hp.mem i' j).1 h1
      have h4 := (hHL i' hi).1 i' (hself i' hi)
      simp only [mem_union, mem_image, mem_Ico, Prod.mk.injEq, true_and, exists_eq_right]
      by_cases h5 : j < L i' + b
      · right; left; omega
      by_cases h6 : H i' ≤ j + b
      · right; right; omega
      · left; exact mem_filter.2 ⟨mem_filter.2 ⟨h1, hi, by simp only; omega, by simp only; omega⟩, rfl⟩
    refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans ?_) _))
    have h2 := card_image_le (s := Ico (L i) (L i + b)) (f := fun j => (i, j))
    have h3 := card_image_le (s := Ico (H i - b) (H i)) (f := fun j => (i, j))
    rw [Nat.card_Ico] at h2 h3; omega
  have hrowE' : ∀ i, rowSize E i ≤ rowSize s i := fun i =>
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  refine ⟨hb, hskY, hYrow, rowSize E, fun i hi => ⟨hrowE' i, hrowE i hi⟩, ?_⟩
  have cE : ∑ i ∈ X, rowSize E i = E.card := by
    rw [sum_rowSize, filter_true_of_mem fun p hp => (mem_filter.1 hp).2.1]
  have hdisj : Disjoint Y E := by
    rw [disjoint_left]; intro p h1 h2; exact (mem_filter.1 h1).2 (mem_filter.1 h2).2.1
  have s1 : nx (s \ I) ≤ nx s := by
    refine nx_lower (filter_subset _ _) ?_
    rintro ⟨i₀, j₀⟩ h1 ⟨i, j⟩ hq hle
    obtain ⟨h2, h3, h4⟩ := mem_filter.1 hq
    simp only at h3 h4
    obtain ⟨a1, a2⟩ := Prod.mk_le_mk.1 hle
    by_cases hr : Run s b i i₀
    · have := hHeq _ _ h3 hr
      exact mem_filter.2 ⟨h1, hrun _ _ h3 hr, by simp only; omega⟩
    · exfalso
      have := hup i h3 i₀ j₀ (lt_of_le_of_ne a1 (by rintro rfl; exact hr (hself _ h3))) hr h1
      have := hgap i h3; omega
  have s2 : nx ((s \ I) \ F) ≤ nx (s \ I) := by
    refine nx_upper ?_
    rintro ⟨i, j⟩ hq ⟨i₀, j₀⟩ h1 hle
    obtain ⟨h2, h3, h4⟩ := mem_filter.1 hq
    simp only at h3 h4
    have h1 := (mem_sdiff.1 h1).1
    obtain ⟨a1, a2⟩ := Prod.mk_le_mk.1 hle
    by_cases hr : Run s b i i₀
    · have := hHeq _ _ h3 hr
      exact mem_filter.2 ⟨h1, hrun _ _ h3 hr, by simp only; omega⟩
    · exfalso
      have := hdn i h3 i₀ j₀ (lt_of_le_of_ne a1 (by rintro rfl; exact hr (hself _ h3))) hr h1
      have := hgap i h3; omega
  have s3 : (s \ I) \ F = Y ∪ E := by
    ext p
    simp only [mem_sdiff, mem_union, I, F, E, hY, mem_filter]
    by_cases hi : p.1 ∈ X
    · simp only [hi, true_and, not_true, and_false, false_or, not_and, not_lt, not_le]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2 h1, h3 h1⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, fun _ => h2⟩, fun _ => h3⟩
    · simp [hi]
  have s4 := nx_union hdisj fun p hp' q hq => by
    obtain ⟨i₀, j₀⟩ := p
    obtain ⟨i, j⟩ := q
    obtain ⟨h1, h2⟩ := mem_filter.1 hp'
    obtain ⟨h3, h4, h5, h6⟩ := mem_filter.1 hq
    simp only at h2 h4 h5 h6
    have hr : ¬ Run s b i i₀ := fun h => h2 (hrun _ _ h4 h)
    have hne : i ≠ i₀ := by rintro rfl; exact h2 h4
    constructor <;> intro hle <;> obtain ⟨a1, a2⟩ := Prod.mk_le_mk.1 hle
    · have := hup i h4 i₀ j₀ (by omega) hr h1; omega
    · have := hdn i h4 i₀ j₀ (by omega) hr h1; omega
  have s5 : (Y.card + E.card).choose Y.card * (nx Y * nx E) ≤ nx s := by
    rw [← s3] at s4; exact s4.trans (s2.trans s1)
  have s6 : E.card.factorial ≤ nx E * ∏ x ∈ E, (hd E x + 1) := by exact_mod_cast hook_bound hskE
  have s7 := hook_rows (E := E) (X := X) fun p hp => (mem_filter.1 hp).2.1
  have s8 : ∏ i ∈ X, ((rowSize E i).factorial * (X.card + rowSize E i).choose (rowSize E i)) ≤
      ∏ i ∈ X, ((rowSize E i).factorial * (X.card + s.card) ^ X.card) := by
    refine prod_le_prod fun i _ => Nat.mul_le_mul_left _ ?_
    rw [Nat.choose_symm_add.symm]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.add_le_add_left
      ((hrowE' i).trans (card_le_card (filter_subset _ _))) _) _)
  rw [cE, ← Nat.add_choose_mul_factorial_mul_factorial]
  calc _ = ((Y.card + E.card).choose Y.card * nx Y) * (Y.card.factorial * E.card.factorial) := by
        rw [Nat.choose_symm_add]; ring
    _ ≤ ((Y.card + E.card).choose Y.card * nx Y) * (Y.card.factorial * (nx E * ∏ i ∈ X,
          ((rowSize E i).factorial * (X.card + s.card) ^ X.card))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (s6.trans (Nat.mul_le_mul_left _ (s7.trans s8))))
    _ = ((Y.card + E.card).choose Y.card * (nx Y * nx E)) * (Y.card.factorial * ∏ i ∈ X,
          ((rowSize E i).factorial * (X.card + s.card) ^ X.card)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ s5

end BksSkewNormality
