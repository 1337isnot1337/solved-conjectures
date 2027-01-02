import Conjectures.HallTenenbaumMinimum.Primes

/-!
# Elementary symmetric sums for the two moments

Lower bounds for an elementary symmetric sum, with and without a bound on the product of the
chosen primes, and the sum over pairs of sets of equal size organized by their intersection.
-/

namespace ErdosBarrierHeights

open Finset
open Erdos301Density (esym esym_zero esym_insert esym_le esym_nonneg esym_empty_succ pow_add_ge)
open scoped Classical

theorem taylor_two {l y : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) (m : ℕ) :
    (l + y) ^ (m + 2) ≤ l ^ (m + 2) + (m + 2) * y * l ^ (m + 1) +
      (m + 2) * (m + 1) / 2 * y ^ 2 * (l + y) ^ m := by
  induction m with
  | zero => push_cast; nlinarith
  | succ m ih =>
    have h1 := mul_le_mul_of_nonneg_right ih (show 0 ≤ l + y by positivity)
    have h2 : l ^ (m + 1) ≤ (l + y) ^ (m + 1) := by gcongr; linarith
    have h3 : (m + 2 : ℝ) * y ^ 2 * l ^ (m + 1) ≤ (m + 2) * y ^ 2 * (l + y) ^ (m + 1) := by gcongr
    push_cast
    calc (l + y) ^ (m + 1 + 2) = (l + y) ^ (m + 2) * (l + y) := by ring
      _ ≤ _ := h1
      _ = l ^ (m + 3) + (m + 3) * y * l ^ (m + 2) + (m + 2) * y ^ 2 * l ^ (m + 1) +
          (m + 2) * (m + 1) / 2 * y ^ 2 * (l + y) ^ (m + 1) := by ring
      _ ≤ l ^ (m + 3) + (m + 3) * y * l ^ (m + 2) + (m + 2) * y ^ 2 * (l + y) ^ (m + 1) +
          (m + 2) * (m + 1) / 2 * y ^ 2 * (l + y) ^ (m + 1) := by linarith
      _ = _ := by ring

/-- The probability of a collision among `k` independent draws, in the form
`k! e_k ≥ λ^k - (k (k - 1) / 2) λ^(k-2) ∑ x²`. -/
theorem esym_ge (s : Finset ℕ) {x : ℕ → ℝ} (hx : ∀ q ∈ s, 0 ≤ x q) (k : ℕ) :
    (∑ q ∈ s, x q) ^ k - k * (k - 1) / 2 * (∑ q ∈ s, x q ^ 2) * (∑ q ∈ s, x q) ^ (k - 2) ≤
      k.factorial * esym s k x := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rcases k with _ | k
    · simp [esym_zero]
    · simp [esym_empty_succ]
  | insert a s ha ih =>
    have hxs : ∀ q ∈ s, 0 ≤ x q := fun q hq => hx q (mem_insert_of_mem hq)
    have hy : 0 ≤ x a := hx a (mem_insert_self _ _)
    have hl : 0 ≤ ∑ q ∈ s, x q := sum_nonneg hxs
    have hS : 0 ≤ ∑ q ∈ s, x q ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have ih' := ih hxs
    rcases k with _ | _ | m
    · simp [esym_zero]
    · have h1 := ih' 1
      rw [esym_insert ha, esym_zero, sum_insert ha]
      norm_num at h1 ⊢
      linarith
    · rw [esym_insert ha, sum_insert ha, sum_insert ha]
      have h1 := ih' (m + 2)
      have h2 := mul_le_mul_of_nonneg_left (ih' (m + 1)) (show 0 ≤ (m + 2 : ℝ) * x a by positivity)
      have h3 := taylor_two hl hy m
      set l := ∑ q ∈ s, x q
      set S := ∑ q ∈ s, x q ^ 2
      set y := x a
      simp only [Nat.add_sub_cancel] at h1 ⊢
      have h4 : (m : ℝ) * (y * l ^ (m - 1)) + l ^ m ≤ (l + y) ^ m := by
        rcases m with _ | j
        · simp
        · have := pow_add_ge hl hy j
          simp only [Nat.add_sub_cancel]
          push_cast
          linarith
      have h5 := mul_le_mul_of_nonneg_left h4
        (show 0 ≤ (m + 2 : ℝ) * (m + 1) / 2 * S by positivity)
      have h6 : ((m + 2).factorial : ℝ) * (esym s (m + 2) x + y * esym s (m + 1) x) =
          (m + 2).factorial * esym s (m + 2) x +
            (m + 2) * y * ((m + 1).factorial * esym s (m + 1) x) := by
        rw [Nat.factorial_succ (m + 1)]; push_cast; ring
      push_cast at h1 h2 ⊢
      rw [h6, add_comm y l]
      linarith

/-- Restricting to sets of primes with product at most `Q` loses little. -/
theorem esym_restricted_ge (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (k : ℕ) {Q : ℝ} (hQ : 1 < Q) :
    esym P (k + 1) (fun p => 1 / (p : ℝ)) -
      (∑ p ∈ P, Real.log p / p) / Real.log Q * ((∑ p ∈ P, 1 / (p : ℝ)) ^ k / k.factorial) ≤
    ∑ B ∈ (P.powersetCard (k + 1)).filter (fun B => ((∏ p ∈ B, p : ℕ) : ℝ) ≤ Q),
      ∏ p ∈ B, 1 / (p : ℝ) := by
  have hlQ : 0 < Real.log Q := Real.log_pos hQ
  set x : ℕ → ℝ := fun p => 1 / (p : ℝ)
  have hx0 : ∀ B : Finset ℕ, 0 ≤ ∏ p ∈ B, x p := fun B => prod_nonneg fun p _ => by positivity
  have h1 := sum_filter_add_sum_filter_not (P.powersetCard (k + 1))
    (fun B => ((∏ p ∈ B, p : ℕ) : ℝ) ≤ Q) (fun B => ∏ p ∈ B, x p)
  have h2 : ∑ B ∈ (P.powersetCard (k + 1)).filter (fun B => ¬ ((∏ p ∈ B, p : ℕ) : ℝ) ≤ Q),
      ∏ p ∈ B, x p ≤ (Real.log Q)⁻¹ * ∑ B ∈ P.powersetCard (k + 1),
        ∑ p ∈ B, Real.log p * ∏ q ∈ B, x q := by
    rw [mul_sum]
    refine (sum_le_sum fun B hB => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun B hB _ => mul_nonneg (by positivity) (sum_nonneg fun p _ =>
        mul_nonneg (Real.log_natCast_nonneg p) (hx0 B)))
    obtain ⟨hB1, hB2⟩ := mem_filter.1 hB
    have hBP := (mem_powersetCard.1 hB1).1
    rw [← sum_mul, ← mul_assoc]
    refine le_mul_of_one_le_left (hx0 B) ?_
    rw [inv_mul_eq_div, one_le_div hlQ, ← Real.log_prod fun p hp =>
      Nat.cast_ne_zero.2 (by have := hP p (hBP hp); omega)]
    have := Real.log_le_log (by linarith) (not_le.1 hB2).le
    push_cast at this
    exact this
  have h3 : ∑ B ∈ P.powersetCard (k + 1), ∑ p ∈ B, Real.log p * ∏ q ∈ B, x q ≤
      (∑ p ∈ P, Real.log p / p) * esym P k x := by
    unfold esym
    rw [sum_mul_sum, sum_sigma', ← sum_product']
    refine sum_le_sum_of_injOn (fun y => (y.2, y.1.erase y.2)) ?_ ?_ ?_ ?_
    · rintro ⟨B, p⟩ hy ⟨B', p'⟩ hy' h
      simp only [mem_coe, mem_sigma] at hy hy'
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have : B = B' := by rw [← insert_erase hy.2, h, insert_erase hy'.2]
      subst this; rfl
    · refine image_subset_iff.2 ?_
      rintro ⟨B, p⟩ hy
      simp only [mem_sigma, mem_powersetCard] at hy
      rw [mem_product, mem_powersetCard]
      exact ⟨hy.1.1 hy.2, (erase_subset _ _).trans hy.1.1, by
        rw [card_erase_of_mem hy.2, hy.1.2]; rfl⟩
    · rintro ⟨B, p⟩ hy
      simp only [mem_sigma] at hy
      simp only
      rw [← mul_prod_erase B x hy.2]
      exact le_of_eq (by simp only [x]; ring)
    · rintro ⟨p, B⟩ - -
      exact mul_nonneg (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)) (hx0 B)
  have h4 := esym_le P (x := x) (fun p _ => by positivity) k
  have h5 : 0 ≤ ∑ p ∈ P, Real.log p / p :=
    sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have h6 : (Real.log Q)⁻¹ * ∑ B ∈ P.powersetCard (k + 1), ∑ p ∈ B, Real.log p * ∏ q ∈ B, x q ≤
      (∑ p ∈ P, Real.log p / p) / Real.log Q * ((∑ p ∈ P, x p) ^ k / k.factorial) := by
    rw [div_mul_eq_mul_div, inv_mul_eq_div]
    gcongr
    exact h3.trans (by gcongr)
  unfold esym
  linarith

/-- Pairs of `t`-sets, organized by their intersection, which is required to lie in `P'`. -/
theorem pair_sum_le (P P' : Finset ℕ) (t : ℕ) {x y : ℕ → ℝ} (hx : ∀ p, 0 ≤ x p) (hy : ∀ p, 0 ≤ y p) :
    ∑ q ∈ (P.powersetCard t ×ˢ P.powersetCard t).filter (fun q => q.1 ∩ q.2 ⊆ P'),
      ((∏ p ∈ q.1 ∩ q.2, y p) * ∏ p ∈ q.1 \ q.2, x p) * ∏ p ∈ q.2 \ q.1, x p ≤
    ∑ k ∈ range (t + 1), (esym P' k y * esym P (t - k) x) * esym P (t - k) x := by
  unfold esym
  have hR : ∀ k ∈ range (t + 1), (∑ K ∈ P'.powersetCard k, ∏ q ∈ K, y q) *
      (∑ K ∈ P.powersetCard (t - k), ∏ q ∈ K, x q) * (∑ K ∈ P.powersetCard (t - k), ∏ q ∈ K, x q) =
      ∑ z ∈ (P'.powersetCard k ×ˢ P.powersetCard (t - k)) ×ˢ P.powersetCard (t - k),
        ((∏ p ∈ z.1.1, y p) * ∏ p ∈ z.1.2, x p) * ∏ p ∈ z.2, x p := by
    intro k _
    simp only [sum_product, ← mul_sum, ← sum_mul]
  rw [sum_congr rfl hR, sum_sigma']
  refine sum_le_sum_of_injOn (fun q => (⟨(q.1 ∩ q.2).card, ((q.1 ∩ q.2, q.1 \ q.2), q.2 \ q.1)⟩ :
    Σ _ : ℕ, (Finset ℕ × Finset ℕ) × Finset ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨B, B'⟩ - ⟨D, D'⟩ - h
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨-, ⟨h1, h2⟩, h3⟩ := h
    have e1 : B = D := by
      rw [← sdiff_union_inter B B', h1, h2, sdiff_union_inter]
    have e2 : B' = D' := by
      rw [← sdiff_union_inter B' B, inter_comm B' B, h1, h3, inter_comm D D', sdiff_union_inter]
    rw [e1, e2]
  · refine image_subset_iff.2 ?_
    rintro ⟨B, B'⟩ hq
    simp only [mem_filter, mem_product, mem_powersetCard] at hq
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hq
    have h6 := card_inter_add_card_sdiff B B'
    have h7 := card_inter_add_card_sdiff B' B
    rw [inter_comm B' B] at h7
    simp only [mem_sigma, mem_range, mem_product, mem_powersetCard]
    exact ⟨by omega, ⟨⟨h5, trivial⟩, sdiff_subset.trans h1, by omega⟩, sdiff_subset.trans h3,
      by omega⟩
  · rintro ⟨B, B'⟩ -; exact le_rfl
  · rintro ⟨k, ⟨K, D⟩, D'⟩ - -
    exact mul_nonneg (mul_nonneg (prod_nonneg fun p _ => hy p) (prod_nonneg fun p _ => hx p))
      (prod_nonneg fun p _ => hx p)

theorem pow_factorial_shift {A : ℝ} (hA : 0 < A) {t k : ℕ} (hk : k ≤ t) :
    A ^ (t - k) / (t - k).factorial ≤ A ^ t / t.factorial * (t / A) ^ k := by
  have h1 : (t.factorial : ℝ) ≤ (t - k).factorial * (t : ℝ) ^ k := by
    have h := Nat.factorial_mul_descFactorial hk
    have h2 := Nat.descFactorial_le_pow t k
    rw [← h]
    exact_mod_cast Nat.mul_le_mul_left _ h2
  have h3 : A ^ t = A ^ (t - k) * A ^ k := by rw [← pow_add]; congr 1; omega
  rw [h3, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  calc A ^ (t - k) * (t.factorial * A ^ k) ≤
        A ^ (t - k) * (((t - k).factorial * (t : ℝ) ^ k) * A ^ k) := by gcongr
    _ = _ := by ring

/-- The sum over the size of the intersection. -/
theorem intersection_sum_le (P P' : Finset ℕ) (t : ℕ) {x y : ℕ → ℝ} (hx : ∀ p, 0 ≤ x p)
    (hy : ∀ p, 0 ≤ y p) {A : ℝ} (hA : 0 < A) (hxA : ∑ p ∈ P, x p ≤ A) :
    ∑ k ∈ range (t + 1), (esym P' k y * esym P (t - k) x) * esym P (t - k) x ≤
      (A ^ t / t.factorial) ^ 2 * Real.exp ((∑ p ∈ P', y p) * (t / A) ^ 2) := by
  set B := ∑ p ∈ P', y p
  have hB : 0 ≤ B := sum_nonneg fun p _ => hy p
  have hx0 : 0 ≤ ∑ p ∈ P, x p := sum_nonneg fun p _ => hx p
  calc _ ≤ ∑ k ∈ range (t + 1), (A ^ t / t.factorial) ^ 2 *
        ((B * (t / A) ^ 2) ^ k / k.factorial) := by
        refine sum_le_sum fun k hk => ?_
        have h1 := esym_le P' (fun p _ => hy p) k
        have h2 : esym P (t - k) x ≤ A ^ t / t.factorial * (t / A) ^ k :=
          (esym_le P (fun p _ => hx p) (t - k)).trans ((by gcongr : _ ≤
            A ^ (t - k) / (t - k).factorial).trans (pow_factorial_shift hA (by
              rw [mem_range] at hk; omega)))
        have h3 : 0 ≤ esym P (t - k) x := esym_nonneg P _ fun p _ => hx p
        calc _ ≤ (B ^ k / k.factorial * (A ^ t / t.factorial * (t / A) ^ k)) *
              (A ^ t / t.factorial * (t / A) ^ k) := by gcongr
          _ = _ := by rw [mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]; ring
    _ ≤ _ := by
        rw [← mul_sum]
        gcongr
        exact Real.sum_le_exp_of_nonneg (by positivity) _

end ErdosBarrierHeights
