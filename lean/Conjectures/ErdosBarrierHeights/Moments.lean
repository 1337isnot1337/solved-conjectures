import Conjectures.ErdosBarrierHeights.Shifts
import Mathlib.Algebra.Order.Chebyshev

/-!
# The second moment method for the successful shifts

A shift `h ≤ N` succeeds at `n` when the primes of `P` dividing `n - h` form a set of exactly `t`
elements whose product is at most `Q`. This file bounds the first moment from below and the
off-diagonal second moment from above, as in inequality (6) of the divisor proof, and combines them
by the Cauchy–Schwarz inequality.
-/

namespace ErdosBarrierHeights

open Finset
open HallTenenbaumMinimum (exp_neg_le_one_sub sum_inv_sq_le)
open scoped Classical

/-- The `t`-subsets of `P` with product at most `Q`. -/
noncomputable def goodSets (P : Finset ℕ) (t : ℕ) (Q : ℝ) : Finset (Finset ℕ) :=
  (P.powersetCard t).filter fun B => ((∏ p ∈ B, p : ℕ) : ℝ) ≤ Q

theorem goodSets_card_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (t : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) :
    ((goodSets P t Q).card : ℝ) ≤ Q := by
  have h : (goodSets P t Q).card ≤ (Icc 1 ⌊Q⌋₊).card := by
    refine card_le_card_of_injOn (fun B => ∏ p ∈ B, p) ?_ ?_
    · intro B hB
      obtain ⟨h1, h2⟩ := mem_filter.1 hB
      have hBP := (mem_powersetCard.1 h1).1
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨prod_pos fun p hp => (hP p (hBP hp)).pos, Nat.le_floor h2⟩
    · intro B hB B' hB' h
      have hBP := (mem_powersetCard.1 (mem_filter.1 hB).1).1
      have hBP' := (mem_powersetCard.1 (mem_filter.1 hB').1).1
      simp only at h
      rw [← Nat.primeFactors_prod fun p hp => hP p (hBP hp), h,
        Nat.primeFactors_prod fun p hp => hP p (hBP' hp)]
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (Nat.cast_le.2 h).trans (Nat.floor_le hQ)

section

variable {P : Finset ℕ} {η Q : ℝ} {E z N X t : ℕ}

/-- The indicator of success at the shift `h`. -/
noncomputable def success (P : Finset ℕ) (t : ℕ) (Q : ℝ) (h n : ℕ) : ℝ :=
  if hits P h n ∈ goodSets P t Q then 1 else 0

theorem success_sum (S : Finset ℕ) (h : ℕ) : ∑ n ∈ S, success P t Q h n =
    ∑ B ∈ goodSets P t Q, ((S.filter fun n => hits P h n = B).card : ℝ) := by
  simp_rw [card_filter]
  push_cast
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_ite_eq]; rfl

theorem success_pair_sum (S : Finset ℕ) (h j : ℕ) :
    ∑ n ∈ S, success P t Q h n * success P t Q j n =
    ∑ q ∈ goodSets P t Q ×ˢ goodSets P t Q,
      ((S.filter fun n => hits P h n = q.1 ∧ hits P j n = q.2).card : ℝ) := by
  simp_rw [card_filter]
  push_cast
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_product]
  have e : ∀ B B' : Finset ℕ, (if hits P h n = B ∧ hits P j n = B' then (1 : ℝ) else 0) =
      (if hits P h n = B then 1 else 0) * (if hits P j n = B' then 1 else 0) := by
    intro B B'; by_cases h1 : hits P h n = B <;> by_cases h2 : hits P j n = B' <;> simp [h1, h2]
  simp_rw [e, ← mul_sum, ← sum_mul, sum_ite_eq]
  rfl

theorem first_moment_ge (hE : SharpBound η E) (hη : η ≤ 1) (hz : 2 ≤ z)
    (hPz : P ⊆ Nat.primesLE z) (hP5 : ∀ p ∈ P, 2 * 2 < p) (hNX : N ≤ X) (hQ : 0 ≤ Q) :
    N * ((1 - η) * (((X : ℝ) - N) * ((∏ p ∈ P, (1 - 1 / (p : ℝ))) *
      ∑ B ∈ goodSets P t Q, ∏ p ∈ B, 1 / (p : ℝ))) - Q * (z : ℝ) ^ E) ≤
    ∑ n ∈ Ioc N X, ∑ h ∈ Icc 1 N, success P t Q h n := by
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.1 (hPz hp)).2
  rw [sum_comm]
  have h1 : ∀ h ∈ Icc 1 N, (1 - η) * (((X : ℝ) - N) * ((∏ p ∈ P, (1 - 1 / (p : ℝ))) *
      ∑ B ∈ goodSets P t Q, ∏ p ∈ B, 1 / (p : ℝ))) - Q * (z : ℝ) ^ E ≤
      ∑ n ∈ Ioc N X, success P t Q h n := by
    intro h _
    rw [success_sum]
    calc _ ≤ (1 - η) * (((X : ℝ) - N) * ((∏ p ∈ P, (1 - 1 / (p : ℝ))) *
          ∑ B ∈ goodSets P t Q, ∏ p ∈ B, 1 / (p : ℝ))) - (goodSets P t Q).card * (z : ℝ) ^ E := by
          have := goodSets_card_le hP t hQ
          gcongr
      _ = ∑ B ∈ goodSets P t Q, ((1 - η) * (((X : ℝ) - N) * ((∏ p ∈ P, (1 - 1 / (p : ℝ))) *
          ∏ p ∈ B, 1 / (p : ℝ))) - (z : ℝ) ^ E) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
          simp_rw [← mul_sum]
      _ ≤ _ := sum_le_sum fun B hB => single_count_ge hE hη hz hPz hP5 hNX h
          (mem_powersetCard.1 (mem_filter.1 hB).1).1
  have h2 := card_nsmul_le_sum (Icc 1 N) _ _ h1
  rwa [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at h2

theorem first_moment_le (hE : SharpBound η E) (hη : 0 ≤ η) (hz : 2 ≤ z)
    (hPz : P ⊆ Nat.primesLE z) (hP5 : ∀ p ∈ P, 2 * 2 < p) (hNX : N ≤ X) (hQ : 0 ≤ Q) {A : ℝ}
    (hPA : ∑ p ∈ P, 1 / ((p : ℝ) - 2) ≤ A) :
    ∑ n ∈ Ioc N X, ∑ h ∈ Icc 1 N, success P t Q h n ≤
      N * ((1 + η) * (X * (Real.exp (-∑ p ∈ P, 1 / (p : ℝ)) * (A ^ t / t.factorial))) +
        Q * (z : ℝ) ^ E) := by
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.1 (hPz hp)).2
  have hp4 : ∀ p ∈ P, (4 : ℝ) < p := fun p hp => by exact_mod_cast hP5 p hp
  have h0 : ∀ p ∈ P, 0 ≤ 1 / ((p : ℝ) - 1) := fun p hp => by
    have := hp4 p hp; exact one_div_nonneg.2 (by linarith)
  have hes : ∑ B ∈ goodSets P t Q, ∏ p ∈ B, 1 / ((p : ℝ) - 1) ≤ A ^ t / t.factorial := by
    calc _ ≤ ∑ B ∈ P.powersetCard t, ∏ p ∈ B, 1 / ((p : ℝ) - 1) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun B hB _ => prod_nonneg fun p hp => h0 p ((mem_powersetCard.1 hB).1 hp)
      _ ≤ (∑ p ∈ P, 1 / ((p : ℝ) - 1)) ^ t / t.factorial := Erdos301Density.esym_le P h0 t
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg h0) (le_trans (sum_le_sum fun p hp => ?_) hPA) _)
            (Nat.cast_nonneg _)
          have := hp4 p hp
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [sum_comm]
  have h1 : ∀ h ∈ Icc 1 N, ∑ n ∈ Ioc N X, success P t Q h n ≤
      (1 + η) * (X * (Real.exp (-∑ p ∈ P, 1 / (p : ℝ)) * (A ^ t / t.factorial))) +
        Q * (z : ℝ) ^ E := by
    intro h _
    rw [success_sum]
    calc _ ≤ ∑ B ∈ goodSets P t Q, ((1 + η) * (X * (Real.exp (-∑ p ∈ P, 1 / (p : ℝ)) *
          ∏ p ∈ B, 1 / ((p : ℝ) - 1))) + (z : ℝ) ^ E) :=
          sum_le_sum fun B hB => single_count_le hE hη hz hPz hP5 hNX h
            (mem_powersetCard.1 (mem_filter.1 hB).1).1
      _ = (1 + η) * (X * (Real.exp (-∑ p ∈ P, 1 / (p : ℝ)) *
          ∑ B ∈ goodSets P t Q, ∏ p ∈ B, 1 / ((p : ℝ) - 1))) +
          (goodSets P t Q).card * (z : ℝ) ^ E := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
          simp_rw [← mul_sum]
      _ ≤ _ := by
          have := goodSets_card_le hP t hQ
          gcongr
  have h2 := sum_le_card_nsmul (Icc 1 N) _ _ h1
  rwa [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at h2

theorem pair_moment_le (hE : SharpBound η E) (hη : 0 ≤ η) (hz : 2 ≤ z)
    (hPz : P ⊆ Nat.primesLE z) (hP5 : ∀ p ∈ P, 2 * 2 < p) (hNX : N ≤ X) (hQ : 0 ≤ Q) {A c : ℝ}
    (hA : 0 < A) (hPA : ∑ p ∈ P, 1 / ((p : ℝ) - 2) ≤ A) (hc : 1 + 2 * (t / A) ^ 2 ≤ c) (h j : ℕ) :
    ∑ n ∈ Ioc N X, success P t Q h n * success P t Q j n ≤
      (1 + η) * (X * (Real.exp (-(2 * ∑ p ∈ P, 1 / (p : ℝ))) * (A ^ t / t.factorial) ^ 2)) *
        Real.exp (c * commonSum P h j) + Q ^ 2 * (z : ℝ) ^ E := by
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.1 (hPz hp)).2
  have hp4 : ∀ p ∈ P, (4 : ℝ) < p := fun p hp => by exact_mod_cast hP5 p hp
  set P' := P.filter (fun p => h ≡ j [MOD p])
  -- nonnegative weights that agree with the stated ones on `P`
  set x : ℕ → ℝ := fun p => if p ∈ P then 1 / ((p : ℝ) - 2) else 0 with hx
  set y : ℕ → ℝ := fun p => if p ∈ P then 1 / ((p : ℝ) - 1) else 0 with hy
  have hx0 : ∀ p, 0 ≤ x p := fun p => by
    simp only [hx]; split_ifs with hp
    · have := hp4 p hp; exact one_div_nonneg.2 (by linarith)
    · exact le_rfl
  have hy0 : ∀ p, 0 ≤ y p := fun p => by
    simp only [hy]; split_ifs with hp
    · have := hp4 p hp; exact one_div_nonneg.2 (by linarith)
    · exact le_rfl
  have hxP : ∀ S ⊆ P, ∏ p ∈ S, 1 / ((p : ℝ) - 2) = ∏ p ∈ S, x p := fun S hS =>
    prod_congr rfl fun p hp => by simp only [hx]; rw [ite_eq_left (hS hp)]
  have hyP : ∀ S ⊆ P, ∏ p ∈ S, 1 / ((p : ℝ) - 1) = ∏ p ∈ S, y p := fun S hS =>
    prod_congr rfl fun p hp => by simp only [hy]; rw [ite_eq_left (hS hp)]
  have hxA : ∑ p ∈ P, x p ≤ A := by
    refine le_trans (le_of_eq (sum_congr rfl fun p hp => ?_)) hPA
    simp only [hx]; rw [ite_eq_left hp]
  have hyS : ∑ p ∈ P', y p ≤ 2 * commonSum P h j := by
    unfold commonSum
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpP := (mem_filter.1 hp).1
    have h4 := hp4 p hpP
    simp only [hy]
    rw [ite_eq_left hpP, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  set V := Real.exp (-(2 * ∑ p ∈ P, 1 / (p : ℝ)) + commonSum P h j)
  have hσ : 0 ≤ commonSum P h j := sum_nonneg fun p _ => by positivity
  rw [success_pair_sum]
  calc _ ≤ ∑ q ∈ goodSets P t Q ×ˢ goodSets P t Q, ((if q.1 ∩ q.2 ⊆ P' then
        (1 + η) * (X * V) * (((∏ p ∈ q.1 ∩ q.2, y p) * ∏ p ∈ q.1 \ q.2, x p) *
          ∏ p ∈ q.2 \ q.1, x p) else 0) + (z : ℝ) ^ E) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨h1, h2⟩ := mem_product.1 hq
        have hB := (mem_powersetCard.1 (mem_filter.1 h1).1).1
        have hB' := (mem_powersetCard.1 (mem_filter.1 h2).1).1
        refine (pair_count_le hE hη hz hPz hP5 hNX h j hB hB').trans ?_
        rw [hyP _ (inter_subset_left.trans hB), hxP _ (sdiff_subset.trans hB),
          hxP _ (sdiff_subset.trans hB')]
        split_ifs
        · exact le_of_eq (by ring)
        · positivity
    _ = (1 + η) * (X * V) * (∑ q ∈ (goodSets P t Q ×ˢ goodSets P t Q).filter
          (fun q => q.1 ∩ q.2 ⊆ P'), ((∏ p ∈ q.1 ∩ q.2, y p) * ∏ p ∈ q.1 \ q.2, x p) *
          ∏ p ∈ q.2 \ q.1, x p) + (goodSets P t Q).card ^ 2 * (z : ℝ) ^ E := by
        rw [sum_add_distrib, ← sum_filter, ← mul_sum, sum_const, card_product, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (1 + η) * (X * V) * ((A ^ t / t.factorial) ^ 2 *
          Real.exp ((∑ p ∈ P', y p) * (t / A) ^ 2)) + Q ^ 2 * (z : ℝ) ^ E := by
        have h1 := goodSets_card_le hP t hQ
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by gcongr)
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => ?_)
          ((pair_sum_le P P' t hx0 hy0).trans (intersection_sum_le P P' t hx0 hy0 hA hxA))
        · exact filter_subset_filter _ (product_subset_product (filter_subset _ _)
            (filter_subset _ _))
        · exact mul_nonneg (mul_nonneg (prod_nonneg fun p _ => hy0 p)
            (prod_nonneg fun p _ => hx0 p)) (prod_nonneg fun p _ => hx0 p)
    _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        have h1 : V * Real.exp ((∑ p ∈ P', y p) * (t / A) ^ 2) ≤
            Real.exp (-(2 * ∑ p ∈ P, 1 / (p : ℝ))) * Real.exp (c * commonSum P h j) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.2
          have h2 : (∑ p ∈ P', y p) * (t / A) ^ 2 ≤ 2 * commonSum P h j * (t / A) ^ 2 := by gcongr
          have h3 := mul_le_mul_of_nonneg_right hc hσ
          linarith
        calc _ = (1 + η) * (X * (A ^ t / t.factorial) ^ 2) *
              (V * Real.exp ((∑ p ∈ P', y p) * (t / A) ^ 2)) := by ring
          _ ≤ (1 + η) * (X * (A ^ t / t.factorial) ^ 2) *
              (Real.exp (-(2 * ∑ p ∈ P, 1 / (p : ℝ))) * Real.exp (c * commonSum P h j)) := by
              gcongr
          _ = _ := by ring

/-- The off-diagonal second moment. -/
theorem off_diagonal_le (hE : SharpBound η E) (hη : 0 ≤ η) (hz : 2 ≤ z)
    (hPz : P ⊆ Nat.primesLE z) (hP5 : ∀ p ∈ P, 2 * 2 < p) (hNX : N ≤ X) (hQ : 0 ≤ Q) {A c : ℝ}
    (hA : 0 < A) (hPA : ∑ p ∈ P, 1 / ((p : ℝ) - 2) ≤ A) (hc : 1 + 2 * (t / A) ^ 2 ≤ c) {P₀ : ℕ}
    (hP₀ : 1 ≤ P₀) (hPP : ∀ p ∈ P, P₀ < p) :
    ∑ q ∈ ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun q => q.1 ≠ q.2), ∑ n ∈ Ioc N X,
      success P t Q q.1 n * success P t Q q.2 n ≤
    (N : ℝ) ^ 2 * ((1 + η) * (X * (Real.exp (-(2 * ∑ p ∈ P, 1 / (p : ℝ))) *
      (A ^ t / t.factorial) ^ 2)) * Real.exp (c * Real.exp c / P₀) + Q ^ 2 * (z : ℝ) ^ E) := by
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.1 (hPz hp)).2
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  refine (sum_le_sum fun q _ => pair_moment_le hE hη hz hPz hP5 hNX hQ hA hPA hc q.1 q.2).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_add]
  refine add_le_add ?_ ?_
  · have h1 := pair_average_le hP hP₀ hPP hc0 N
    calc _ ≤ (1 + η) * (X * (Real.exp (-(2 * ∑ p ∈ P, 1 / (p : ℝ))) * (A ^ t / t.factorial) ^ 2)) *
          ((N : ℝ) ^ 2 * Real.exp (c * Real.exp c / P₀)) := by gcongr
      _ = _ := by ring
  · have h1 : ((((Icc 1 N) ×ˢ (Icc 1 N)).filter fun q => q.1 ≠ q.2).card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have := card_filter_le ((Icc 1 N) ×ˢ (Icc 1 N)) fun q => q.1 ≠ q.2
      rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at this
      rw [sq]; exact_mod_cast this
    gcongr

/-- The Cauchy–Schwarz step: a lower bound `m` for the first moment and an upper bound `M` for the
off-diagonal second moment give many `n` with a successful shift. -/
theorem success_card_ge {m M : ℝ} (hm0 : 0 ≤ m) {G : Finset ℕ} (hGs : G ⊆ Ioc N X)
    (hGm : ∀ n ∈ Ioc N X, ∀ h ∈ Icc 1 N, hits P h n ∈ goodSets P t Q → n ∈ G)
    (hm : m ≤ ∑ n ∈ Ioc N X, ∑ h ∈ Icc 1 N, success P t Q h n)
    (hM : ∑ q ∈ ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun q => q.1 ≠ q.2), ∑ n ∈ Ioc N X,
      success P t Q q.1 n * success P t Q q.2 n ≤ M) :
    m ^ 2 ≤ (G.card : ℝ) * (m + M) := by
  set S : ℕ → ℝ := fun n => ∑ h ∈ Icc 1 N, success P t Q h n with hS
  set M₁ := ∑ n ∈ Ioc N X, S n
  have hs0 : ∀ h n, 0 ≤ success P t Q h n := fun h n => by unfold success; split_ifs <;> norm_num
  have hG : M₁ = ∑ n ∈ G, S n := by
    refine (sum_subset hGs fun n hn hnG => sum_eq_zero fun h hh => ?_).symm
    unfold success
    exact ite_eq_right fun h1 => hnG (hGm n hn h hh h1)
  have hsq : ∑ n ∈ Ioc N X, S n ^ 2 ≤ M₁ + M := by
    have e : ∀ n, S n ^ 2 = S n + ∑ q ∈ ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun q => q.1 ≠ q.2),
        success P t Q q.1 n * success P t Q q.2 n := by
      intro n
      rw [sq, hS, sum_mul_sum, ← sum_product', ← sum_filter_add_sum_filter_not _ (fun q => q.1 = q.2)]
      congr 1
      rw [← diag_eq_filter, sum_diag]
      refine sum_congr rfl fun h _ => ?_
      unfold success; split_ifs <;> norm_num
    simp_rw [e]
    rw [sum_add_distrib, sum_comm (s := Ioc N X) (t := filter _ _)]
    exact add_le_add le_rfl hM
  have hCS : M₁ ^ 2 ≤ G.card * (M₁ + M) := by
    rw [hG]
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    rw [← hG]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hsq) (Nat.cast_nonneg _)
    exact sum_le_sum_of_subset_of_nonneg hGs fun _ _ _ => sq_nonneg _
  have hM0 : 0 ≤ M := le_trans (sum_nonneg fun q _ => sum_nonneg fun n _ =>
    mul_nonneg (hs0 _ _) (hs0 _ _)) hM
  rcases hm0.eq_or_lt with h0 | h0
  · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    positivity
  have hM1 : 0 < M₁ := h0.trans_le hm
  have h1 : m ^ 2 * (M₁ + M) ≤ M₁ ^ 2 * (m + M) := by
    have h2 : m ^ 2 ≤ M₁ ^ 2 := by gcongr
    have h3 : m * M₁ * m ≤ m * M₁ * M₁ := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right h2 hM0]
  have h4 : 0 < M₁ + M := by linarith
  refine le_of_mul_le_mul_right (h1.trans ?_) h4
  calc M₁ ^ 2 * (m + M) ≤ (G.card * (M₁ + M)) * (m + M) := by gcongr
    _ = _ := by ring

end

end ErdosBarrierHeights
