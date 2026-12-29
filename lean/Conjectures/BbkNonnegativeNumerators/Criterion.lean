import Conjectures.BbkNonnegativeNumerators.Reciprocity
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The splitting criterion

The combinatorial part of Proposition 3: from periodic integer functions `g_d` whose sum is the
periodic part of the coefficients of `P a b`, the coefficients of `(1 - q^3) P a b` up to the middle
degree `N = (a-1)(b-1)`, and a lower bound for the last three of them, one obtains a splitting.
-/

namespace BbkNonnegativeNumerators

open Finset PowerSeries

/-- The coefficient `y(m) = p_m - p_{m-3}` of `(1 - q^3) P_{a,b}`. -/
noncomputable def y (a b m : ℕ) : ℤ := coeff m ((1 - X ^ 3) * P a b)

theorem y_eq (a b m : ℕ) :
    y a b m = coeff m (P a b) - if 3 ≤ m then coeff (m - 3) (P a b) else 0 := by
  rw [y, sub_mul, one_mul, map_sub, coeff_X_pow_mul']

/-- A sequence that is nondecreasing in steps of `d` (with value `0` before the start) and finally
has period `d` is a polynomial with nonnegative coefficients divided by `1 - q^d`. -/
theorem exists_poly_mul_geom {d : ℕ} (hd : d ≠ 0) (u : ℕ → ℤ) (K : ℕ)
    (h1 : ∀ m, 0 ≤ u m - if d ≤ m then u (m - d) else 0)
    (h2 : ∀ m, K ≤ m → u m - (if d ≤ m then u (m - d) else 0) = 0) :
    ∃ w : Polynomial ℤ, (∀ i, 0 ≤ w.coeff i) ∧ PowerSeries.mk u = (w : ℤ⟦X⟧) * geom d := by
  have hc : ∀ m, coeff m ((1 - X ^ d) * PowerSeries.mk u) =
      u m - if d ≤ m then u (m - d) else 0 := by
    intro m
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk]
    simp only [coeff_mk]
  refine ⟨trunc K ((1 - X ^ d) * PowerSeries.mk u), fun i => ?_, ?_⟩
  · rw [coeff_trunc]
    split_ifs
    · rw [hc]; exact h1 i
    · exact le_rfl
  · have ht : ((trunc K ((1 - X ^ d) * PowerSeries.mk u) : Polynomial ℤ) : ℤ⟦X⟧) =
        (1 - X ^ d) * PowerSeries.mk u := by
      ext m
      rw [Polynomial.coeff_coe, coeff_trunc]
      split_ifs with h
      · rfl
      · rw [hc, h2 m (by omega)]
    rw [ht, mul_right_comm, one_sub_mul_geom hd, one_mul]

theorem degree_difference {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : 2 ≤ (a - 1) * (b - 1)) :
    2 * ((a - 1) * (b - 1)) - 3 + ∑ d ∈ Delta a, d =
      ∑ j ∈ Ico 1 a, (2 * b + 1 + 2 * j) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h1 : ∀ a : ℕ, ∑ j ∈ Icc 1 a, (2 * j + 1) = a * a + 2 * a := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => rw [sum_Icc_succ_top (by omega), ih]; ring
  have h2 : ∀ a : ℕ, ∑ j ∈ Ico 1 (a + 1), (2 * (b + 1) + 1 + 2 * j) =
      2 * (a * b) + a * a + 4 * a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => rw [sum_Ico_succ_top (by omega), ih]; ring
  rw [Delta, sum_image double_injective.injOn, h1, h2]
  simp only [Nat.add_sub_cancel] at hN ⊢
  have : (a + 1) * (a + 1) + 2 * (a + 1) = a * a + 4 * a + 3 := by ring
  omega

/-- The splitting criterion for given periodic functions. -/
theorem split_of_periodic {a b N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hD : N = (a - 1) * (b - 1))
    (hb : 1 ≤ b) {v : Polynomial ℤ} {r : ℕ → Polynomial ℤ}
    (hr : ∀ d ∈ Delta a, (r d).degree < d)
    (hv : numer a b = v * denom a + ∑ d ∈ Delta a, r d * denomErase a d)
    (g : ℕ → ℤ → ℤ) (hg : ∀ d ∈ Delta a, ∀ m, g d (m + d) = g d m)
    (hs : ∀ m : ℤ, ∑ d ∈ Delta a, g d m = ∑ d ∈ Delta a, per d (r d) m)
    (hy : ∀ m ≤ N, 0 ≤ y a b m) (lo : ℕ → ℤ) (hlo : ∀ d ∈ Delta a, ∀ m, lo d ≤ g d m)
    (hc : ∀ t ≤ 2, ∑ d ∈ (Delta a).erase 3, (g d ((N - t : ℕ) : ℤ) - lo d) ≤ y a b (N - t)) :
    Split a (P a b) := by
  subst hD
  set N := (a - 1) * (b - 1) with hNdef
  obtain ⟨hv0, hvr⟩ := polynomial_part ha (degree_difference ha hb hN) hr hv
  have h3 : 3 ∈ Delta a := mem_Delta.2 ⟨by decide, le_rfl, by omega⟩
  have hp : ∀ m : ℕ, coeff m (P a b) = v.coeff m + ∑ d ∈ Delta a, g d m := fun m => by
    rw [hs, coeff_P_eq hr hv]
  set h : ℕ → ℕ → ℤ := fun d m => if N - 2 ≤ m then g d m - lo d else 0 with hh
  -- the periodic sequences of period `d ≥ 5`
  have hper : ∀ d ∈ (Delta a).erase 3, ∃ w : Polynomial ℤ, (∀ i, 0 ≤ w.coeff i) ∧
      PowerSeries.mk (h d) = (w : ℤ⟦X⟧) * geom d := by
    intro d hd
    have hd' := mem_of_mem_erase hd
    have hd3 := (mem_Delta.1 hd').2.1
    have hgd : ∀ m : ℕ, d ≤ m → g d ((m - d : ℕ) : ℤ) = g d m := by
      intro m hm
      rw [← hg d hd', Nat.cast_sub hm, sub_add_cancel]
    refine exists_poly_mul_geom (by omega) _ (N - 2 + d) (fun m => ?_) (fun m hm => ?_)
    · have := hlo d hd' m
      by_cases hm : d ≤ m
      · have := hgd m hm
        simp only [hh, hm, ite_true]
        split_ifs <;> omega
      · simp only [hh, hm, ite_false]
        split_ifs <;> omega
    · have hm : d ≤ m := by omega
      have := hgd m hm
      simp only [hh, hm, ite_true, show N - 2 ≤ m by omega, show N - 2 ≤ m - d by omega]
      omega
  choose! w hw0 hw using hper
  -- the remainder, which is nondecreasing in steps of `3`
  have hstep : ∀ m : ℕ, (coeff m (P a b) - ∑ d ∈ (Delta a).erase 3, h d m) -
      (if 3 ≤ m then coeff (m - 3) (P a b) - ∑ d ∈ (Delta a).erase 3, h d (m - 3) else 0) =
      y a b m - ∑ d ∈ (Delta a).erase 3, (h d m - if 3 ≤ m then h d (m - 3) else 0) := by
    intro m
    rw [y_eq, sum_sub_distrib]
    split_ifs
    · ring
    · simp
  have hbig : ∀ m, N < m →
      y a b m - ∑ d ∈ (Delta a).erase 3, (h d m - if 3 ≤ m then h d (m - 3) else 0) =
        if m ≤ 2 * N then y a b (2 * N - m) else 0 := by
    intro m hm
    have e1 : ∑ d ∈ (Delta a).erase 3, (h d m - if 3 ≤ m then h d (m - 3) else 0) =
        ∑ d ∈ Delta a, (g d m - g d ((m - 3 : ℕ) : ℤ)) := by
      rw [← add_sum_erase _ _ h3]
      have : g 3 m - g 3 ((m - 3 : ℕ) : ℤ) = 0 := by
        rw [← hg 3 h3 ((m - 3 : ℕ) : ℤ), Nat.cast_sub (by omega)]
        simp
      rw [this, zero_add]
      refine sum_congr rfl fun d _ => ?_
      simp only [hh, show 3 ≤ m by omega, show N - 2 ≤ m by omega, show N - 2 ≤ m - 3 by omega,
        ite_true]
      ring
    have e2 : y a b m - ∑ d ∈ Delta a, (g d m - g d ((m - 3 : ℕ) : ℤ)) =
        v.coeff m - v.coeff (m - 3) := by
      rw [y_eq, ite_eq_left (by omega), hp, hp, sum_sub_distrib]
      ring
    rw [e1, e2]
    have hvm : ∀ m, m ≤ 2 * N - 3 → v.coeff m = -coeff (2 * N - 3 - m) (P a b) := fun m hm => by
      rw [hvr m hm, neg_neg]
    split_ifs with hm2
    · rw [y_eq, hvm (m - 3) (by omega)]
      by_cases hm3 : m ≤ 2 * N - 3
      · rw [hvm m hm3, ite_eq_left (by omega), show 2 * N - 3 - (m - 3) = 2 * N - m by omega,
          show 2 * N - m - 3 = 2 * N - 3 - m by omega]
        ring
      · rw [hv0 m (by omega), ite_eq_right (by omega),
          show 2 * N - 3 - (m - 3) = 2 * N - m by omega]
        ring
    · rw [hv0 m (by omega), hv0 (m - 3) (by omega), sub_self]
  obtain ⟨w3, hw30, hw3⟩ := exists_poly_mul_geom (d := 3) (by norm_num)
    (fun m => coeff m (P a b) - ∑ d ∈ (Delta a).erase 3, h d m) (2 * N + 1) (fun m => by
      rw [hstep]
      by_cases hm : N < m
      · rw [hbig m hm]
        split_ifs
        · exact hy _ (by omega)
        · exact le_rfl
      · by_cases hm2 : m < N - 2
        · rw [sum_eq_zero, sub_zero]
          · exact hy m (by omega)
          · intro d _
            simp only [hh, show ¬ N - 2 ≤ m by omega, show ¬ N - 2 ≤ m - 3 by omega, ite_false,
              ite_self, sub_zero]
        · obtain ⟨t, ht, rfl⟩ : ∃ t ≤ 2, m = N - t := ⟨N - m, by omega, by omega⟩
          rw [sub_nonneg]
          refine le_trans (le_of_eq ?_) (hc t ht)
          refine sum_congr rfl fun d _ => ?_
          by_cases h4 : 3 ≤ N - t
          · simp only [hh, show N - 2 ≤ N - t by omega, show ¬ N - 2 ≤ N - t - 3 by omega,
              ite_true, ite_false, ite_self, sub_zero]
          · simp only [hh, show N - 2 ≤ N - t by omega, h4, ite_true, ite_false, sub_zero])
    (fun m hm => by rw [hstep, hbig m (by omega), ite_eq_right (by omega)])
  rw [split_iff_splitOn]
  refine ⟨fun d => if d = 3 then w3 else if d ∈ Delta a then w d else 0, fun d i => ?_, ?_⟩
  · dsimp only
    split_ifs with h5 h6
    · exact hw30 i
    · exact hw0 d (mem_erase.2 ⟨h5, h6⟩) i
    · simp
  · rw [← add_sum_erase _ _ h3]
    simp only [ite_true]
    rw [← hw3]
    have : ∑ d ∈ (Delta a).erase 3,
        (((if d = 3 then w3 else if d ∈ Delta a then w d else 0 : Polynomial ℤ)) : ℤ⟦X⟧) *
          geom d = ∑ d ∈ (Delta a).erase 3, PowerSeries.mk (h d) := by
      refine sum_congr rfl fun d hd => ?_
      rw [ite_eq_right (mem_erase.1 hd).1, ite_eq_left (mem_erase.1 hd).2, hw d hd]
    rw [this]
    ext m
    simp only [map_add, map_sum, coeff_mk]
    ring

end BbkNonnegativeNumerators
