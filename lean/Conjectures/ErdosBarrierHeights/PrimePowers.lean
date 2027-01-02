module

public import Conjectures.ErdosBarrierHeights.MeanBound
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Counting bounds for `Ω`

Integers with many prime factors, and integers with many repeated prime factors.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega

open Classical in
theorem sqfull_rpow_sum (N : ℕ) :
    ∑ s ∈ (Icc 1 N).filter Sqfull, (s : ℝ) ^ (-(7 / 8) : ℝ) ≤ Real.exp (14 * powerTail) := by
  set g : ℕ → ℝ := fun n => if Sqfull n then (n : ℝ) ^ (-(7 / 8) : ℝ) else 0 with hg
  have h := euler_partial_sum (g := g) (A := 1) (fun n => by simp only [hg]; split_ifs <;> positivity)
    (by simp [hg, sqfull_one]) (by
      intro m n hmn
      simp only [hg, sqfull_mul_iff hmn]
      by_cases h1 : Sqfull m <;> by_cases h2 : Sqfull n <;> simp [h1, h2]
      exact Real.mul_rpow (by positivity) (by positivity)) zero_le_one (by
      intro p hp j hj
      have h1 : (1 : ℝ) ≤ (3 / 2) ^ j := one_le_pow₀ (by norm_num)
      have h2 : (0 : ℝ) ≤ ((p ^ j : ℕ) : ℝ) ^ (-(7 / 8) : ℝ) := by positivity
      simp only [hg, sqfull_prime_pow hp]
      rw [ite_eq_left (by omega)]
      nlinarith) N
  have h3 : ∑ p ∈ Nat.primesLE N, g p = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have hp := (Nat.mem_primesLE.1 hp).2
    have h4 := sqfull_prime_pow (j := 1) hp
    simp only [pow_one] at h4
    simp [hg, h4]
  rw [h3, Real.exp_zero, mul_one, mul_one] at h
  rw [sum_filter]
  exact h

theorem cardFactors_sub_le {s t : ℕ} (hs : s ≠ 0) (ht : Squarefree t) (hst : s.Coprime t) :
    Ω (s * t) ≤ ω (s * t) + Ω s := by
  rw [cardFactors_mul hs ht.ne_zero, cardDistinctFactors_mul hst,
    (cardDistinctFactors_eq_cardFactors_iff_squarefree ht.ne_zero).2 ht]
  omega

theorem two_pow_cardFactors_le {s : ℕ} (hs : s ≠ 0) : 2 ^ Ω s ≤ s := by
  rw [cardFactors_apply]
  conv_rhs => rw [← Nat.prod_primeFactorsList hs]
  exact List.pow_length_le_prod _ _ fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le

open Classical in
theorem excess_card_le (N k : ℕ) {P : ℕ → Prop} (hP : ∀ m, P m → ω m + k < Ω m) :
    (((Icc 1 N).filter P).card : ℝ) ≤
      N * ((2 : ℝ) ^ (-(1 / 8) : ℝ)) ^ k * Real.exp (14 * powerTail) := by
  refine (card_le_sqfull_sum P N).trans ?_
  calc _ ≤ ∑ s ∈ (Icc 1 N).filter Sqfull,
        N * ((2 : ℝ) ^ (-(1 / 8) : ℝ)) ^ k * (s : ℝ) ^ (-(7 / 8) : ℝ) := by
        refine sum_le_sum fun s hs => ?_
        simp only [mem_filter, mem_Icc] at hs
        have hs0 : (0 : ℝ) < s := by exact_mod_cast hs.1.1
        by_cases hk : 2 ^ k ≤ s
        · have h1 : ((Icc 1 (N / s)).card : ℝ) ≤ N / s := by
            rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.cast_div_le
          refine (Nat.cast_le.2 (card_filter_le _ _)).trans (h1.trans ?_)
          have h2 : (s : ℝ) ^ (-(1 / 8) : ℝ) ≤ ((2 : ℝ) ^ (-(1 / 8) : ℝ)) ^ k := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hk) (by norm_num)
          have h3 : (N : ℝ) / s = N * (s : ℝ) ^ (-(1 / 8) : ℝ) * (s : ℝ) ^ (-(7 / 8) : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hs0]; norm_num [Real.rpow_neg_one, div_eq_mul_inv]
          rw [h3]
          gcongr
        · refine le_trans (le_of_eq ?_) (show (0 : ℝ) ≤ _ by positivity)
          · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
            rintro t - ⟨h1, h2, h3⟩
            have h4 := cardFactors_sub_le (by omega) h1 h2
            have h6 := hP _ h3
            have h5 := two_pow_cardFactors_le (s := s) (by omega)
            exact hk ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans h5)
    _ ≤ _ := by
        rw [← mul_sum]
        gcongr
        exact sqfull_rpow_sum N

open Classical in
theorem cardFactors_card_le (N h : ℕ) {P : ℕ → Prop} (hP : ∀ m, P m → h < Ω m) :
    (((Icc 1 N).filter P).card : ℝ) ≤
      N * (2 / 3) ^ h * (Real.exp (14 * powerTail) *
        Real.exp (3 / 2 * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹)) := by
  set g : ℕ → ℝ := fun n => if n = 0 then 0 else (3 / 2) ^ Ω n * (n : ℝ)⁻¹ with hg
  have hE := euler_partial_sum (g := g) (A := 1)
    (fun n => by simp only [hg]; split_ifs <;> positivity) (by simp [hg]) (by
      intro m n hmn
      simp only [hg]
      by_cases h1 : m = 0
      · simp [h1]
      by_cases h2 : n = 0
      · simp [h2]
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (mul_ne_zero h1 h2), cardFactors_mul h1 h2,
        pow_add, Nat.cast_mul, mul_inv]
      ring) zero_le_one (by
      intro p hp j hj
      have hp0 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
      simp only [hg]
      rw [ite_eq_right (by omega), cardFactors_apply_prime_pow hp, one_mul, ← Real.rpow_neg_one]
      gcongr
      · exact_mod_cast hp0
      · norm_num) N
  have h3 : ∑ p ∈ Nat.primesLE N, g p = 3 / 2 * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hp := (Nat.mem_primesLE.1 hp).2
    simp [hg, hp.ne_zero, cardFactors_apply_prime hp]
  rw [h3, mul_one] at hE
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  calc _ ≤ ∑ m ∈ Icc 1 N, N * (2 / 3) ^ h * g m := by
        refine sum_le_sum fun m hm => ?_
        rw [mem_Icc] at hm
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1
        have hgm : g m = (3 / 2) ^ Ω m * (m : ℝ)⁻¹ := by simp only [hg]; rw [ite_eq_right (by omega)]
        split_ifs with h1
        · rw [hgm]
          have h2 : (1 : ℝ) ≤ N * (m : ℝ)⁻¹ := by
            rw [← div_eq_mul_inv, one_le_div hm0]; exact_mod_cast hm.2
          have h4 : (1 : ℝ) ≤ (2 / 3) ^ h * (3 / 2) ^ Ω m := by
            calc (1 : ℝ) = (2 / 3) ^ h * (3 / 2) ^ h := by rw [← mul_pow]; norm_num
              _ ≤ _ := by
                have := (hP m h1).le
                gcongr; norm_num
          calc ((1 : ℕ) : ℝ) ≤ (N * (m : ℝ)⁻¹) * ((2 / 3) ^ h * (3 / 2) ^ Ω m) := by
                push_cast; exact one_le_mul_of_one_le_of_one_le h2 h4
            _ = _ := by ring
        · rw [hgm]; positivity
    _ ≤ _ := by rw [← mul_sum]; gcongr

end ErdosBarrierHeights
