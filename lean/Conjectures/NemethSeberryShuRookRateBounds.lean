import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.Basic

/-! Quantitative scalar bounds for the low-degree rook expansion. -/

open Finset
open scoped BigOperators

namespace NemethSeberryShu

noncomputable section

/-- The coefficient multiplying the degree-`m` rook term in the normalized
permanent of a matrix of size `n`. -/
def rookNormalization (n m : ℕ) : ℝ :=
  (n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)

theorem rookNormalization_nonneg (n m : ℕ) : 0 ≤ rookNormalization n m := by
  unfold rookNormalization
  positivity

private theorem rookNormalization_succ {n m : ℕ} (hm : m < n) :
    rookNormalization n (m + 1) =
      rookNormalization n m * ((n : ℝ) / ((n : ℝ) - (m : ℝ))) := by
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  have hfac : ((n - m).factorial : ℝ) =
      ((n : ℝ) - (m : ℝ)) * ((n - (m + 1)).factorial : ℝ) := by
    conv_lhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul]
    conv_rhs => rw [← Nat.cast_sub hm.le, hsub]
  have hden : 0 < (n : ℝ) - (m : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hm)
  unfold rookNormalization
  rw [hfac, pow_succ]
  field_simp

/-- For degree at most `n / 64`, the factorial weight is close to one
and at most `2 ^ m`. -/
theorem rookNormalization_bounds {n m : ℕ} (hn : 0 < n) (hm : m ≤ n / 64) :
    1 ≤ rookNormalization n m ∧
      rookNormalization n m ≤ (2 : ℝ) ^ m ∧
      rookNormalization n m - 1 ≤ (2 * (m : ℝ) ^ 2 / (n : ℝ)) * (2 : ℝ) ^ m := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  induction m with
  | zero =>
      have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
      simp [rookNormalization, hfac]
  | succ m ih =>
      have hsmall : (m + 1) * 64 ≤ n :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mp hm
      have hhalf : (m : ℝ) * 2 ≤ (n : ℝ) := by
        have : m * 2 ≤ n := by omega
        exact_mod_cast this
      have hm_lt : m < n := by omega
      have hden : 0 < (n : ℝ) - (m : ℝ) :=
        sub_pos.mpr (by exact_mod_cast hm_lt)
      have hmR : 0 ≤ (m : ℝ) := by positivity
      have hfactorLower : 1 ≤ (n : ℝ) / ((n : ℝ) - (m : ℝ)) := by
        apply (le_div_iff₀ hden).mpr
        linarith
      have hfactorUpper : (n : ℝ) / ((n : ℝ) - (m : ℝ)) ≤ 2 := by
        apply (div_le_iff₀ hden).mpr
        linarith
      have hfactorError :
          (n : ℝ) / ((n : ℝ) - (m : ℝ)) - 1 ≤ 2 * (m : ℝ) / (n : ℝ) := by
        have heq :
            (n : ℝ) / ((n : ℝ) - (m : ℝ)) - 1 =
              (m : ℝ) / ((n : ℝ) - (m : ℝ)) := by
          field_simp
          ring
        rw [heq]
        apply (div_le_div_iff₀ hden hnR).mpr
        nlinarith [mul_nonneg hmR (sub_nonneg.mpr hhalf)]
      obtain ⟨hciLower, hciUpper, hciError⟩ := ih (by omega)
      have hciNonneg := rookNormalization_nonneg n m
      rw [rookNormalization_succ hm_lt, pow_succ (2 : ℝ) m]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [one_mul] using mul_le_mul hciLower hfactorLower (by norm_num) hciNonneg
      · exact mul_le_mul hciUpper hfactorUpper (by positivity) (by positivity)
      · rw [Nat.cast_succ]
        calc
          _ = (rookNormalization n m - 1) +
                rookNormalization n m * ((n : ℝ) / ((n : ℝ) - (m : ℝ)) - 1) := by ring
          _ ≤ (2 * (m : ℝ) ^ 2 / (n : ℝ)) * (2 : ℝ) ^ m +
                (2 : ℝ) ^ m * (2 * (m : ℝ) / (n : ℝ)) := by
            apply add_le_add hciError
            exact mul_le_mul hciUpper hfactorError (by linarith) (by positivity)
          _ = ((2 * (m : ℝ) ^ 2 + 2 * (m : ℝ)) / (n : ℝ)) * (2 : ℝ) ^ m := by ring
          _ ≤ ((2 * ((m : ℝ) + 1) ^ 2 * 2) / (n : ℝ)) * (2 : ℝ) ^ m := by
            gcongr
            nlinarith [sq_nonneg (m : ℝ)]
          _ = _ := by ring

/-- Extract one inverse power of the matrix size from a term with
positive defect `d`. -/
theorem rook_defect_term_le {n m d : ℕ}
    (hn : 0 < n) (hm : m ≤ n / 64) (hd : 1 ≤ d) (hdm : d ≤ m) :
    (4 : ℝ) ^ m * ((m : ℝ) / (n : ℝ)) ^ d * (1 / 64 : ℝ) ^ (m - d) ≤
      64 * ((m : ℝ) / (n : ℝ)) * (1 / 16 : ℝ) ^ m := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : (m : ℝ) / (n : ℝ) ≤ 1 / 64 := by
    have h := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mp hm
    have hR : (m : ℝ) * 64 ≤ (n : ℝ) := by exact_mod_cast h
    apply (div_le_iff₀ hnR).mpr
    linarith
  have hpow : ((m : ℝ) / (n : ℝ)) ^ d =
      ((m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) ^ (d - 1) := by
    nth_rw 1 [show d = (d - 1) + 1 by omega]
    rw [pow_succ']
  have hpow' : (1 / 64 : ℝ) ^ (m - 1) = 64 * (1 / 64 : ℝ) ^ m := by
    nth_rw 2 [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
    ring
  calc
    _ = (4 : ℝ) ^ m * (((m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) ^ (d - 1)) *
          (1 / 64 : ℝ) ^ (m - d) := by rw [hpow]
    _ ≤ (4 : ℝ) ^ m * (((m : ℝ) / (n : ℝ)) * (1 / 64 : ℝ) ^ (d - 1)) *
          (1 / 64 : ℝ) ^ (m - d) := by
      gcongr
    _ = ((m : ℝ) / (n : ℝ)) * ((4 : ℝ) ^ m * (1 / 64 : ℝ) ^ (m - 1)) := by
      rw [show m - 1 = (d - 1) + (m - d) by omega, pow_add]
      ring
    _ = _ := by
      rw [hpow', show (1 / 16 : ℝ) = 4 * (1 / 64) by norm_num, mul_pow]
      ring

/-- The bound for a positive defect after including the factorial weight. -/
theorem normalized_rook_defect_term_le {n m d : ℕ}
    (hn : 0 < n) (hm : m ≤ n / 64) (hd : 1 ≤ d) (hdm : d ≤ m) :
    rookNormalization n m *
        ((4 : ℝ) ^ m * ((m : ℝ) / (n : ℝ)) ^ d * (1 / 64 : ℝ) ^ (m - d)) ≤
      64 * (m : ℝ) * (1 / 8 : ℝ) ^ m / (n : ℝ) := by
  calc
    _ ≤ (2 : ℝ) ^ m * (64 * ((m : ℝ) / (n : ℝ)) * (1 / 16 : ℝ) ^ m) :=
      mul_le_mul (rookNormalization_bounds hn hm).2.1 (rook_defect_term_le hn hm hd hdm)
        (by positivity) (by positivity)
    _ = _ := by
      rw [show (1 / 8 : ℝ) = 2 * (1 / 16) by norm_num, mul_pow]
      ring

/-- Weighting a geometrically small term by the error in the factorial
normalization gives a reciprocal-order bound. -/
theorem rookNormalization_error_mul_geometric_le {n m : ℕ}
    (hn : 0 < n) (hm : m ≤ n / 64) :
    (rookNormalization n m - 1) * (1 / 16 : ℝ) ^ m ≤
      2 * (m : ℝ) ^ 2 * (1 / 8 : ℝ) ^ m / (n : ℝ) := by
  calc
    _ ≤ (2 * (m : ℝ) ^ 2 / (n : ℝ)) * (2 : ℝ) ^ m * (1 / 16 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right (rookNormalization_bounds hn hm).2.2 (by positivity)
    _ = _ := by
      rw [show (1 / 8 : ℝ) = 2 * (1 / 16) by norm_num, mul_pow]
      ring

/-- Combine the error for a degree with the error from its factorial
normalization. -/
theorem abs_normalized_rook_error_le {n m : ℕ} (hn : 0 < n) (hm : m ≤ n / 64)
    {a b : ℝ}
    (hdefect : |a - b| ≤ ((m : ℝ) + 1) ^ 2 *
      (64 * ((m : ℝ) / (n : ℝ)) * (1 / 16 : ℝ) ^ m))
    (hlead : |b| ≤ ((m : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ m) :
    |rookNormalization n m * a - b| ≤
      66 * ((m : ℝ) + 1) ^ 4 * (1 / 8 : ℝ) ^ m / (n : ℝ) := by
  obtain ⟨hc₁, hc₂, _⟩ := rookNormalization_bounds hn hm
  have hc : 0 ≤ rookNormalization n m := rookNormalization_nonneg n m
  have hdiff : 0 ≤ rookNormalization n m - 1 := sub_nonneg.mpr hc₁
  have hdefect' : rookNormalization n m * |a - b| ≤
      ((m : ℝ) + 1) ^ 2 * (64 * (m : ℝ) * (1 / 8 : ℝ) ^ m / (n : ℝ)) := by
    refine (mul_le_mul hc₂ hdefect (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [show (1 / 8 : ℝ) = 2 * (1 / 16) by norm_num, mul_pow]
    ring
  have hlead' : (rookNormalization n m - 1) * |b| ≤
      ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) ^ 2 * (1 / 8 : ℝ) ^ m / (n : ℝ)) := by
    calc
      _ ≤ (rookNormalization n m - 1) * (((m : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hlead hdiff
      _ = ((m : ℝ) + 1) ^ 2 * ((rookNormalization n m - 1) * (1 / 16 : ℝ) ^ m) := by
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rookNormalization_error_mul_geometric_le hn hm)
        (by positivity)
  rw [show rookNormalization n m * a - b =
    rookNormalization n m * (a - b) + (rookNormalization n m - 1) * b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hdiff]
  calc
    _ ≤ _ := add_le_add hdefect' hlead'
    _ = (((m : ℝ) + 1) ^ 2 * (64 * (m : ℝ) + 2 * (m : ℝ) ^ 2)) *
          (1 / 8 : ℝ) ^ m / (n : ℝ) := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ((m : ℝ) + 1) ^ 2 * (66 * ((m : ℝ) + 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]
        _ = _ := by ring

/-- A polynomial factor of fixed degree preserves the uniform reciprocal
rate when summing a geometric term over a finite degree range. -/
theorem rook_rate_sum_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n A : ℝ}, 0 ≤ n → 0 ≤ A → ∀ (s : Finset ℕ) (f : ℕ → ℝ),
        (∀ m ∈ s, f m ≤ A * ((m : ℝ) + 1) ^ k * (1 / 8 : ℝ) ^ m / n) →
        (∑ m ∈ s, f m) ≤ A * C / n := by
  let w : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ k * (1 / 8 : ℝ) ^ m
  have hs : Summable w := by
    have h := summable_pow_mul_geometric_of_norm_lt_one k
      (r := (1 / 8 : ℝ)) (by norm_num)
    have h' := ((summable_nat_add_iff 1).mpr h).mul_right (8 : ℝ)
    convert h' using 1
    ext m
    simp only [w, Nat.cast_add, Nat.cast_one, pow_succ (1 / 8 : ℝ)]
    ring
  have hw (m : ℕ) : 0 ≤ w m := by dsimp [w]; positivity
  refine ⟨∑' m, w m, tsum_nonneg hw, ?_⟩
  intro n A hn hA s f h
  calc
    _ ≤ ∑ m ∈ s, (A / n) * w m := by
      apply sum_le_sum
      intro m hm
      refine (h m hm).trans_eq ?_
      dsimp [w]
      ring
    _ = (A / n) * ∑ m ∈ s, w m := (mul_sum _ _ _).symm
    _ ≤ (A / n) * ∑' m, w m :=
      mul_le_mul_of_nonneg_left (hs.sum_le_tsum s (fun m _ => hw m)) (div_nonneg hA hn)
    _ = _ := by ring

/-- The weighted low-degree approximation errors have a uniform reciprocal
bound over any finite set of degrees below the cutoff. -/
theorem normalized_rook_low_error_sum_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (_ : 0 < n) (s : Finset ℕ) (a b : ℕ → ℝ),
      (∀ m ∈ s, m ≤ n / 64) →
      (∀ m ∈ s, |a m - b m| ≤ ((m : ℝ) + 1) ^ 2 *
        (64 * ((m : ℝ) / (n : ℝ)) * (1 / 16 : ℝ) ^ m)) →
      (∀ m ∈ s, |b m| ≤ ((m : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ m) →
      (∑ m ∈ s, |rookNormalization n m * a m - b m|) ≤ C / (n : ℝ) := by
  obtain ⟨C, hC, hsum⟩ := rook_rate_sum_bound 4
  refine ⟨66 * C, by positivity, ?_⟩
  intro n hn s a b hsmall hdefect hlead
  refine hsum (by positivity) (by norm_num) s _ fun m hm => ?_
  exact abs_normalized_rook_error_le hn (hsmall m hm) (hdefect m hm) (hlead m hm)

end

end NemethSeberryShu
