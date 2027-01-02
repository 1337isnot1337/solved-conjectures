import Conjectures.GilbreathPrimeWindowSieve.Singular
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From the sieve bound to a fraction of the primes

With `H = (log X)^β`, `β = (k+1)/d`, `d = k - s + 1`, the three terms of the sieve bound,
divided by `π(X) ≫ X / log X`, are all `≪ (log X)^{-s/d} (1 + log log log X)^{k+1}`.
-/

namespace GilbreathPrimeWindowSieve

open Real Filter Asymptotics

/-- Chebyshev lower bound in the form `X / (4 log X) ≤ π(X)` for `X ≥ 100`. -/
theorem pi_lower {X : ℝ} (hX : 100 ≤ X) : X / (4 * Real.log X) ≤ Nat.primeCounting ⌊X⌋₊ := by
  have h := Chebyshev.pi_ge' (show (1 : ℝ) < X by linarith)
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hsq : Real.log (X + 2) ≤ (X + 2) / 5 + 3 := by
    have hpos : 0 < √(X + 2) := Real.sqrt_pos.2 (by linarith)
    have e : Real.log (X + 2) = 2 * Real.log √(X + 2) := by
      rw [Real.log_sqrt (by linarith)]; ring
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ X + 2 by linarith)
    nlinarith [sq_nonneg (√(X + 2) - 5)]
  refine le_trans ?_ h
  rw [div_le_div_iff₀ (by positivity) hlog]
  have : X / 4 ≤ (X - 1) * Real.log 2 - Real.log (X + 2) := by nlinarith
  nlinarith

/-- **Fraction lemma.** Let `k + 1 = s + d` with `d ≥ 1`, `β = (k+1)/d`, `α = s/d`. For constants
`C, P ≥ 0` there are `C', X₁` such that for `X ≥ X₁`, `H = (log X)^β` satisfies `2 ≤ H ≤ X`, and
every `n ≤ C (X/H + √X + X H^{k-s} (log X)^{-(k+1)} (1 + log log 3H)^{k+1} P)` satisfies
`n / π(X) ≤ C' (log X)^{-α} (1 + log log log X)^{k+1}`. -/
theorem fraction_core (k s d : ℕ) (hd : 1 ≤ d) (hksd : k + 1 = s + d) (C P : ℝ) (hC : 0 ≤ C)
    (hP : 0 ≤ P) : ∃ C' X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      2 ≤ Real.log X ^ ((k + 1 : ℝ) / d) ∧ Real.log X ^ ((k + 1 : ℝ) / d) ≤ X ∧
      ∀ n : ℝ, n ≤ C * (X / Real.log X ^ ((k + 1 : ℝ) / d) + √X +
          X * (Real.log X ^ ((k + 1 : ℝ) / d)) ^ (k - s) / Real.log X ^ (k + 1) *
            (1 + Real.log (Real.log (3 * Real.log X ^ ((k + 1 : ℝ) / d)))) ^ (k + 1) * P) →
        n / Nat.primeCounting ⌊X⌋₊ ≤
          C' * Real.log X ^ (-((s : ℝ) / d)) * (1 + Real.log (Real.log (Real.log X))) ^ (k + 1) := by
  set β : ℝ := (k + 1 : ℝ) / d with hβ
  set α : ℝ := (s : ℝ) / d with hα
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ1 : 1 ≤ β := by
    rw [hβ, le_div_iff₀ hd0]
    have : (d : ℝ) ≤ k + 1 := by exact_mod_cast (show d ≤ k + 1 by omega)
    linarith
  have hαβ : 1 - β = -α := by
    rw [hβ, hα]; field_simp
    have : ((k : ℝ) + 1) = s + d := by exact_mod_cast hksd
    linarith
  have hks : ((k - s : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    have : ((k : ℝ) + 1) = s + d := by exact_mod_cast hksd
    linarith
  have hexp : β * ((k - s : ℕ) : ℝ) + 1 - (k + 1 : ℝ) = -α := by
    rw [hks, hβ, hα]; field_simp
    have : ((k : ℝ) + 1) = s + d := by exact_mod_cast hksd
    nlinarith
  -- eventually `(log X)^β ≤ √X`
  obtain ⟨Xa, hXa⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop β (show (0 : ℝ) < 1 / 2 by norm_num)).bound one_pos)
  set c2 : ℝ := 1 + Real.log (1 + β)
  have hc2 : 1 ≤ c2 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + β by linarith); simp only [c2]; linarith
  refine ⟨4 * C * (2 + P * c2 ^ (k + 1)), max Xa (max (exp (exp 3)) 100), ?_⟩
  intro X hX
  have hXa' : Xa ≤ X := le_trans (le_max_left _ _) hX
  have hX100 : 100 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hXe : exp (exp 3) ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX0 : 0 < X := by linarith
  set y := Real.log X with hy
  have hy3 : exp 3 ≤ y := by rw [hy, ← Real.log_exp (exp 3)]; exact Real.log_le_log (by positivity) hXe
  have he3 : (20 : ℝ) ≤ exp 3 := by
    have h2 : exp 3 = exp 1 * exp 1 * exp 1 := by rw [← exp_add, ← exp_add]; norm_num
    have h1 : (2.718 : ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h12 : (2.718 : ℝ) * 2.718 ≤ exp 1 * exp 1 := mul_le_mul h1 h1 (by norm_num) (by linarith)
    have h123 : (2.718 : ℝ) * 2.718 * 2.718 ≤ exp 1 * exp 1 * exp 1 :=
      mul_le_mul h12 h1 (by norm_num) (by positivity)
    rw [h2]; linarith
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hly : 3 ≤ Real.log y := by
    rw [← Real.log_exp 3]; exact Real.log_le_log (by positivity) hy3
  have hlll : 0 ≤ Real.log (Real.log y) := Real.log_nonneg (by linarith)
  set H := y ^ β with hH
  have hHy : y ≤ H := by
    have := Real.rpow_le_rpow_of_exponent_le hy1 hβ1; rwa [Real.rpow_one] at this
  have hHpos : 0 < H := by positivity
  have hHsq : H ≤ √X := by
    have h := hXa X hXa'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul, ← Real.sqrt_eq_rpow] at h
    exact h
  have hsqX : √X ≤ X := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  refine ⟨by linarith, le_trans hHsq hsqX, ?_⟩
  intro n hn
  -- the pieces
  set ll := Real.log (Real.log (3 * H))
  have hll0 : 0 ≤ ll := Real.log_nonneg (by
    rw [← Real.log_exp 1]; apply Real.log_le_log (exp_pos 1)
    have := Real.exp_one_lt_d9; linarith)
  have hll : 1 + ll ≤ c2 * (1 + Real.log (Real.log y)) := by
    have h3H : Real.log (3 * H) = Real.log 3 + β * Real.log y := by
      rw [Real.log_mul (by norm_num) hHpos.ne', hH, Real.log_rpow hy0]
    have hl3 : Real.log 3 ≤ Real.log y := Real.log_le_log (by norm_num) (by linarith)
    have hle : Real.log (3 * H) ≤ (1 + β) * Real.log y := by rw [h3H]; nlinarith
    have hll' : ll ≤ Real.log (1 + β) + Real.log (Real.log y) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      apply Real.log_le_log _ hle
      rw [h3H]; have : 0 < Real.log 3 := Real.log_pos (by norm_num); nlinarith
    have hl1β : 0 ≤ Real.log (1 + β) := Real.log_nonneg (by linarith)
    simp only [c2]; nlinarith
  set Q := (1 + ll) ^ (k + 1)
  set L3 := (1 + Real.log (Real.log y)) ^ (k + 1)
  have hL3 : 1 ≤ L3 := one_le_pow₀ (by linarith)
  have hQ : Q ≤ c2 ^ (k + 1) * L3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hll _
  have hQ0 : 0 ≤ Q := by positivity
  have hyα : 0 < y ^ (-α) := by positivity
  -- `y / H = y^{-α}`
  have e1 : y / H = y ^ (-α) := by
    rw [hH, ← hαβ, Real.rpow_sub hy0, Real.rpow_one]
  -- main term identity
  have e3 : X * H ^ (k - s) / y ^ (k + 1) * Q * P * (4 * y / X) = 4 * P * Q * y ^ (-α) := by
    have hpow : H ^ (k - s) * y / y ^ (k + 1) = y ^ (-α) := by
      rw [hH, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le, ← hexp,
        Real.rpow_sub hy0, Real.rpow_add hy0, Real.rpow_one]
      norm_cast
    rw [← hpow]; field_simp
  have hπ := pi_lower hX100
  have hπpos : 0 < (Nat.primeCounting ⌊X⌋₊ : ℝ) := lt_of_lt_of_le (by positivity) hπ
  have hinv : 1 / (Nat.primeCounting ⌊X⌋₊ : ℝ) ≤ 4 * y / X := by
    rw [div_le_div_iff₀ hπpos hX0]
    rw [div_le_iff₀ (by positivity)] at hπ
    linarith
  set Bd := X / H + √X + X * H ^ (k - s) / y ^ (k + 1) * Q * P
  have hBd0 : 0 ≤ Bd := by
    have : 0 ≤ H ^ (k - s) := by positivity
    positivity
  have hstep : n / Nat.primeCounting ⌊X⌋₊ ≤ C * Bd * (4 * y / X) := by
    rw [div_eq_mul_one_div]
    rcases le_or_gt n 0 with hn0 | hn0
    · have : n * (1 / (Nat.primeCounting ⌊X⌋₊ : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hn0 (by positivity)
      have : 0 ≤ C * Bd * (4 * y / X) := by positivity
      linarith
    · calc n * (1 / (Nat.primeCounting ⌊X⌋₊ : ℝ)) ≤ (C * Bd) * (1 / (Nat.primeCounting ⌊X⌋₊ : ℝ)) :=
            mul_le_mul_of_nonneg_right hn (by positivity)
        _ ≤ C * Bd * (4 * y / X) := mul_le_mul_of_nonneg_left hinv (by positivity)
  have t1 : X / H * (4 * y / X) = 4 * y ^ (-α) := by rw [← e1]; field_simp
  have t2 : √X * (4 * y / X) ≤ 4 * y ^ (-α) := by
    rw [← e1]
    have hsX : √X * √X = X := Real.mul_self_sqrt hX0.le
    have hspos : 0 < √X := Real.sqrt_pos.2 hX0
    have e4 : √X * (4 * y / X) = 4 * y / √X := by
      rw [show √X * (4 * y / X) = 4 * y * √X / X by ring]
      rw [div_eq_div_iff hX0.ne' hspos.ne']
      linear_combination (4 * y) * hsX
    rw [e4]
    rw [show 4 * (y / H) = 4 * y / H by ring]
    exact div_le_div_of_nonneg_left (by positivity) hHpos hHsq
  have hsum : Bd * (4 * y / X) ≤ y ^ (-α) * (4 * (2 + P * c2 ^ (k + 1)) * L3) := by
    have : Bd * (4 * y / X) = X / H * (4 * y / X) + √X * (4 * y / X) +
        X * H ^ (k - s) / y ^ (k + 1) * Q * P * (4 * y / X) := by simp only [Bd]; ring
    rw [this, t1, e3]
    have hPQ : P * Q ≤ P * (c2 ^ (k + 1) * L3) := mul_le_mul_of_nonneg_left hQ hP
    have a1 : y ^ (-α) * 8 ≤ y ^ (-α) * 8 * L3 := by
      have := mul_le_mul_of_nonneg_left hL3 (show 0 ≤ y ^ (-α) * 8 by positivity)
      linarith
    have a2 : 4 * y ^ (-α) * (P * Q) ≤ 4 * y ^ (-α) * (P * (c2 ^ (k + 1) * L3)) :=
      mul_le_mul_of_nonneg_left hPQ (by positivity)
    have e5 : y ^ (-α) * (4 * (2 + P * c2 ^ (k + 1)) * L3) =
        y ^ (-α) * 8 * L3 + 4 * y ^ (-α) * (P * (c2 ^ (k + 1) * L3)) := by ring
    have e6 : 4 * y ^ (-α) + 4 * y ^ (-α) + 4 * P * Q * y ^ (-α) =
        y ^ (-α) * 8 + 4 * y ^ (-α) * (P * Q) := by ring
    rw [e5]
    linarith
  calc n / Nat.primeCounting ⌊X⌋₊ ≤ C * Bd * (4 * y / X) := hstep
    _ = C * (Bd * (4 * y / X)) := by ring
    _ ≤ C * (y ^ (-α) * (4 * (2 + P * c2 ^ (k + 1)) * L3)) := mul_le_mul_of_nonneg_left hsum hC
    _ = 4 * C * (2 + P * c2 ^ (k + 1)) * y ^ (-α) * L3 := by ring

end GilbreathPrimeWindowSieve
