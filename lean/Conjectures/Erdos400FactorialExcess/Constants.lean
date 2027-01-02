import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Erdős #400: the numerical constants

* `general.md`, Section 4: `C₀ = 3/log 12`, `ω = 2 C₀ log 2 - 1 ∈ (0,1)`,
  `(1+ω)/(2 log 2) = (2-ω)/log 3 = C₀`, `(p-1)/(2 log p) ≥ 2/log 5 > C₀` for `p ≥ 5`, and the
  "all targets" identity.
* `two-factors/README.md`, (2) and `two-factors/entropy.md`, (E1): the per-position scores
  `a_p` satisfy `a_p ≥ τ_p = log₂ p/(p-1)`, strictly for odd `p`, and `a_p ≥ 0.48`.
* The exact decimal arithmetic of the certificate (`entropy.md`, `compression.md`,
  `transfer.md`) that does not involve the interval computations themselves.
-/

namespace Erdos400FactorialExcess

open Real

/-- `n log a < k log b` from the integer inequality `a^n < b^k`. -/
theorem mul_log_lt_of_pow_lt {a b n k : ℕ} (ha : 0 < a) (h : a ^ n < b ^ k) :
    (n : ℝ) * Real.log a < k * Real.log b := by
  rw [← Real.log_pow, ← Real.log_pow]
  apply Real.log_lt_log (by positivity)
  exact_mod_cast h

theorem mul_log_le_of_pow_le {a b n k : ℕ} (ha : 0 < a) (h : a ^ n ≤ b ^ k) :
    (n : ℝ) * Real.log a ≤ k * Real.log b := by
  rw [← Real.log_pow, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast h

/-! ### `general.md`, Section 4 -/

/-- `C₀ = 3 / log 12`. -/
noncomputable def C0 : ℝ := 3 / Real.log 12

/-- The probability `ω = 2 C₀ log 2 - 1` of choosing `d = 2`. -/
noncomputable def ω : ℝ := 2 * C0 * Real.log 2 - 1

theorem log_twelve : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]; push_cast; ring

theorem C0_pos : 0 < C0 := div_pos (by norm_num) (Real.log_pos (by norm_num))

/-- **The balancing identities** `(1+ω)/(2 log 2) = (2-ω)/log 3 = C₀`. -/
theorem balance : (1 + ω) / (2 * Real.log 2) = C0 ∧ (2 - ω) / Real.log 3 = C0 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := log_twelve
  have hC : C0 * Real.log 12 = 3 := by
    rw [C0]; field_simp
  constructor
  · rw [ω, div_eq_iff (by positivity)]; ring
  · rw [ω, div_eq_iff h3.ne']
    rw [h12] at hC
    linarith

/-- Both probabilities are bounded away from zero: `0 < ω < 1`. -/
theorem ω_mem : 0 < ω ∧ ω < 1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := log_twelve
  have hpos : 0 < Real.log 12 := by rw [h12]; positivity
  -- `12 < 2^6 < 12^2`
  have a1 : (1 : ℝ) * Real.log 12 < 6 * Real.log 2 := by
    exact_mod_cast mul_log_lt_of_pow_lt (a := 12) (b := 2) (n := 1) (k := 6) (by norm_num)
      (by norm_num)
  have a2 : (6 : ℝ) * Real.log 2 < 2 * Real.log 12 := by
    exact_mod_cast mul_log_lt_of_pow_lt (a := 2) (b := 12) (n := 6) (k := 2) (by norm_num)
      (by norm_num)
  have e : ω = (6 * Real.log 2 - Real.log 12) / Real.log 12 := by
    rw [ω, C0]; field_simp; ring
  rw [e]
  constructor
  · apply div_pos _ hpos; linarith
  · rw [div_lt_one hpos]; linarith

/-- `2 / log 5 > C₀`, since `5^3 < 12^2`. -/
theorem C0_lt_two_div_log_five : C0 < 2 / Real.log 5 := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have : (3 : ℝ) * Real.log 5 < 2 * Real.log 12 := by
    exact_mod_cast mul_log_lt_of_pow_lt (a := 5) (b := 12) (n := 3) (k := 2) (by norm_num)
      (by norm_num)
  rw [C0, div_lt_div_iff₀ h12 h5]
  linarith

theorem five_pow_ge (p : ℕ) (hp : 5 ≤ p) : p ^ 4 ≤ 5 ^ (p - 1) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have h1 : (p + 1) ^ 4 * 5 ^ 4 ≤ (6 * p) ^ 4 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 4
    have h2 : (6 * p) ^ 4 = 6 ^ 4 * p ^ 4 := mul_pow 6 p 4
    have h3 : (6 : ℕ) ^ 4 ≤ 5 * 5 ^ 4 := by norm_num
    have e : p + 1 - 1 = (p - 1) + 1 := by omega
    rw [e, pow_succ]
    have : (p + 1) ^ 4 * 5 ^ 4 ≤ 5 ^ (p - 1) * 5 * 5 ^ 4 := by
      calc (p + 1) ^ 4 * 5 ^ 4 ≤ 6 ^ 4 * p ^ 4 := h2 ▸ h1
        _ ≤ 5 * 5 ^ 4 * 5 ^ (p - 1) := Nat.mul_le_mul h3 ih
        _ = 5 ^ (p - 1) * 5 * 5 ^ 4 := by ring
    exact Nat.le_of_mul_le_mul_right this (by norm_num)

/-- **Other fixed primes** (`general.md`, Section 4): `(p-1)/(2 log p) ≥ 2/log 5` for every
integer `p ≥ 5`, hence `(p - 1)/(2 log p) > C₀`. -/
theorem two_div_log_five_le (p : ℕ) (hp : 5 ≤ p) :
    2 / Real.log 5 ≤ ((p : ℝ) - 1) / (2 * Real.log p) ∧ C0 < ((p : ℝ) - 1) / (2 * Real.log p) := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hpl : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have := mul_log_le_of_pow_le (a := p) (b := 5) (n := 4) (k := p - 1) (by omega)
    (five_pow_ge p hp)
  have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hc] at this
  have h1 : 2 / Real.log 5 ≤ ((p : ℝ) - 1) / (2 * Real.log p) := by
    rw [div_le_div_iff₀ h5 (by positivity)]
    push_cast at this
    linarith
  exact ⟨h1, lt_of_lt_of_le C0_lt_two_div_log_five h1⟩

/-- **The "all targets" identity** (`general.md`, Section 4). -/
theorem all_targets_identity (lam h : ℝ) (hh : h ≠ 0) :
    lam + (1 - lam) * (h + 1) / (2 * h) - 1 / h = (1 - 1 / h) * (1 + lam) / 2 := by
  field_simp; ring

/-- The unchosen prime's per-position mean `1/2 + (1/2 - s)/h + s/h = 1/2 + 1/(2h)`: the
dependence on `s` cancels (`general.md`, Section 4). -/
theorem unchosen_mean (h s : ℝ) (hh : h ≠ 0) :
    (1 / 2 + (1 / 2 - s) / h) + s / h = 1 / 2 + 1 / (2 * h) := by
  field_simp; ring

/-! ### `two-factors`: the per-position scores -/

/-- The interior carry probabilities `r` of `entropy.md` and their means. -/
theorem mu_three : ((0.7140 : ℝ) + 0.8714) / 2 = 0.7927 := by norm_num

theorem mu_five : ((0.2720 : ℝ) + 0.5010 + 0.6960 + 0.8550) / 4 = 0.5810 := by norm_num

/-- The fixed point of the averaged carry recursion `v ↦ (∑ r_j + v)/p` is
`μ = ∑ r_j/(p-1)` (`entropy.md`). -/
theorem carry_fixed_point (S p : ℝ) (hp : p ≠ 1) (hp0 : p ≠ 0) :
    (S + S / (p - 1)) / p = S / (p - 1) := by
  have : p - 1 ≠ 0 := sub_ne_zero.2 hp
  field_simp; ring

/-- `τ_p = log₂ p / (p - 1)`. -/
noncomputable def τ (p : ℕ) : ℝ := Real.logb 2 p / ((p : ℝ) - 1)

/-- The per-position scores (2) of `two-factors/README.md`. -/
noncomputable def score (p : ℕ) : ℝ :=
  if p = 2 then 1 else if p = 3 then 0.7927 else if p = 5 then 0.5810 else (1 - 1 / (p : ℝ) ^ 2) / 2

/-- (E1) at 3: `0.7927 > log₂ 3 / 2`, from `3^10000 < 2^15854`. -/
theorem E1_three : τ 3 < 0.7927 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := mul_log_lt_of_pow_lt (a := 3) (b := 2) (n := 10000) (k := 15854) (by norm_num)
    (by decide +kernel)
  rw [τ, Real.logb, div_div, div_lt_iff₀ (by norm_num; positivity)]
  push_cast at this ⊢
  nlinarith

/-- (E1) at 5: `0.5810 > log₂ 5 / 4`, from `5^1000 < 2^2324`. -/
theorem E1_five : τ 5 < 0.5810 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := mul_log_lt_of_pow_lt (a := 5) (b := 2) (n := 1000) (k := 2324) (by norm_num)
    (by decide +kernel)
  rw [τ, Real.logb, div_div, div_lt_iff₀ (by norm_num; positivity)]
  push_cast at this ⊢
  nlinarith

theorem pow25_lt (p : ℕ) (hp : 7 ≤ p) : p ^ 25 < 2 ^ (12 * (p - 1)) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have h1 : (p + 1) ^ 25 * 7 ^ 25 ≤ 8 ^ 25 * p ^ 25 := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left (by omega) 25
    have h3 : (8 : ℕ) ^ 25 < 2 ^ 12 * 7 ^ 25 := by norm_num
    have e : 12 * (p + 1 - 1) = 12 * (p - 1) + 12 := by omega
    rw [e, pow_add]
    have hp0 : 0 < p ^ 25 := by positivity
    have : (p + 1) ^ 25 * 7 ^ 25 < 2 ^ (12 * (p - 1)) * 2 ^ 12 * 7 ^ 25 := by
      calc (p + 1) ^ 25 * 7 ^ 25 ≤ 8 ^ 25 * p ^ 25 := h1
        _ < 2 ^ 12 * 7 ^ 25 * p ^ 25 := Nat.mul_lt_mul_of_pos_right h3 hp0
        _ ≤ 2 ^ 12 * 7 ^ 25 * 2 ^ (12 * (p - 1)) := Nat.mul_le_mul_left _ ih.le
        _ = 2 ^ (12 * (p - 1)) * 2 ^ 12 * 7 ^ 25 := by ring
    exact Nat.lt_of_mul_lt_mul_right this

/-- For `p ≥ 7`, `τ_p < 0.48 ≤ (1 - p^{-2})/2`. -/
theorem tau_lt_of_ge_seven (p : ℕ) (hp : 7 ≤ p) : τ p < 0.48 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := mul_log_lt_of_pow_lt (a := p) (b := 2) (n := 25) (k := 12 * (p - 1)) (by omega)
    (pow25_lt p hp)
  have hc : ((12 * (p - 1) : ℕ) : ℝ) = 12 * ((p : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  rw [hc] at this
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (7 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [τ, Real.logb, div_div, div_lt_iff₀ (by positivity)]
  push_cast at this
  nlinarith

theorem half_ge_of_ge_seven (p : ℕ) (hp : 7 ≤ p) : (0.48 : ℝ) < (1 - 1 / (p : ℝ) ^ 2) / 2 := by
  have : (7 : ℝ) ≤ p := by exact_mod_cast hp
  have h49 : (49 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have : 1 / (p : ℝ) ^ 2 ≤ 1 / 49 := one_div_le_one_div_of_le (by norm_num) h49
  linarith

/-- **(2) of `two-factors/README.md`**: every prime has `a_p ≥ τ_p`, strictly for odd primes,
and `a_p ≥ 0.48`. -/
theorem score_spec (p : ℕ) (hp : p.Prime) :
    τ p ≤ score p ∧ (p ≠ 2 → τ p < score p) ∧ (0.48 : ℝ) ≤ score p := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases p2 : p = 2
  · subst p2
    have : τ 2 = 1 := by
      rw [τ, show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]; norm_num
    simp [score, this]; norm_num
  by_cases p3 : p = 3
  · subst p3
    have hs : score 3 = 0.7927 := by simp [score]
    rw [hs]; exact ⟨E1_three.le, fun _ => E1_three, by norm_num⟩
  by_cases p5 : p = 5
  · subst p5
    have hs : score 5 = 0.5810 := by simp [score]
    rw [hs]; exact ⟨E1_five.le, fun _ => E1_five, by norm_num⟩
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    by_contra hlt
    push Not at hlt
    interval_cases p <;> first | omega | exact absurd hp (by decide)
  have hs : score p = (1 - 1 / (p : ℝ) ^ 2) / 2 := by simp [score, p2, p3, p5]
  rw [hs]
  have a := tau_lt_of_ge_seven p hp7
  have b := half_ge_of_ge_seven p hp7
  exact ⟨by linarith, fun _ => by linarith, b.le⟩

/-! ### Decimal arithmetic of the certificate -/

/-- Exponent arithmetic of `compression.md` and `transfer.md`:
`β₃ + β₅ = 0.332 < 0.333 < 1/3`, `1 - 3 · 0.333 > 0` (positive exponent of `h` in (T4)),
the certified coefficients lie below `β₃, β₅`, and the node residual allowance
`c_p + 8·2·5·(2·10⁻⁶) + 10⁻¹⁰ ≤ h_p` in both bases (`entropy.md`). -/
theorem certificate_arithmetic :
    (0.2992 : ℝ) + 0.0328 = 0.332 ∧ (0.332 : ℝ) < 0.333 ∧ (0.333 : ℝ) < 1 / 3 ∧
      0 < (1 - 3 * (0.333 : ℝ)) / 2 ∧ (0.298556 : ℝ) < 0.2992 ∧ (0.032186 : ℝ) < 0.0328 ∧
      (0.298510 : ℝ) + 8 * 2 * 5 * (2 / 10 ^ 6) + 1 / 10 ^ 10 ≤ 0.2988 ∧
      (0.032157 : ℝ) + 8 * 2 * 5 * (2 / 10 ^ 6) + 1 / 10 ^ 10 ≤ 0.0324 ∧
      (0.2988 : ℝ) < 0.2992 ∧ (0.0324 : ℝ) < 0.0328 ∧ (0.33466 : ℝ) > 0.334 := by
  norm_num

/-- The interpolation remainder of `entropy.md`: with `m = 32` nodes,
`E = 16 (π/2)^32/32!` satisfies `E · ∑_{j=0}^{16} 8^j < 10^{-10}`. -/
theorem interpolation_remainder :
    16 * (π / 2) ^ 32 / (Nat.factorial 32 : ℝ) * (∑ j ∈ Finset.range 17, (8 : ℝ) ^ j) <
      1 / 10 ^ 10 := by
  have hpi : π / 2 < 1.575 := by have := Real.pi_lt_d2; linarith
  have hpi0 : 0 ≤ π / 2 := by have := Real.pi_pos; linarith
  have hp : (π / 2) ^ 32 ≤ (1.575 : ℝ) ^ 32 := pow_le_pow_left₀ hpi0 hpi.le 32
  have hf : (0 : ℝ) < (Nat.factorial 32 : ℝ) := by positivity
  have hs : (∑ j ∈ Finset.range 17, (8 : ℝ) ^ j) = 321685687669321 := by
    simp [Finset.sum_range_succ]; norm_num
  rw [hs]
  calc 16 * (π / 2) ^ 32 / (Nat.factorial 32 : ℝ) * 321685687669321
      ≤ 16 * (1.575 : ℝ) ^ 32 / (Nat.factorial 32 : ℝ) * 321685687669321 := by gcongr
    _ < 1 / 10 ^ 10 := by
      norm_num [Nat.factorial]

/-- The Cauchy–Schwarz step of `entropy.md`: if `∑ ℓᵢ² ≤ (2m-1)/m` for `m = 32` numbers, then
`∑ |ℓᵢ| < 8`. -/
theorem cardinal_abs_sum_lt (ℓ : Fin 32 → ℝ) (h : ∑ i, ℓ i ^ 2 ≤ (2 * 32 - 1) / 32) :
    ∑ i, |ℓ i| < 8 := by
  have cs : (∑ i, |ℓ i|) ^ 2 ≤ 32 * ∑ i, ℓ i ^ 2 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 32 => (1 : ℝ))
      (fun i => |ℓ i|)
    simpa [sq_abs] using hsq
  have h0 : 0 ≤ ∑ i, |ℓ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  nlinarith

end Erdos400FactorialExcess
