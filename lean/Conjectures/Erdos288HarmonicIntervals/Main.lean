import Conjectures.Erdos288HarmonicIntervals.Scale
import Conjectures.Erdos288HarmonicIntervals.Asymp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős 288: finitely many disjoint pairs with a slowly growing integer total

Two cited published theorems, a Sander-type bound in the extended range used by the README
(stronger than Sander's theorem as the cited survey states it) and the note's own separation
theorem enter as explicit hypotheses (`BakerHarmanPintz`, `SanderBound`, `SylvesterTheorem`, `SeparationTheorem`).
The deduction of the finiteness theorem from them, including the scale estimate
`log d > (log b)^{4/3}`, is proved here.
-/

namespace Erdos288HarmonicIntervals

open Finset Filter

/-- **Baker–Harman–Pintz (2001)**: for all sufficiently large `x` the interval
`[x - x^{0.525}, x]` contains a prime. -/
def BakerHarmanPintz : Prop :=
  ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∃ p : ℕ, p.Prime ∧ x - x ^ (21 / 40 : ℝ) ≤ p ∧ (p : ℝ) ≤ x

/-- **Sander's bound (1994)**, in the form cited by the written application (with
`λ = 1/2`): there are `s, t, C > 0` such that for all large `k` and all `n` with
`k^{3/2} ≤ n ≤ exp(s (log k)^{3/2} / √(log log k))`, the product
`n (n+1) ⋯ (n+k-1)` has a prime factor at least `C k exp(t (log k)^3 / (log n)^2)`. -/
def SanderBound : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∃ t : ℝ, 0 < t ∧ ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k n : ℕ, k₀ ≤ k →
    (k : ℝ) ^ (3 / 2 : ℝ) ≤ n →
    Real.log n ≤ s * Real.log k ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (Real.log k)) →
    ∃ p : ℕ, p.Prime ∧ (∃ j ∈ Icc n (n + k - 1), p ∣ j) ∧
      C * k * Real.exp (t * Real.log k ^ 3 / Real.log n ^ 2) ≤ p

/-- The degree `D = ⌊(log log b)^σ⌋` of the separation theorem. -/
noncomputable def sepDegree (σ : ℝ) (b : ℕ) : ℕ := ⌊Real.log (Real.log b) ^ σ⌋₊

/-- **The separation theorem of the written note** (proof.md, Theorem).  For
`6/7 < θ < 1` and `1 - θ < σ < 1/7`, for all sufficiently large `b`, all `1 ≤ a ≤ b` and
all integers `1 ≤ m ≤ (log b) exp(-(log log b)^θ)`, one has
`|H_b - H_{a-1} - m| > b^{-2D}` with `D = ⌊(log log b)^σ⌋`.  This is the note's own
claim; it is not formalized and enters only as a hypothesis. -/
def SeparationTheorem : Prop :=
  ∀ θ σ : ℝ, 6 / 7 < θ → θ < 1 → 1 - θ < σ → σ < 1 / 7 →
    ∃ b₀ : ℕ, ∀ b a m : ℕ, b₀ ≤ b → 1 ≤ a → a ≤ b → 1 ≤ m →
      (m : ℝ) ≤ Real.log b * Real.exp (-(Real.log (Real.log b) ^ θ)) →
      ((b : ℝ) ^ (2 * sepDegree σ b))⁻¹ <
        |((harmonic b : ℚ) : ℝ) - ((harmonic (a - 1) : ℚ) : ℝ) - m|

section steps

variable {a b c d : ℕ} {m : ℤ}

/-- Baker–Harman–Pintz forces the upper interval to be short: `d - c + 1 ≤ d^{0.525}`. -/
theorem upper_short (hSyl : SylvesterTheorem) {x₀ : ℝ}
    (hx₀ : ∀ x : ℝ, x₀ ≤ x → ∃ p : ℕ, p.Prime ∧ x - x ^ (21 / 40 : ℝ) ≤ p ∧ (p : ℝ) ≤ x)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hm : recipSum a b + recipSum c d = m) (hd : x₀ ≤ d) :
    ((d - c + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ (21 / 40 : ℝ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp, h1, h2⟩ := hx₀ d hd
  have hpd : p ≤ d := by exact_mod_cast h2
  have hpc : c ≤ p := by
    have : (d : ℝ) - ((d - c + 1 : ℕ) : ℝ) < p := by linarith
    have h3 : d < p + (d - c + 1) := by
      have : (d : ℝ) < (p : ℝ) + ((d - c + 1 : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    omega
  exact no_prime_in_upper hSyl ha hab hbc hcd hm p (by simp only [mem_Icc]; omega) hp

/-- If the upper sum is at most `1/19`, then `a ≤ ⌊b/2⌋ + 1`. -/
theorem lower_start_le (ha : 1 ≤ a) (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (hm : recipSum a b + recipSum c d = n) (hU : (recipSum c d : ℝ) ≤ 1 / 19) :
    a ≤ b / 2 + 1 := by
  by_contra h
  push Not at h
  have hL := recipSum_le_log (a := a) (by omega) (b - (a - 1))
  rw [show a - 1 + (b - (a - 1)) = b by omega] at hL
  have hmR : (recipSum a b : ℝ) + (recipSum c d : ℝ) = n := by exact_mod_cast hm
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha1 : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - 1 by omega)
  have hb2 : (b : ℝ) ≤ 2 * ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (show b ≤ 2 * (a - 1) by omega)
  have hlog : Real.log b ≤ Real.log 2 + Real.log ((a - 1 : ℕ) : ℝ) := by
    rw [← Real.log_mul (by norm_num) ha1.ne']
    exact Real.log_le_log (by exact_mod_cast (show 0 < b by omega)) hb2
  have := Real.log_two_lt_d9
  linarith

/-- The prime count gives `b ≤ 17 (d - c + 1) log d`. -/
theorem b_le_length_log (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hm : recipSum a b + recipSum c d = m) (han : a ≤ b / 2 + 1) (hb : 4 ≤ b)
    (hN : ((b / 2 : ℕ) : ℝ) ≤ 4 * #(bertrandPrimes (b / 2)) * Real.log (2 * (b / 2 : ℕ))) :
    (b : ℝ) ≤ 17 * ((d - c + 1 : ℕ) : ℝ) * Real.log d := by
  have h1 := bertrandPrimes_mul_log_le ha hab hbc hcd hm han
  set n := b / 2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog2 : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log ((n + 1 : ℕ) : ℝ) := by
    have e : 2 * Real.log ((n + 1 : ℕ) : ℝ) = Real.log (((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [e]
    apply Real.log_le_log (by positivity)
    push_cast; nlinarith
  have hP : (0 : ℝ) ≤ #(bertrandPrimes n) := by positivity
  have h2 : (n : ℝ) ≤ 8 * ((d - c + 1 : ℕ) : ℝ) * Real.log d := by
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ 4 * #(bertrandPrimes n) by
      positivity)]
  have hbn : (b : ℝ) ≤ 2 * n + 1 := by exact_mod_cast (show b ≤ 2 * n + 1 by omega)
  have hk1 : (1 : ℝ) ≤ ((d - c + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d - c + 1 by omega)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  have hlogd : 1 ≤ Real.log d := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  nlinarith

/-- **Scale estimate.** Under the numerical conditions supplied by the asymptotic lemmas,
`log d > (log b)^{4/3}`. -/
theorem log_upper_end_large (hSyl : SylvesterTheorem) {x₀ : ℝ}
    (hx₀ : ∀ x : ℝ, x₀ ≤ x → ∃ p : ℕ, p.Prime ∧ x - x ^ (21 / 40 : ℝ) ≤ p ∧ (p : ℝ) ≤ x)
    {s t C : ℝ} (hs : 0 < s) (ht : 0 < t) (hC : 0 < C) {k₀ : ℕ}
    (hSan : ∀ k n : ℕ, k₀ ≤ k → (k : ℝ) ^ (3 / 2 : ℝ) ≤ n →
      Real.log n ≤ s * Real.log k ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (Real.log k)) →
      ∃ p : ℕ, p.Prime ∧ (∃ j ∈ Icc n (n + k - 1), p ∣ j) ∧
        C * k * Real.exp (t * Real.log k ^ 3 / Real.log n ^ 2) ≤ p)
    {K₁ : ℝ} (hK₁ : ∀ y : ℝ, K₁ ≤ y → (2 * y ^ (19 / 10 : ℝ)) ^ (21 / 40 : ℝ) < y)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hm : recipSum a b + recipSum c d = m) (hb3 : 3 ≤ b) (hbx : x₀ ≤ b)
    (hlen : (b : ℝ) ≤ 17 * ((d - c + 1 : ℕ) : ℝ) * Real.log d)
    (hKbig : max (max K₁ k₀) 16 ≤ b / (17 * Real.log b ^ (4 / 3 : ℝ)))
    (hlogK : Real.log b / 2 ≤ Real.log (b / (17 * Real.log b ^ (4 / 3 : ℝ))))
    (hrange : Real.log b ^ (4 / 3 : ℝ) ≤
      s * (Real.log b / 2) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (Real.log b)))
    (hgain : 17 * Real.log b ^ (4 / 3 : ℝ) < C * Real.exp (t * Real.log b ^ (1 / 3 : ℝ) / 8)) :
    Real.log b ^ (4 / 3 : ℝ) < Real.log d := by
  by_contra hle
  push Not at hle
  set B := Real.log b with hBdef
  set k := d - c + 1 with hkdef
  have hbR : (3 : ℝ) ≤ b := by exact_mod_cast hb3
  have hb0 : (0 : ℝ) < b := by linarith
  have hB1 : 1 < B := by
    rw [hBdef, ← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hB0 : 0 < B := by linarith
  have hB43 : 0 < B ^ (4 / 3 : ℝ) := by positivity
  set K := b / (17 * B ^ (4 / 3 : ℝ)) with hKdef
  -- `k ≥ K`
  have hkK : K ≤ k := by
    rw [hKdef, div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have hK16 : (16 : ℝ) ≤ K := le_trans (le_max_right _ _) hKbig
  have hKK1 : K₁ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hKbig
  have hKk0 : (k₀ : ℝ) ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hKbig
  have hk16 : (16 : ℝ) ≤ k := le_trans hK16 hkK
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hklt : k < b := upper_length_lt hSyl ha hab hbc hcd hm
  have hkb : (k : ℝ) ≤ b := by exact_mod_cast hklt.le
  have hdR : (d : ℝ) = c + k - 1 := by
    have h : c + k = d + 1 := by omega
    have h' : (c : ℝ) + k = d + 1 := by exact_mod_cast h
    linarith
  have hdx : x₀ ≤ d := le_trans hbx (by exact_mod_cast (show b ≤ d by omega))
  by_cases hcase : (c : ℝ) < (k : ℝ) ^ (19 / 10 : ℝ)
  · -- the upper interval would contain a prime (Baker–Harman–Pintz)
    have hkpow : (k : ℝ) ≤ (k : ℝ) ^ (19 / 10 : ℝ) :=
      Real.self_le_rpow_of_one_le hk1 (by norm_num)
    have hd2 : (d : ℝ) ≤ 2 * (k : ℝ) ^ (19 / 10 : ℝ) := by linarith
    have h1 : (d : ℝ) ^ (21 / 40 : ℝ) ≤ (2 * (k : ℝ) ^ (19 / 10 : ℝ)) ^ (21 / 40 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hd2 (by norm_num)
    have h2 := hK₁ k (le_trans hKK1 hkK)
    have h3 := upper_short hSyl hx₀ ha hab hbc hcd hm hdx
    linarith
  · -- Sander's bound gives a prime factor above `b`
    push Not at hcase
    have hk0 : k₀ ≤ k := by exact_mod_cast le_trans hKk0 hkK
    have hk32 : (k : ℝ) ^ (3 / 2 : ℝ) ≤ c :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)) hcase
    have hc2 : (2 : ℝ) ≤ c := by
      have : (c : ℝ) ≥ k := le_trans (Real.self_le_rpow_of_one_le hk1 (by norm_num)) hcase
      linarith
    have hc0 : (0 : ℝ) < c := by linarith
    have hlogc_pos : 0 < Real.log c := Real.log_pos (by linarith)
    have hlogc_le : Real.log c ≤ B ^ (4 / 3 : ℝ) :=
      le_trans (Real.log_le_log hc0 (by exact_mod_cast hcd)) hle
    have hlogk_ge : B / 2 ≤ Real.log k :=
      le_trans hlogK (Real.log_le_log (by linarith) hkK)
    have hlogk_le : Real.log k ≤ B := Real.log_le_log (by linarith) hkb
    have hlogk1 : 1 < Real.log k := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
    have hll_pos : 0 < Real.log (Real.log k) := Real.log_pos hlogk1
    have hll_le : Real.log (Real.log k) ≤ Real.log B := Real.log_le_log (by linarith) hlogk_le
    have hsqrt_pos : 0 < Real.sqrt (Real.log (Real.log k)) := Real.sqrt_pos.2 hll_pos
    have hsqrt_le : Real.sqrt (Real.log (Real.log k)) ≤ Real.sqrt (Real.log B) :=
      Real.sqrt_le_sqrt hll_le
    have hnum : (B / 2) ^ (3 / 2 : ℝ) ≤ Real.log k ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hlogk_ge (by norm_num)
    have hrange' : Real.log c ≤
        s * Real.log k ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (Real.log k)) := by
      refine le_trans hlogc_le (le_trans hrange ?_)
      calc s * (B / 2) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log B)
          ≤ s * Real.log k ^ (3 / 2 : ℝ) / Real.sqrt (Real.log B) := by gcongr
        _ ≤ s * Real.log k ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (Real.log k)) := by
            gcongr
    obtain ⟨p, hp, ⟨j, hj, hpj⟩, hpbig⟩ := hSan k c hk0 hk32 hrange'
    have hIcc : Icc c (c + k - 1) = Icc c d := by congr 1; omega
    rw [hIcc] at hj
    -- the exponent is at least `t B^{1/3} / 8`
    have hexp : t * B ^ (1 / 3 : ℝ) / 8 ≤ t * Real.log k ^ 3 / Real.log c ^ 2 := by
      have hcube : (B / 2) ^ 3 ≤ Real.log k ^ 3 := pow_le_pow_left₀ (by linarith) hlogk_ge 3
      have hsq : Real.log c ^ 2 ≤ (B ^ (4 / 3 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogc_pos.le hlogc_le 2
      have hid : (B ^ (4 / 3 : ℝ)) ^ 2 * B ^ (1 / 3 : ℝ) = B ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le, ← Real.rpow_add hB0,
          ← Real.rpow_natCast]
        norm_num
      have hB13 : 0 < B ^ (1 / 3 : ℝ) := by positivity
      rw [le_div_iff₀ (by positivity)]
      have : t * B ^ (1 / 3 : ℝ) / 8 * Real.log c ^ 2 ≤
          t * B ^ (1 / 3 : ℝ) / 8 * (B ^ (4 / 3 : ℝ)) ^ 2 := by gcongr
      have h8 : t * B ^ (1 / 3 : ℝ) / 8 * (B ^ (4 / 3 : ℝ)) ^ 2 = t * (B / 2) ^ 3 := by
        rw [div_pow, ← hid]; ring
      calc t * B ^ (1 / 3 : ℝ) / 8 * Real.log c ^ 2
          ≤ t * B ^ (1 / 3 : ℝ) / 8 * (B ^ (4 / 3 : ℝ)) ^ 2 := this
        _ = t * (B / 2) ^ 3 := h8
        _ ≤ t * Real.log k ^ 3 := by gcongr
    have hpb : (b : ℝ) < p := by
      have hstep1 : C * K * Real.exp (t * B ^ (1 / 3 : ℝ) / 8) ≤
          C * k * Real.exp (t * Real.log k ^ 3 / Real.log c ^ 2) := by
        gcongr
      have hstep2 : (b : ℝ) < C * K * Real.exp (t * B ^ (1 / 3 : ℝ) / 8) := by
        have hpos : 0 < 17 * B ^ (4 / 3 : ℝ) := by positivity
        have hK' : C * K * Real.exp (t * B ^ (1 / 3 : ℝ) / 8) =
            b * (C * Real.exp (t * B ^ (1 / 3 : ℝ) / 8)) / (17 * B ^ (4 / 3 : ℝ)) := by
          rw [hKdef]; ring
        rw [hK', lt_div_iff₀ hpos]
        exact mul_lt_mul_of_pos_left hgain hb0
      linarith
    exact prime_gt_not_dvd_upper hSyl ha hab hbc hcd hm hp (by exact_mod_cast hpb) j hj hpj

/-- From `log d > (log b)^{4/3}`, the upper sum is below `b^{-2D}`. -/
theorem upper_sum_tiny (hSyl : SylvesterTheorem) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b < c)
    (hcd : c ≤ d) (hm : recipSum a b + recipSum c d = m) (hb3 : 3 ≤ b) {D : ℕ}
    (hD : (D : ℝ) ≤ Real.log (Real.log b))
    (hscale : 2 * Real.log b * Real.log (Real.log b) + Real.log b + Real.log 2 ≤
      Real.log b ^ (4 / 3 : ℝ))
    (hlogd : Real.log b ^ (4 / 3 : ℝ) < Real.log d) :
    (recipSum c d : ℝ) < ((b : ℝ) ^ (2 * D))⁻¹ := by
  set B := Real.log b with hBdef
  have hbR : (3 : ℝ) ≤ b := by exact_mod_cast hb3
  have hb0 : (0 : ℝ) < b := by linarith
  have hB0 : 0 < B := Real.log_pos (by linarith)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hbig : 2 * (b : ℝ) * (b : ℝ) ^ (2 * D) < d := by
    rw [← Real.log_lt_log_iff (by positivity) hd0, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hb0.ne', Real.log_pow]
    push_cast
    have : (2 * (D : ℝ)) * B ≤ 2 * B * Real.log B := by nlinarith
    linarith
  have hpow1 : (1 : ℝ) ≤ (b : ℝ) ^ (2 * D) := one_le_pow₀ (by linarith)
  have hklt : d - c + 1 < b := upper_length_lt hSyl ha hab hbc hcd hm
  have hkb : ((d - c + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hklt.le
  have hcR : (d : ℝ) - b ≤ c := by
    have : d ≤ c + b := by omega
    have : (d : ℝ) ≤ c + b := by exact_mod_cast this
    linarith
  have hdb : (b : ℝ) * (b : ℝ) ^ (2 * D) < (d : ℝ) - b := by nlinarith
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have h1 := recipSum_le_card_div (c := c) (d := d) (by omega) hcd
  have hpowpos : (0 : ℝ) < (b : ℝ) ^ (2 * D) := by positivity
  calc (recipSum c d : ℝ) ≤ ((d - c + 1 : ℕ) : ℝ) / c := h1
    _ ≤ b / c := by gcongr
    _ < ((b : ℝ) ^ (2 * D))⁻¹ := by
        rw [div_lt_iff₀ hc0, ← div_eq_inv_mul, lt_div_iff₀ hpowpos]
        nlinarith

end steps

/-- The set of disjoint pairs `[a,b]`, `[c,d]` (`1 ≤ a ≤ b < c ≤ d`) whose total is an integer
`m ≥ 1` with `m ≤ (log b) exp(-(log log b)^θ)`, encoded as `(a, b, c, d)`. -/
def disjointSolutions (θ : ℝ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {x | 1 ≤ x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
    ∃ m : ℕ, 1 ≤ m ∧ recipSum x.1 x.2.1 + recipSum x.2.2.1 x.2.2.2 = m ∧
      (m : ℝ) ≤ Real.log x.2.1 * Real.exp (-(Real.log (Real.log x.2.1) ^ θ))}

/-- **Scale separation** (README): given Sylvester's theorem, Baker–Harman–Pintz and Sander's
bound, every disjoint pair `[a,b]`, `[c,d]` with positive integral total and `b` large enough
satisfies `log d > (log b)^{4/3}`.  No restriction on the total is needed here. -/
theorem eventually_scale (hSyl : SylvesterTheorem) (hBHP : BakerHarmanPintz)
    (hSander : SanderBound) :
    ∃ b₁ : ℕ, 3 ≤ b₁ ∧ ∀ a b c d m : ℕ, b₁ ≤ b → 1 ≤ a → a ≤ b → b < c → c ≤ d → 1 ≤ m →
      recipSum a b + recipSum c d = m → Real.log b ^ (4 / 3 : ℝ) < Real.log d := by
  obtain ⟨x₀, hx₀⟩ := hBHP
  obtain ⟨s, hs, t, ht, C, hC, k₀, hSan⟩ := hSander
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 eventually_bertrandPrimes_lower
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (asymp_bhp_block ())
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 (asymp_bhp_short ())
  have hlog := Real.tendsto_log_atTop
  have hreal : ∀ᶠ x : ℝ in atTop,
      max (max K₁ k₀) 16 ≤ x / (17 * Real.log x ^ (4 / 3 : ℝ)) ∧
      Real.log x / 2 ≤ Real.log (x / (17 * Real.log x ^ (4 / 3 : ℝ))) ∧
      Real.log x ^ (4 / 3 : ℝ) ≤
        s * (Real.log x / 2) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (Real.log x)) ∧
      17 * Real.log x ^ (4 / 3 : ℝ) < C * Real.exp (t * Real.log x ^ (1 / 3 : ℝ) / 8) ∧
      x₀ ≤ x ∧ D₁ ≤ x :=
    (asymp_K_large _).and <| (asymp_log_K ()).and <|
      (hlog.eventually (asymp_sander_range hs)).and <|
      (hlog.eventually (asymp_sander_gain ht hC)).and <|
      (eventually_ge_atTop _).and (eventually_ge_atTop _)
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hreal
  obtain ⟨b₂, hb₂⟩ := eventually_atTop.1 hnat
  refine ⟨max b₂ (2 * N₀ + 4), by omega, ?_⟩
  intro a b c d m hb ha hab hbc hcd hm1 hm
  have hbb₂ : b₂ ≤ b := le_trans (le_max_left _ _) hb
  have hbN : 2 * N₀ + 4 ≤ b := le_trans (le_max_right _ _) hb
  obtain ⟨hK, hlK, hrange, hgain, hbx, hbD⟩ := hb₂ b hbb₂
  have hmZ : recipSum a b + recipSum c d = ((m : ℤ) : ℚ) := by rw [hm]; push_cast; rfl
  have hdD : D₁ ≤ (d : ℝ) := le_trans hbD (by exact_mod_cast (show b ≤ d by omega))
  have hdx : x₀ ≤ (d : ℝ) := le_trans hbx (by exact_mod_cast (show b ≤ d by omega))
  -- the upper sum is at most `1/19`
  have hU : (recipSum c d : ℝ) ≤ 1 / 19 := by
    have h1 := upper_short hSyl hx₀ ha hab hbc hcd hmZ hdx
    have h2 := hD₁ d hdD
    have h3 := recipSum_le_card_div (c := c) (d := d) (by omega) hcd
    have hcR : (d : ℝ) - ((d - c + 1 : ℕ) : ℝ) ≤ c := by
      have : d ≤ c + (d - c + 1) := by omega
      have : (d : ℝ) ≤ c + ((d - c + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    refine le_trans h3 ?_
    rw [div_le_iff₀ hc0]
    linarith
  have han := lower_start_le ha hab hm1 hm hU
  have hlen := b_le_length_log ha hab hbc hcd hmZ han (by omega) (hN₀ (b / 2) (by omega))
  exact log_upper_end_large hSyl hx₀ hs ht hC hSan hK₁ ha hab hbc hcd hmZ (by omega) hbx hlen
    hK hlK hrange hgain

/-- **Large `b` is impossible.** Under the four hypotheses there is `b₁` such that no
disjoint solution in the range has `b ≥ b₁`. -/
theorem eventually_no_solution (hSep : SeparationTheorem) (hSyl : SylvesterTheorem)
    (hBHP : BakerHarmanPintz) (hSander : SanderBound) {θ : ℝ} (hθ1 : 6 / 7 < θ) (hθ2 : θ < 1) :
    ∃ b₁ : ℕ, ∀ a b c d m : ℕ, b₁ ≤ b → 1 ≤ a → a ≤ b → b < c → c ≤ d → 1 ≤ m →
      recipSum a b + recipSum c d = m →
      (m : ℝ) ≤ Real.log b * Real.exp (-(Real.log (Real.log b) ^ θ)) → False := by
  set σ := (1 - θ + 1 / 7) / 2 with hσ
  obtain ⟨b₀, hb₀⟩ := hSep θ σ hθ1 hθ2 (by rw [hσ]; linarith) (by rw [hσ]; linarith)
  obtain ⟨b₁, hb₁3, hb₁⟩ := eventually_scale hSyl hBHP hSander
  have hlog := Real.tendsto_log_atTop
  have hreal : ∀ᶠ x : ℝ in atTop,
      2 * Real.log x * Real.log (Real.log x) + Real.log x + Real.log 2 ≤
        Real.log x ^ (4 / 3 : ℝ) ∧ Real.exp 1 ≤ Real.log x :=
    (hlog.eventually (asymp_scale ())).and (hlog.eventually (eventually_ge_atTop _))
  obtain ⟨b₂, hb₂⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hreal)
  refine ⟨max (max b₀ b₁) b₂, ?_⟩
  intro a b c d m hb ha hab hbc hcd hm1 hm hmle
  have hbb₀ : b₀ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hbb₁ : b₁ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hbb₂ : b₂ ≤ b := le_trans (le_max_right _ _) hb
  obtain ⟨hscale, hBe⟩ := hb₂ b hbb₂
  have hmZ : recipSum a b + recipSum c d = ((m : ℤ) : ℚ) := by rw [hm]; push_cast; rfl
  have hlogd := hb₁ a b c d m hbb₁ ha hab hbc hcd hm1 hm
  -- the degree `D` is at most `log log b`
  have hD : (sepDegree σ b : ℝ) ≤ Real.log (Real.log b) := by
    have hL1 : 1 ≤ Real.log (Real.log b) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hBe
    have hσ1 : σ ≤ 1 := by rw [hσ]; linarith
    calc (sepDegree σ b : ℝ) ≤ Real.log (Real.log b) ^ σ :=
          Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      _ ≤ Real.log (Real.log b) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hσ1
      _ = Real.log (Real.log b) := Real.rpow_one _
  have htiny := upper_sum_tiny hSyl ha hab hbc hcd hmZ (by omega) hD hscale hlogd
  have hsep := hb₀ b a m hbb₀ ha hab hm1 hmle
  have hharm : ((harmonic b : ℚ) : ℝ) - ((harmonic (a - 1) : ℚ) : ℝ) = (recipSum a b : ℝ) := by
    rw [recipSum_eq_harmonic_sub ha (by omega)]; push_cast; ring
  have hmR : (recipSum a b : ℝ) + (recipSum c d : ℝ) = m := by exact_mod_cast hm
  rw [hharm, show (recipSum a b : ℝ) - m = -(recipSum c d : ℝ) by linarith, abs_neg,
    abs_of_nonneg (by exact_mod_cast (recipSum_nonneg c d))] at hsep
  linarith

/-- **Main theorem (README), conditional.** Fix `6/7 < θ < 1`.  Assuming Sylvester's theorem,
the Baker–Harman–Pintz prime-gap theorem, Sander's bound (as cited) and the note's
separation theorem, there are only finitely many disjoint pairs of intervals
`[a,b]`, `[c,d]` (`1 ≤ a ≤ b < c ≤ d`) whose reciprocal sum is a positive integer
`m ≤ (log b) exp(-(log log b)^θ)`. -/
theorem disjointSolutions_finite (hSep : SeparationTheorem) (hSyl : SylvesterTheorem)
    (hBHP : BakerHarmanPintz) (hSander : SanderBound) {θ : ℝ} (hθ1 : 6 / 7 < θ) (hθ2 : θ < 1) :
    (disjointSolutions θ).Finite := by
  obtain ⟨b₁, hb₁⟩ := eventually_no_solution hSep hSyl hBHP hSander hθ1 hθ2
  refine Set.Finite.subset ((Set.finite_Iio (b₁ : ℕ)) |>.prod <| (Set.finite_Iio b₁).prod <|
    (Set.finite_Iic (Nat.factorial b₁)).prod (Set.finite_Iic (Nat.factorial b₁))) ?_
  rintro ⟨a, b, c, d⟩ hx
  simp only [disjointSolutions, Set.mem_ofPred_eq] at hx
  obtain ⟨ha, hab, hbc, hcd, m, hm1, hm, hmle⟩ := hx
  have hbb : b < b₁ := by
    by_contra h; push Not at h
    exact hb₁ a b c d m h ha hab hbc hcd hm1 hm hmle
  have hmZ : recipSum a b + recipSum c d = ((m : ℤ) : ℚ) := by rw [hm]; push_cast; rfl
  have hdl := upper_end_le_lcmUpto hSyl ha hab hbc hcd hmZ
  have hdf : d ≤ Nat.factorial b₁ :=
    hdl.trans ((Nat.le_of_dvd (Nat.factorial_pos b) (Nat.lcmUpto_dvd_factorial b)).trans
      (Nat.factorial_le hbb.le))
  simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Iic]
  exact ⟨by omega, hbb, by omega, hdf⟩

end Erdos288HarmonicIntervals
