import Conjectures.Erdos288HarmonicIntervals.Corollaries
import Conjectures.HarmonicOvershoots

/-!
# Total one without the separation theorem

For the total `m = 1` the note's separation theorem can be replaced by the Lean-verified
distance bound `HarmonicOvershoots.eventually_forall_lt_abs` from this repository
(`|1/n + ⋯ + 1/m - 1| > n^{-3}` for all large `n`).  With the scale estimate this gives:
only finitely many disjoint pairs of intervals have total exactly `1`, assuming only
Sylvester's theorem, Baker–Harman–Pintz and Sander's bound.
-/

namespace Erdos288HarmonicIntervals

open Finset Filter

/-- `log (y + 1) - log y ≤ 1/y` for `y > 0`. -/
theorem log_succ_sub_le_inv {y : ℝ} (hy : 0 < y) : Real.log (y + 1) - Real.log y ≤ 1 / y := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (y + 1) / y by positivity)
  rw [Real.log_div (by linarith) hy.ne'] at h
  have : (y + 1) / y - 1 = 1 / y := by field_simp; ring
  linarith

/-- Integral comparison from below: `log (a + n) - log a ≤ ∑_{j=a}^{a+n-1} 1/j` for `a ≥ 1`. -/
theorem log_le_recipSum {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    Real.log ((a + n : ℕ) : ℝ) - Real.log a ≤ (recipSum a (a - 1 + n) : ℝ) := by
  induction n with
  | zero =>
    rw [recipSum, Icc_eq_empty_of_lt (by omega)]
    simp
  | succ n ih =>
    have hIcc : Icc a (a - 1 + (n + 1)) = insert (a + n) (Icc a (a - 1 + n)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : a + n ∉ Icc a (a - 1 + n) := by simp only [mem_Icc]; omega
    rw [recipSum, hIcc, sum_insert hnot, ← recipSum]
    have h1 : (0 : ℝ) < ((a + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < a + n by omega)
    have h2 := log_succ_sub_le_inv h1
    push_cast at ih h2 ⊢
    rw [show (a : ℝ) + (n + 1) = a + n + 1 by ring]
    linarith

/-- **Total one** (the case `m = 1` of the fixed-total statement, without the separation
hypothesis): assuming Sylvester's theorem, Baker–Harman–Pintz and Sander's bound, only
finitely many disjoint pairs `[a,b]`, `[c,d]` (`1 ≤ a ≤ b < c ≤ d`) have
`∑_{j=a}^{b} 1/j + ∑_{j=c}^{d} 1/j = 1`. -/
theorem total_one_finite (hSyl : SylvesterTheorem) (hBHP : BakerHarmanPintz)
    (hSander : SanderBound) :
    {x : ℕ × ℕ × ℕ × ℕ | 1 ≤ x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
      recipSum x.1 x.2.1 + recipSum x.2.2.1 x.2.2.2 = 1}.Finite := by
  obtain ⟨b₁, hb₁3, hb₁⟩ := eventually_scale hSyl hBHP hSander
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (HarmonicOvershoots.eventually_forall_lt_abs (show (0 : ℝ) < 1 by norm_num) 1)
  have hlog := Real.tendsto_log_atTop
  have hreal : ∀ᶠ x : ℝ in atTop,
      2 * Real.log x * Real.log (Real.log x) + Real.log x + Real.log 2 ≤
        Real.log x ^ (4 / 3 : ℝ) ∧ Real.exp 2 ≤ Real.log x :=
    (hlog.eventually (asymp_scale ())).and (hlog.eventually (eventually_ge_atTop _))
  obtain ⟨b₂, hb₂⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hreal)
  refine (bounded_b_finite hSyl (max (max b₁ b₂) (3 * n₀ + 3))).subset ?_
  rintro ⟨a, b, c, d⟩ hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨ha, hab, hbc, hcd, htot⟩ := hx
  refine ⟨ha, hab, hbc, hcd, ?_, 1, by rw [htot]; push_cast; rfl⟩
  by_contra hb
  push Not at hb
  have hbb₁ : b₁ ≤ b := by omega
  have hbb₂ : b₂ ≤ b := by omega
  obtain ⟨hscale, hBe⟩ := hb₂ b hbb₂
  have htot1 : recipSum a b + recipSum c d = ((1 : ℕ) : ℚ) := by rw [htot]; push_cast; rfl
  have htotZ : recipSum a b + recipSum c d = ((1 : ℤ) : ℚ) := by rw [htot]; push_cast; rfl
  have hlogd := hb₁ a b c d 1 hbb₁ ha hab hbc hcd le_rfl htot1
  have hD : ((2 : ℕ) : ℝ) ≤ Real.log (Real.log b) := by
    have : Real.log (Real.exp 2) ≤ Real.log (Real.log b) :=
      Real.log_le_log (Real.exp_pos 2) hBe
    rw [Real.log_exp] at this; exact_mod_cast this
  have htiny := upper_sum_tiny hSyl ha hab hbc hcd htotZ (by omega) hD hscale hlogd
  have hmR : (recipSum a b : ℝ) + (recipSum c d : ℝ) = 1 := by exact_mod_cast htot
  have hU0 : (0 : ℝ) < recipSum c d := by exact_mod_cast recipSum_pos (by omega) hcd
  -- `a` is comparable with `b`
  have ha3 : b + 1 < 3 * a := by
    have h1 := log_le_recipSum ha (b + 1 - a)
    rw [show a - 1 + (b + 1 - a) = b by omega, show a + (b + 1 - a) = b + 1 by omega] at h1
    have h2 : Real.log ((b + 1 : ℕ) : ℝ) - Real.log a < Real.log 3 := by
      have : Real.log 3 > 1 := by
        rw [gt_iff_lt, ← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
      linarith
    have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    rw [← Real.log_div (by positivity) haR.ne', Real.log_lt_log_iff (by positivity) (by norm_num),
      div_lt_iff₀ haR] at h2
    exact_mod_cast h2
  have han₀ : n₀ ≤ a := by omega
  have hHO := hn₀ a han₀ b hab
  have hsum : ∑ k ∈ Icc a b, 1 / (k : ℝ) = (recipSum a b : ℝ) := by
    simp only [recipSum, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  rw [hsum, show (recipSum a b : ℝ) - 1 = -(recipSum c d : ℝ) by linarith, abs_neg,
    abs_of_pos hU0] at hHO
  -- `a^3 U ≤ b^3 U < b^3 / b^4 ≤ 1`
  have hbR : (3 : ℝ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
  have haR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have hpow : (a : ℝ) ^ (2 + 1 : ℝ) = (a : ℝ) ^ 3 := by
    rw [show (2 + 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow] at hHO
  have h4 : (b : ℝ) ^ 3 * ((b : ℝ) ^ (2 * 2))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : (a : ℝ) ^ 3 ≤ (b : ℝ) ^ 3 := pow_le_pow_left₀ ha0 haR 3
  have h6 : (a : ℝ) ^ 3 * (recipSum c d : ℝ) ≤ (b : ℝ) ^ 3 * (recipSum c d : ℝ) :=
    mul_le_mul_of_nonneg_right h5 hU0.le
  have h7 : (b : ℝ) ^ 3 * (recipSum c d : ℝ) < (b : ℝ) ^ 3 * ((b : ℝ) ^ (2 * 2))⁻¹ :=
    mul_lt_mul_of_pos_left htiny (by positivity)
  linarith

end Erdos288HarmonicIntervals
