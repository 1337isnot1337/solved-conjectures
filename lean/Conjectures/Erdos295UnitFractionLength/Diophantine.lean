import Conjectures.HarmonicOvershoots.EulerExpansion
import Conjectures.HarmonicOvershoots.EulerFraction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# `‖d e‖ ≫ 1/(d log 2d)` from Euler's continued fraction

Section 4 of `short-intervals.md` uses that Euler's continued fraction
`e = [2; 1, 2, 1, 1, 4, 1, 1, 6, …]` gives `‖d e‖ ≫ 1/(d log(2d))` for integers `d ≥ 1`. We
derive this from the convergents of `e` and Legendre's criterion for them, proved in
`Conjectures.HarmonicOvershoots.EulerFraction` from explicit integrals.

* `e_approx_lower`: there is `c > 0` with `|d e - P| ≥ c / (d log(2d))` for all integers
  `d ≥ 1` and `P`.
-/

namespace Erdos295UnitFractionLength

open HarmonicOvershoots

lemma two_pow_le_factorial_succ (m : ℕ) : 2 ^ m ≤ (m + 1).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith

/-- The convergents of the first kind have `QA(n) ea(n) ≥ 1/(2n + 2)` for `n ≥ 1`. -/
lemma QA_mul_ea_ge (n : ℕ) : 1 / (2 * ((n : ℝ) + 1) + 2) ≤ (QA (n + 1) : ℝ) * ea (n + 1) := by
  have hA : (0 : ℝ) < QA (n + 1) := by exact_mod_cast (Q_nonneg (n + 1)).1
  have hB : (0 : ℝ) ≤ QB n := by exact_mod_cast (Q_nonneg n).2.1
  have hC : (0 : ℝ) < QC n := by exact_mod_cast (Q_nonneg n).2.2
  have ha := ea_pos (n + 1)
  have hb := eb_pos (n + 1)
  have h1 := reciprocal_error n
  have h2 : eb (n + 1) / ea (n + 1) < 1 := by rw [div_lt_one ha]; exact eb_lt_ea _
  have h3 : (QC n : ℝ) / QA (n + 1) ≤ 1 := by
    rw [div_le_one hA]
    have : (QA (n + 1) : ℝ) = QB n + QC n := by exact_mod_cast QA_succ n
    linarith
  rw [div_le_iff₀ (by positivity)]
  have h4 : 1 ≤ (QA (n + 1) : ℝ) * ea (n + 1) * (1 / ((QA (n + 1) : ℝ) * ea (n + 1))) := by
    rw [mul_one_div_cancel (by positivity)]
  rw [h1] at h4
  have hpos : 0 < (QA (n + 1) : ℝ) * ea (n + 1) := by positivity
  nlinarith

/-- **Euler's continued fraction for `e`, in the form used in Section 4:**
`‖d e‖ ≫ 1/(d log(2d))`. -/
theorem e_approx_lower : ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 1 ≤ d → ∀ P : ℤ,
    c / (d * Real.log (2 * d)) ≤ |(d : ℝ) * Real.exp 1 - P| := by
  refine ⟨Real.log 2 / 8, by positivity, ?_⟩
  intro d hd P
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2d : Real.log 2 ≤ Real.log (2 * d) := Real.log_le_log (by norm_num) (by linarith)
  have hld : Real.log d ≤ Real.log (2 * d) := Real.log_le_log (by linarith) (by linarith)
  have hld0 : 0 ≤ Real.log d := Real.log_nonneg hdR
  have hpos : 0 < (d : ℝ) * Real.log (2 * d) := mul_pos (by linarith) (lt_of_lt_of_le hl2 hl2d)
  -- it suffices to show `|d e - P| ≥ 1 / (d (2 n + 2))` for some `n` with `2n+2 ≤ 8 log(2d)/log 2`
  suffices H : ∃ r : ℝ, 0 < r ∧ r ≤ 8 * Real.log (2 * d) / Real.log 2 ∧
      1 / (d * r) ≤ |(d : ℝ) * Real.exp 1 - P| by
    obtain ⟨r, hr, hr8, hrd⟩ := H
    refine le_trans ?_ hrd
    rw [div_le_div_iff₀ hpos (by positivity)]
    have : Real.log 2 / 8 * r ≤ Real.log (2 * d) := by
      rw [le_div_iff₀ hl2] at hr8; linarith
    nlinarith
  by_cases hsmall : (d : ℝ) * |(d : ℤ) * Real.exp 1 - P| < 1 / 2
  · obtain ⟨n, g, hn, hcase⟩ := classify (P := P) (Q := d) (by exact_mod_cast hd) hsmall
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hdZ : (1 : ℤ) ≤ d := by exact_mod_cast hd
    rcases hcase with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩
    · -- first kind: `|d e - P| = g ea(m+1)`
      have hA := (Q_nonneg (m + 1)).1
      have hg : 1 ≤ g := by
        by_contra hg; push Not at hg
        have : g * QA (m + 1) ≤ 0 := by nlinarith
        omega
      have hAd : (QA (m + 1) : ℝ) ≤ d := by
        have : QA (m + 1) ≤ (d : ℤ) := by rw [hQ]; nlinarith
        exact_mod_cast this
      have herr := (errors (m + 1)).1
      have hval : |(d : ℝ) * Real.exp 1 - P| = g * ea (m + 1) := by
        have e1 : (d : ℝ) * Real.exp 1 - P = g * ((QA (m + 1) : ℝ) * Real.exp 1 - PA (m + 1)) := by
          have : ((d : ℤ) : ℝ) = g * QA (m + 1) := by exact_mod_cast hQ
          push_cast at this
          rw [this, hP]; push_cast; ring
        rw [e1, herr, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (ea_pos _), abs_of_pos (by exact_mod_cast (show (0 : ℤ) < g by omega))]
      have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
      have hlow := QA_mul_ea_ge m
      have hApos : (0 : ℝ) < QA (m + 1) := by exact_mod_cast hA
      -- growth: `QA (m+1) ≥ m! ≥ 2^(m-1)`
      have hgrow : (2 : ℝ) ^ m ≤ 2 * d := by
        rcases m with _ | m
        · simp; linarith
        · have h1 := QA_growth (m + 1)
          have h2 := two_pow_le_factorial_succ m
          have h3 : ((2 ^ m : ℕ) : ℤ) ≤ QA (m + 1 + 1) :=
            le_trans (by exact_mod_cast h2) h1
          have h4 : (2 : ℝ) ^ m ≤ QA (m + 1 + 1) := by exact_mod_cast h3
          rw [pow_succ]; linarith
      have hmlog : (m : ℝ) * Real.log 2 ≤ Real.log (2 * d) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hgrow
      refine ⟨2 * ((m : ℝ) + 1) + 2, by positivity, ?_, ?_⟩
      · rw [le_div_iff₀ hl2]; nlinarith
      · rw [hval]
        have : 1 / ((d : ℝ) * (2 * ((m : ℝ) + 1) + 2)) ≤ ea (m + 1) := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ (by positivity)] at hlow
          have := ea_pos (m + 1)
          nlinarith
        nlinarith [ea_pos (m + 1)]
    · -- second kind
      have hB : 1 ≤ QB (m + 1) := by have := QA_le_QB m; have := (Q_nonneg (m + 1)).1; omega
      have hg : 1 ≤ g := by
        by_contra hg; push Not at hg
        have : g * QB (m + 1) ≤ 0 := by nlinarith
        omega
      have hBd : (QB (m + 1) : ℝ) ≤ d := by
        have : QB (m + 1) ≤ (d : ℤ) := by rw [hQ]; nlinarith
        exact_mod_cast this
      have herr := (errors (m + 1)).2.1
      have hval : |(d : ℝ) * Real.exp 1 - P| = g * eb (m + 1) := by
        have e1 : (d : ℝ) * Real.exp 1 - P = -(g * ((PB (m + 1) : ℝ) - QB (m + 1) * Real.exp 1)) := by
          have : ((d : ℤ) : ℝ) = g * QB (m + 1) := by exact_mod_cast hQ
          push_cast at this
          rw [this, hP]; push_cast; ring
        rw [e1, abs_neg, herr, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (eb_pos _), abs_of_pos (by exact_mod_cast (show (0 : ℤ) < g by omega))]
      have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
      have hlow := QB_mul_eb_ge m
      have hm : (1 : ℝ) / (4 * ((m : ℝ) + 1)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      refine ⟨4, by norm_num, ?_, ?_⟩
      · rw [le_div_iff₀ hl2]; nlinarith
      · rw [hval]
        have hBpos : (0 : ℝ) < QB (m + 1) := by exact_mod_cast (show (0 : ℤ) < QB (m + 1) by omega)
        have : 1 / ((d : ℝ) * 4) ≤ eb (m + 1) := by
          rw [div_le_iff₀ (by positivity)]
          have := eb_pos (m + 1)
          nlinarith
        nlinarith [eb_pos (m + 1)]
    · -- third kind
      have hC := (Q_nonneg (m + 1)).2.2
      have hg : 1 ≤ g := by
        by_contra hg; push Not at hg
        have : g * QC (m + 1) ≤ 0 := by nlinarith
        omega
      have hCd : (QC (m + 1) : ℝ) ≤ d := by
        have : QC (m + 1) ≤ (d : ℤ) := by rw [hQ]; nlinarith
        exact_mod_cast this
      have herr := (errors (m + 1)).2.2
      have hval : |(d : ℝ) * Real.exp 1 - P| = g * ec (m + 1) := by
        have e1 : (d : ℝ) * Real.exp 1 - P = g * ((QC (m + 1) : ℝ) * Real.exp 1 - PC (m + 1)) := by
          have : ((d : ℤ) : ℝ) = g * QC (m + 1) := by exact_mod_cast hQ
          push_cast at this
          rw [this, hP]; push_cast; ring
        rw [e1, herr, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (ec_pos _), abs_of_pos (by exact_mod_cast (show (0 : ℤ) < g by omega))]
      have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
      have hlow := QC_mul_ec_ge m
      have hm : (1 : ℝ) / (4 * ((m : ℝ) + 1)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      refine ⟨4, by norm_num, ?_, ?_⟩
      · rw [le_div_iff₀ hl2]; nlinarith
      · rw [hval]
        have hCpos : (0 : ℝ) < QC (m + 1) := by exact_mod_cast (show (0 : ℤ) < QC (m + 1) by omega)
        have : 1 / ((d : ℝ) * 4) ≤ ec (m + 1) := by
          rw [div_le_iff₀ (by positivity)]
          have := ec_pos (m + 1)
          nlinarith
        nlinarith [ec_pos (m + 1)]
  · -- `d |d e - P| ≥ 1/2`
    push Not at hsmall
    refine ⟨2, by norm_num, ?_, ?_⟩
    · rw [le_div_iff₀ hl2]; nlinarith
    · push_cast at hsmall
      rw [div_le_iff₀ (by positivity)]; nlinarith

end Erdos295UnitFractionLength
