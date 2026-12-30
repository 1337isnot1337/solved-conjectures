import Conjectures.LatinSquareSymbolCoverage.Squares
import Conjectures.LatinSquareSymbolCoverage.Cover

/-!
# Symbols in submatrices of Latin squares

Formalization of the written results in `results/latin-square-symbol-coverage`, on the question
after Theorem 14 of Best, Marbach, Stones and Wanless. Logarithms are natural.

Proved without extra hypotheses:

* `tendsto_M`, `tendsto_G`, `tendsto_M_example`, `tendsto_G_sqrt`: prescribed dimensions
  (`MISSING.md`);
* `colNumber_bounds`, `tendsto_colNumber`, `tendsto_colNumber_rpow`: prescribed number of rows
  (`ASPECT.md`);
* `s_bounds`, `lt_s_sq`, `tendsto_s`, `every_square_small_cover`, `exists_square_many_missed`:
  square submatrices (`RECTANGLES.md`, `ASPECT.md`, `README.md`);
* `deficit_le`: the upper bound on `3 n - Γ(n)` (`COVER-SIZE.md`).

Proved assuming the published decomposition theorem of Barber, Kühn, Lo, Osthus and Taylor,
stated as the hypothesis `BarberKuhnLoOsthusTaylor`, which is *not* proved here:

* `random_square_lemma`, `simultaneous`: the lemma and the simultaneous lower bounds in all three
  orientations (`RECTANGLES.md`);
* `le_deficit`, `cover_size`, `tendsto_deficit`: the lower bound on `3 n - Γ(n)` and the
  asymptotic for the largest minimal cover (`COVER-SIZE.md`, `README.md`).
-/

namespace LatinSquareSymbolCoverage

open Finset Filter
open scoped Topology

/-- For every `ε > 0`, in every Latin square of large order `n` some at most
`(1+ε) √(n log n / 2)` rows and columns contain every symbol. -/
theorem every_square_small_cover (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ L : Square n, IsLatin L → ∃ X Y : Finset (Fin n),
      (X.card : ℝ) ≤ (1 + ε) * Real.sqrt (n * Real.log n / 2) ∧
      (Y.card : ℝ) ≤ (1 + ε) * Real.sqrt (n * Real.log n / 2) ∧ symbols L X Y = univ := by
  filter_upwards [tendsto_s.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε by linarith)),
    eventually_gt_atTop 1] with n h hn L hL
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < Real.sqrt (n * Real.log n / 2) :=
    Real.sqrt_pos.2 (div_pos (mul_pos (by linarith) (Real.log_pos hn')) two_pos)
  rw [div_lt_iff₀ hpos] at h
  have hmem := Nat.sInf_mem (s := {s | ∃ X Y : Finset (Fin n), X.card = s ∧ Y.card = s ∧
    symbols L X Y = univ}) ⟨n, univ, univ, by simp, by simp, symbols_univ hL⟩
  obtain ⟨X, Y, hX, hY, hc⟩ := hmem
  change X.card = coverSide L at hX
  change Y.card = coverSide L at hY
  have hle : coverSide L ≤ s n :=
    Finset.le_sup (f := fun L => coverSide L) (mem_latinSquares.2 hL)
  have hs : (coverSide L : ℝ) ≤ s n := by exact_mod_cast hle
  exact ⟨X, Y, by rw [hX]; linarith, by rw [hY]; linarith, hc⟩

/-- `3 n - Γ(n) = (3 + o(1)) √(n log n / 2)`, assuming the decomposition theorem. -/
theorem tendsto_deficit (hB : BarberKuhnLoOsthusTaylor) :
    Tendsto (fun n : ℕ => (3 * (n : ℝ) - gamma n) / Real.sqrt (n * Real.log n / 2)) atTop
      (𝓝 3) := by
  obtain ⟨C, hC⟩ := cover_size hB
  -- the error term relative to the main term
  have herr : Tendsto (fun n : ℕ => C * Real.sqrt 2 * (Real.log (Real.log n) / Real.log n)) atTop
      (𝓝 0) := by
    have h1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_log_nat
    have h2 := h1.const_mul (C * Real.sqrt 2)
    rwa [mul_zero] at h2
  have h : Tendsto (fun n : ℕ => (3 * (n : ℝ) - gamma n) / Real.sqrt (n * Real.log n / 2) - 3)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hC, eventually_gt_atTop 0, tendsto_log_nat.eventually_gt_atTop 0]
      with n h hn hl
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set l := Real.log n with hlg
    set q := Real.sqrt (n * l / 2) with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 (div_pos (mul_pos hn' hl) two_pos)
    have e : Real.sqrt (n / l) = q * (Real.sqrt 2 / l) := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have h3 : q ^ 2 = n * l / 2 := Real.sq_sqrt (by positivity)
      have h4 : (n : ℝ) / l = (q * (Real.sqrt 2 / l)) ^ 2 := by
        rw [mul_pow, div_pow, h2, h3]; field_simp
      rw [h4, Real.sqrt_sq (mul_nonneg hq0.le (div_nonneg (Real.sqrt_nonneg _) hl.le))]
    rw [Real.norm_eq_abs, div_sub' hq0.ne', abs_div, abs_of_pos hq0, div_le_iff₀ hq0, mul_comm q]
    refine h.trans (le_of_eq ?_)
    rw [e]; ring
  simpa using h.add_const 3

end LatinSquareSymbolCoverage
