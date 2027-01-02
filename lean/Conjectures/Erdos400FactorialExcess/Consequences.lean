import Conjectures.Erdos400FactorialExcess.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Erdős #400: from dyadic blocks to density and to the mean

The deduction after the statement of the general lower bounds in `general.md`: if in every
dyadic range `[X, 2X)` all but `O(X^{1-η})` integers satisfy `F(n) ≥ ⌊c log X⌋`, then for
every `c' < c`, `F(n) ≥ c' log n` outside a set of natural density zero, and
`∑_{n ≤ x} F(n) ≥ c' x log x` for all large `x` (so the lower limit of
`(x log x)⁻¹ ∑_{n ≤ x} F(n)` is at least `c`).  Applied to `F = g_k` with
`c = h(C₀ + δ)` this is the "Consequently" paragraph of `general.md`.
-/

namespace Erdos400FactorialExcess

open Finset Filter Topology

/-- The conclusion of Part 1 of `general.md` for a function `F`, coefficient `c` and natural
logarithms: all but `O(X^{1-η})` integers `n ∈ [X, 2X)` have `F n ≥ ⌊c log X⌋`. -/
def DyadicBound (F : ℕ → ℕ) (c : ℝ) : Prop :=
  ∃ C η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
    ((#{n ∈ Ico X (2 * X) | F n < ⌊c * Real.log X⌋₊} : ℕ) : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

/-- Within a dyadic block, `F n < c' log n` forces `F n < ⌊c log X⌋` once `X` is large. -/
theorem eventually_block (F : ℕ → ℕ) {c c' : ℝ} (hc : 0 < c) (hcc : c' < c) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ Ico X (2 * X),
      (F n : ℝ) < c' * Real.log n → F n < ⌊c * Real.log X⌋₊ := by
  set d := max c' 0
  have hd : d < c := max_lt hcc hc
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc0 : 0 < c - d := by linarith
  filter_upwards [hlog.eventually (eventually_ge_atTop ((1 + d * Real.log 2) / (c - d))),
    eventually_ge_atTop 1] with X hX hX1 n hn hF
  obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.1 hn
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hX1 hn1)
  have hlogn : Real.log n ≤ Real.log X + Real.log 2 := by
    rw [← Real.log_mul hXpos.ne' (by norm_num)]
    apply Real.log_le_log hnpos
    have : (n : ℝ) < 2 * X := by exact_mod_cast hn2
    linarith
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (le_trans hX1 hn1))
  have h1 : c' * Real.log n ≤ d * Real.log n :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hlogn0
  have h2 : d * Real.log n ≤ d * (Real.log X + Real.log 2) :=
    mul_le_mul_of_nonneg_left hlogn (le_max_right _ _)
  have h3 : d * (Real.log X + Real.log 2) ≤ c * Real.log X - 1 := by
    rw [div_le_iff₀ hc0] at hX; nlinarith
  have h4 : c * Real.log X < ⌊c * Real.log X⌋₊ + 1 := Nat.lt_floor_add_one _
  have : (F n : ℝ) < ⌊c * Real.log X⌋₊ := by linarith
  exact_mod_cast this

/-- Covering `[1, x]` by `[0, 2^i₀)` and the dyadic blocks `[2^i, 2^{i+1})`, `i₀ ≤ i ≤ log₂ x`. -/
theorem card_filter_le_blocks (P : ℕ → Prop) [DecidablePred P] (i0 x : ℕ) :
    #{n ∈ Icc 1 x | P n} ≤ 2 ^ i0 +
      ∑ i ∈ Ico i0 (Nat.log 2 x + 1), #{n ∈ Ico (2 ^ i) (2 * 2 ^ i) | P n} := by
  have hsub : {n ∈ Icc 1 x | P n} ⊆ range (2 ^ i0) ∪
      (Ico i0 (Nat.log 2 x + 1)).biUnion (fun i => {n ∈ Ico (2 ^ i) (2 * 2 ^ i) | P n}) := by
    intro n hn
    obtain ⟨hnx, hP⟩ := Finset.mem_filter.1 hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hnx
    by_cases hsmall : n < 2 ^ i0
    · exact Finset.mem_union_left _ (Finset.mem_range.2 hsmall)
    · push Not at hsmall
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨Nat.log 2 n, ?_, ?_⟩)
      · refine Finset.mem_Ico.2 ⟨?_, Nat.lt_succ_of_le (Nat.log_mono_right h2)⟩
        exact Nat.le_log_of_pow_le (by norm_num) hsmall
      · refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩, hP⟩
        have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
        rw [pow_succ] at this; omega
  calc #{n ∈ Icc 1 x | P n} ≤ #(range (2 ^ i0) ∪ (Ico i0 (Nat.log 2 x + 1)).biUnion
        (fun i => {n ∈ Ico (2 ^ i) (2 * 2 ^ i) | P n})) := Finset.card_le_card hsub
    _ ≤ #(range (2 ^ i0)) + #((Ico i0 (Nat.log 2 x + 1)).biUnion
        (fun i => {n ∈ Ico (2 ^ i) (2 * 2 ^ i) | P n})) := Finset.card_union_le _ _
    _ ≤ 2 ^ i0 + ∑ i ∈ Ico i0 (Nat.log 2 x + 1), #{n ∈ Ico (2 ^ i) (2 * 2 ^ i) | P n} := by
        rw [Finset.card_range]; exact Nat.add_le_add_left (Finset.card_biUnion_le) _

/-- `(log₂ x + 1) x^{-η} → 0`. -/
theorem tendsto_log_mul_rpow_neg {η : ℝ} (hη : 0 < η) :
    Tendsto (fun x : ℝ => (Real.log x / Real.log 2 + 1) * x ^ (-η)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ η) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => x ^ (-η)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hη
  have h3 : Tendsto (fun x : ℝ => (Real.log x / x ^ η) / Real.log 2 + x ^ (-η)) atTop (𝓝 0) := by
    simpa using (h1.div_const (Real.log 2)).add h2
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_neg hx.le]
  field_simp

/-- **Density zero** (`general.md`, "Consequently", first part): a dyadic bound with
coefficient `c` gives `F(n) ≥ c' log n` outside a set of density zero, for every `c' < c`. -/
theorem density_of_dyadic (F : ℕ → ℕ) {c c' : ℝ} (hc : 0 < c) (hcc : c' < c)
    (hP : DyadicBound F c) :
    Tendsto (fun x : ℕ => ((#{n ∈ Icc 1 x | (F n : ℝ) < c' * Real.log n} : ℕ) : ℝ) / x)
      atTop (𝓝 0) := by
  obtain ⟨C, η0, hη0, hev0⟩ := hP
  set C' := max C 0
  set η := min η0 (1 / 2)
  have hη : 0 < η := lt_min hη0 (by norm_num)
  have hη1 : 0 < 1 - η := by have : η ≤ 1 / 2 := min_le_right _ _; linarith
  have hev : ∀ᶠ X : ℕ in atTop,
      ((#{n ∈ Ico X (2 * X) | F n < ⌊c * Real.log X⌋₊} : ℕ) : ℝ) ≤ C' * (X : ℝ) ^ (1 - η) := by
    filter_upwards [hev0, eventually_ge_atTop 1] with X hX hX1
    have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    calc _ ≤ C * (X : ℝ) ^ (1 - η0) := hX
      _ ≤ C' * (X : ℝ) ^ (1 - η0) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C' * (X : ℝ) ^ (1 - η) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX1' (by have := min_le_left η0 (1 / 2); linarith))
          (le_max_right _ _)
  obtain ⟨X0, hX0⟩ := eventually_atTop.1 (hev.and (eventually_block F hc hcc))
  have hi0 : X0 ≤ 2 ^ X0 := (Nat.lt_two_pow_self).le
  -- pointwise bound
  have hbound : ∀ x : ℕ, 1 ≤ x →
      ((#{n ∈ Icc 1 x | (F n : ℝ) < c' * Real.log n} : ℕ) : ℝ) ≤
        2 ^ X0 + (Real.log x / Real.log 2 + 1) * (C' * (x : ℝ) ^ (1 - η)) := by
    intro x hx
    have hcover := card_filter_le_blocks (fun n => (F n : ℝ) < c' * Real.log n) X0 x
    have hblock : ∀ i ∈ Ico X0 (Nat.log 2 x + 1),
        ((#{n ∈ Ico (2 ^ i) (2 * 2 ^ i) | (F n : ℝ) < c' * Real.log n} : ℕ) : ℝ) ≤
          C' * (x : ℝ) ^ (1 - η) := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      have hX : X0 ≤ 2 ^ i := le_trans hi0 (Nat.pow_le_pow_right (by norm_num) hi1)
      obtain ⟨hcard, hblk⟩ := hX0 (2 ^ i) hX
      have hsub : {n ∈ Ico (2 ^ i) (2 * 2 ^ i) | (F n : ℝ) < c' * Real.log n} ⊆
          {n ∈ Ico (2 ^ i) (2 * 2 ^ i) | F n < ⌊c * Real.log ((2 ^ i : ℕ) : ℝ)⌋₊} := by
        intro n hn
        obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 hn
        exact Finset.mem_filter.2 ⟨hmem, hblk n hmem hlt⟩
      have h2i : ((2 ^ i : ℕ) : ℝ) ≤ x := by
        have : 2 ^ i ≤ x := le_trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.lt_succ_iff.1 hi2)) (Nat.pow_log_le_self 2 (by omega))
        exact_mod_cast this
      calc ((#{n ∈ Ico (2 ^ i) (2 * 2 ^ i) | (F n : ℝ) < c' * Real.log n} : ℕ) : ℝ)
          ≤ ((#{n ∈ Ico (2 ^ i) (2 * 2 ^ i) | F n < ⌊c * Real.log ((2 ^ i : ℕ) : ℝ)⌋₊} : ℕ)
              : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ C' * ((2 ^ i : ℕ) : ℝ) ^ (1 - η) := hcard
        _ ≤ C' * (x : ℝ) ^ (1 - η) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) h2i hη1.le) (le_max_right _ _)
    have hsum : (∑ i ∈ Ico X0 (Nat.log 2 x + 1),
        ((#{n ∈ Ico (2 ^ i) (2 * 2 ^ i) | (F n : ℝ) < c' * Real.log n} : ℕ) : ℝ)) ≤
        (Real.log x / Real.log 2 + 1) * (C' * (x : ℝ) ^ (1 - η)) := by
      calc _ ≤ ∑ _i ∈ Ico X0 (Nat.log 2 x + 1), C' * (x : ℝ) ^ (1 - η) := sum_le_sum hblock
        _ = ((Nat.log 2 x + 1 - X0 : ℕ) : ℝ) * (C' * (x : ℝ) ^ (1 - η)) := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (Real.log x / Real.log 2 + 1) * (C' * (x : ℝ) ^ (1 - η)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hl : (Nat.log 2 x : ℝ) ≤ Real.logb 2 x := Real.natLog_le_logb x 2
            have : ((Nat.log 2 x + 1 - X0 : ℕ) : ℝ) ≤ (Nat.log 2 x : ℝ) + 1 := by
              have : Nat.log 2 x + 1 - X0 ≤ Nat.log 2 x + 1 := Nat.sub_le _ _
              exact_mod_cast this
            rw [Real.logb] at hl
            linarith
    have : ((#{n ∈ Icc 1 x | (F n : ℝ) < c' * Real.log n} : ℕ) : ℝ) ≤
        2 ^ X0 + ∑ i ∈ Ico X0 (Nat.log 2 x + 1),
          ((#{n ∈ Ico (2 ^ i) (2 * 2 ^ i) | (F n : ℝ) < c' * Real.log n} : ℕ) : ℝ) := by
      exact_mod_cast hcover
    linarith
  -- limit
  have hlim : Tendsto (fun x : ℕ => (2 : ℝ) ^ X0 / x +
      C' * ((Real.log x / Real.log 2 + 1) * (x : ℝ) ^ (-η))) atTop (𝓝 0) := by
    have a : Tendsto (fun x : ℕ => (2 : ℝ) ^ X0 / x) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have b := ((tendsto_log_mul_rpow_neg hη).comp tendsto_natCast_atTop_atTop).const_mul C'
    simpa using a.add b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun x => by positivity
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
    rw [div_le_iff₀ hxpos]
    have hb := hbound x hx
    have e : (x : ℝ) ^ (1 - η) = (x : ℝ) ^ (-η) * x := by
      rw [show (1 : ℝ) - η = -η + 1 by ring, Real.rpow_add hxpos, Real.rpow_one]
    rw [e] at hb
    have : (2 : ℝ) ^ X0 / x * x = 2 ^ X0 := by field_simp
    nlinarith [this]

/-- **Lower bound for the mean** (`general.md`, "Consequently", second part): a dyadic bound
with coefficient `c > 0` gives `∑_{n ≤ x} F(n) ≥ c' x log x` for all large `x`, for every
`c' < c`; hence `liminf (x log x)⁻¹ ∑_{n ≤ x} F(n) ≥ c`. -/
theorem mean_of_dyadic (F : ℕ → ℕ) {c c' : ℝ} (hc : 0 < c) (hcc : c' < c)
    (hP : DyadicBound F c) :
    ∀ᶠ x : ℕ in atTop, c' * x * Real.log x ≤ ∑ n ∈ Icc 1 x, (F n : ℝ) := by
  rcases le_or_gt c' 0 with hneg | hpos
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have h0 : 0 ≤ ∑ n ∈ Icc 1 x, (F n : ℝ) := sum_nonneg fun _ _ => by positivity
    have : c' * x * Real.log x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hneg (Nat.cast_nonneg _))
      (Real.log_nonneg (by exact_mod_cast hx))
    linarith
  set c1 := (c' + c) / 2
  have hc1 : c' < c1 := by simp only [c1]; linarith
  have hc1c : c1 < c := by simp only [c1]; linarith
  have hc1p : 0 < c1 := by linarith
  set τ := min (1 / 2) ((c1 - c') / (2 * c1))
  have hτ : 0 < τ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hτ1 : τ ≤ 1 / 2 := min_le_left _ _
  have hτ2 : τ ≤ (c1 - c') / (2 * c1) := min_le_right _ _
  set M : ℕ := ⌈2 / τ⌉₊ + 1
  have hM1 : (1 : ℝ) ≤ M := by simp only [M]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈2 / τ⌉₊]
  have hMτ : 1 / (M : ℝ) ≤ τ / 2 := by
    have : 2 / τ ≤ (M : ℝ) := by
      simp only [M]; push_cast; linarith [Nat.le_ceil (2 / τ)]
    rw [div_le_iff₀ hτ] at this
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hdens := density_of_dyadic F hc hc1c hP
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hdens.eventually (gt_mem_nhds (half_pos hτ)),
    hlog.eventually (eventually_ge_atTop (Real.log M / τ)), eventually_ge_atTop 1]
    with x hS hlx hx
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  set S := Icc 1 x
  set A := S.filter (fun n => (F n : ℝ) < c1 * Real.log n)
  set B := S.filter (fun n => M * n < x)
  set G := S.filter (fun n => ¬ ((F n : ℝ) < c1 * Real.log n) ∧ x ≤ M * n)
  have hAx : ((#A : ℕ) : ℝ) < τ / 2 * x := by rw [div_lt_iff₀ hxpos] at hS; linarith
  have hBx : ((#B : ℕ) : ℝ) ≤ x / M := by
    have hsub : B ⊆ Icc 1 (x / M) := by
      intro n hn
      obtain ⟨hnS, hlt⟩ := Finset.mem_filter.1 hn
      obtain ⟨h1, _⟩ := Finset.mem_Icc.1 hnS
      exact Finset.mem_Icc.2 ⟨h1, (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    calc ((#B : ℕ) : ℝ) ≤ ((x / M : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ x / M := Nat.cast_div_le
  have hG : (x : ℝ) - x / M - τ / 2 * x ≤ #G := by
    have hcov : S ⊆ G ∪ A ∪ B := by
      intro n hn
      by_cases h1 : (F n : ℝ) < c1 * Real.log n
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hn, h1⟩))
      · by_cases h2 : x ≤ M * n
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨hn, h1, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hn, by omega⟩)
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le (G ∪ A) B
    have h3 := Finset.card_union_le G A
    have hSx : #S = x := by simp [S]
    have : (x : ℝ) ≤ #G + #A + #B := by
      have : x ≤ #G + #A + #B := by omega
      exact_mod_cast this
    linarith
  have hlogn : ∀ n ∈ G, c1 * (Real.log x - Real.log M) ≤ (F n : ℝ) := by
    intro n hn
    obtain ⟨hnS, hF, hxn⟩ := Finset.mem_filter.1 hn
    obtain ⟨h1, _⟩ := Finset.mem_Icc.1 hnS
    have hnpos : (0 : ℝ) < n := by exact_mod_cast h1
    have hx' : (x : ℝ) ≤ M * n := by exact_mod_cast hxn
    have : Real.log x ≤ Real.log M + Real.log n := by
      rw [← Real.log_mul (by linarith) hnpos.ne']
      exact Real.log_le_log hxpos hx'
    push Not at hF
    nlinarith
  have hsumG : ((#G : ℕ) : ℝ) * (c1 * (Real.log x - Real.log M)) ≤ ∑ n ∈ S, (F n : ℝ) := by
    calc ((#G : ℕ) : ℝ) * (c1 * (Real.log x - Real.log M))
        = ∑ _n ∈ G, c1 * (Real.log x - Real.log M) := by simp
      _ ≤ ∑ n ∈ G, (F n : ℝ) := sum_le_sum hlogn
      _ ≤ ∑ n ∈ S, (F n : ℝ) := sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
  have hLM : Real.log M ≤ τ * Real.log x := by rw [div_le_iff₀ hτ] at hlx; linarith
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  have hxM : (x : ℝ) / M ≤ τ / 2 * x := by
    rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hMτ hxpos.le
  have hGx : (1 - τ) * x ≤ ((#G : ℕ) : ℝ) := by linarith
  have hL : (1 - τ) * Real.log x ≤ Real.log x - Real.log M := by linarith
  have hprod : (1 - τ) * x * (c1 * ((1 - τ) * Real.log x)) ≤
      ((#G : ℕ) : ℝ) * (c1 * (Real.log x - Real.log M)) := by
    apply mul_le_mul hGx (mul_le_mul_of_nonneg_left hL hc1p.le)
      (mul_nonneg hc1p.le (mul_nonneg (by linarith) hlx0)) (by positivity)
  have hfin : c' * x * Real.log x ≤ (1 - τ) * x * (c1 * ((1 - τ) * Real.log x)) := by
    have hτc : c' ≤ c1 * (1 - τ) ^ 2 := by
      have : c1 * (2 * τ) ≤ c1 - c' := by
        have := mul_le_mul_of_nonneg_left hτ2 hc1p.le
        rw [show c1 * ((c1 - c') / (2 * c1)) = (c1 - c') / 2 by field_simp] at this
        linarith
      nlinarith [sq_nonneg τ]
    have hxl : 0 ≤ (x : ℝ) * Real.log x := by positivity
    have : (1 - τ) * x * (c1 * ((1 - τ) * Real.log x)) = c1 * (1 - τ) ^ 2 * (x * Real.log x) := by
      ring
    rw [this]
    nlinarith
  linarith

end Erdos400FactorialExcess
