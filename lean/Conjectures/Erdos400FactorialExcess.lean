import Conjectures.Erdos400FactorialExcess.Basic
import Conjectures.Erdos400FactorialExcess.Carries
import Conjectures.Erdos400FactorialExcess.UpperBound
import Conjectures.Erdos400FactorialExcess.Constants
import Conjectures.Erdos400FactorialExcess.Moments
import Conjectures.Erdos400FactorialExcess.Consequences
import Conjectures.Erdos400FactorialExcess.DigitLaw

/-!
# Erdős #400: factorial excess (`results/erdos-400-factorial-excess/`)

Partial formalization of the written results.  `g k n` is the largest excess
`a₁ + ⋯ + a_k - n` over positive integers with `a₁! ⋯ a_k! ∣ n!`.

Proved here, with no hypotheses:

* the maximum characterization of `g`, the zero-argument convention and `g_k(n) ≥ k - 1`
  (`Basic`);
* Legendre's formula for `T!/((a!)^h b!)` in carry form, the Kummer form used for two factors,
  the signed digit budget (condition (1) of `general.md`), the score `f_s` and its
  decomposition, the large-prime and extra-carry lemmas and the bound `D_p ≤ m/(p-1) + H_p`
  (`Carries`);
* the explicit pointwise bound `g₂(n) ≤ log₂ n + log₂(2 log₂ n + 4) + 2`, the upper half of the
  two-factor typical law, and the implication typical law ⇒ average law (`UpperBound`);
* the constants `C₀`, `ω` and the per-position scores `a_p ≥ τ_p` (`Constants`);
* the finite moment facts of `general.md`, Section 3 (`Moments`);
* the deduction from dyadic power-saving bounds to density and mean (`Consequences`);
* the suffix-comparison digit law of `entropy.md` (`DigitLaw`).

Not proved: the asymptotic main theorems themselves (the block constructions, the
equidistribution and martingale arguments and the Arb interval certificates (T3), (E5)).
They appear below only as named propositions (`GeneralPart1`, `GeneralPart2`, the lower half
of the two-factor typical law) in the premises of proved implications.
-/

namespace Erdos400FactorialExcess

open Finset Filter Topology Nat

/-- The tuple `(a, …, a, b)` with `h` copies of `a`. -/
def repTuple (h a b : ℕ) : Fin (h + 1) → ℕ := Fin.snoc (fun _ : Fin h => a) b

theorem repTuple_admissible {h a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : (a !) ^ h * b ! ∣ n !) : Admissible (h + 1) n (repTuple h a b) := by
  refine ⟨fun i => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [repTuple, ha, hb]
  · rw [Fin.prod_univ_castSucc]; simpa [repTuple] using hd

theorem repTuple_sum (h a b : ℕ) : ∑ i, repTuple h a b i = h * a + b := by
  rw [Fin.sum_univ_castSucc]; simp [repTuple]

/-- **Repeated arguments give a lower bound for `g`**: if `a, b ≥ 1`, `(a!)^h b! ∣ n!` and
`h a + b = n + e`, then `g_{h+1}(n) ≥ e`. -/
theorem le_g_of_rep {h a b n e : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : (a !) ^ h * b ! ∣ n !)
    (hs : h * a + b = n + e) : e ≤ g (h + 1) n := by
  have := sum_le_add_g (repTuple_admissible ha hb hd)
  rw [repTuple_sum] at this
  omega

open scoped Classical in
/-- The statement of Part 1 of the general lower bounds (`general.md`) for fixed `h ≥ 1` and
`δ > 0`: all but `O(X^{1-η})` integers `X ≤ n < 2X` admit positive `a, b` with
`(a!)^h b! ∣ n!` and `h a + b = n + ⌊h (C₀ + δ) log X⌋`. -/
def GeneralPart1 (h : ℕ) (δ : ℝ) : Prop :=
  ∃ C η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
    ((#{n ∈ Ico X (2 * X) | ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a !) ^ h * b ! ∣ n ! ∧
        h * a + b = n + ⌊(h : ℝ) * (C0 + δ) * Real.log X⌋₊} : ℕ) : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

/-- The statement of Part 2 (`general.md`): for every sufficiently large `n` there are positive
`a, b` with `(a!)^h b! ∣ n!` and `h a + b = n + ⌊(h - 1)(C₀ + δ) log n⌋`. It is meant for `h ≥ 2`; for `h ≤ 1` the excess
is `0` and the statement is trivial. -/
def GeneralPart2 (h : ℕ) (δ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a !) ^ h * b ! ∣ n ! ∧
    h * a + b = n + ⌊((h : ℝ) - 1) * (C0 + δ) * Real.log n⌋₊

open scoped Classical in
theorem dyadicBound_of_part1 {h : ℕ} {δ : ℝ} (hP : GeneralPart1 h δ) :
    DyadicBound (g (h + 1)) ((h : ℝ) * (C0 + δ)) := by
  obtain ⟨C, η, hη, hev⟩ := hP
  refine ⟨C, η, hη, ?_⟩
  filter_upwards [hev] with X hX
  refine le_trans ?_ hX
  have hsub : {n ∈ Ico X (2 * X) | g (h + 1) n < ⌊(h : ℝ) * (C0 + δ) * Real.log X⌋₊} ⊆
      {n ∈ Ico X (2 * X) | ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a !) ^ h * b ! ∣ n ! ∧
        h * a + b = n + ⌊(h : ℝ) * (C0 + δ) * Real.log X⌋₊} := by
    intro n hn
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 hn
    refine Finset.mem_filter.2 ⟨hmem, ?_⟩
    rintro ⟨a, b, ha, hb, hd, hs⟩
    exact absurd (le_g_of_rep ha hb hd hs) (not_le.2 hlt)
  exact_mod_cast Finset.card_le_card hsub

/-- **Consequences of Part 1** (`general.md`, "Consequently"): for `k = h + 1 ≥ 2` and
`δ > 0`, Part 1 implies that `g_k(n) ≥ h(C₀ + δ/2) log n` outside a set of density zero and
that `∑_{n ≤ x} g_k(n) ≥ c' x log x` for all large `x`, for every `c' < h(C₀ + δ)`. -/
theorem consequences_of_part1 {h : ℕ} (hh : 1 ≤ h) {δ : ℝ} (hδ : 0 < δ)
    (hP : GeneralPart1 h δ) :
    Tendsto (fun x : ℕ => ((#{n ∈ Icc 1 x |
        (g (h + 1) n : ℝ) < (h : ℝ) * (C0 + δ / 2) * Real.log n} : ℕ) : ℝ) / x) atTop (𝓝 0) ∧
      ∀ c' < (h : ℝ) * (C0 + δ),
        ∀ᶠ x : ℕ in atTop, c' * x * Real.log x ≤ ∑ n ∈ Icc 1 x, (g (h + 1) n : ℝ) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hc : 0 < (h : ℝ) * (C0 + δ) := mul_pos hh' (by linarith [C0_pos])
  have hD := dyadicBound_of_part1 hP
  refine ⟨density_of_dyadic _ hc ?_ hD, fun c' hc' => mean_of_dyadic _ hc hc' hD⟩
  exact mul_lt_mul_of_pos_left (by linarith) hh'

/-- **Part 2 as a pointwise bound for `g`**: Part 2 gives
`g_{h+1}(n) ≥ ⌊(h-1)(C₀+δ) log n⌋` for all large `n`. -/
theorem pointwise_of_part2 {h : ℕ} {δ : ℝ} (hP : GeneralPart2 h δ) :
    ∀ᶠ n : ℕ in atTop, ⌊((h : ℝ) - 1) * (C0 + δ) * Real.log n⌋₊ ≤ g (h + 1) n := by
  filter_upwards [hP] with n ⟨a, b, ha, hb, hd, hs⟩
  exact le_g_of_rep ha hb hd hs

/-- The lower half of the two-factor typical law: for every `ε > 0`, the number of `n ≤ x`
with `g₂(n) < (1 - ε) log₂ x` is `o(x)`.  This is the part of `two-factors/README.md` that
needs the computer-assisted argument. -/
def TwoFactorLowerHalf : Prop :=
  ∀ ε > 0, Tendsto (fun x : ℕ =>
    ((#{n ∈ Icc 1 x | (g 2 n : ℝ) < (1 - ε) * Real.logb 2 x} : ℕ) : ℝ) / x) atTop (𝓝 0)

/-- **Reduction of the two-factor theorem to its lower half**: the lower half implies the
typical law (the upper half is `eventually_g_two_le`), hence also the average law. -/
theorem typicalLaw_of_lowerHalf (hL : TwoFactorLowerHalf) :
    TwoFactorTypicalLaw ∧ TwoFactorAverageLaw := by
  have hT : TwoFactorTypicalLaw := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hL ε hε) ?_ ?_
    · exact Eventually.of_forall fun x => by positivity
    · filter_upwards [eventually_g_two_le (ε / 2) (half_pos hε)] with x hx
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hsub : {n ∈ Icc 1 x | ε * Real.logb 2 x < |(g 2 n : ℝ) - Real.logb 2 x|} ⊆
          {n ∈ Icc 1 x | (g 2 n : ℝ) < (1 - ε) * Real.logb 2 x} := by
        intro n hn
        obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 hn
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hmem
        refine Finset.mem_filter.2 ⟨hmem, ?_⟩
        have hup := hx n h1 h2
        have hg : (0 : ℝ) ≤ g 2 n := by positivity
        rcases lt_abs.1 hlt with h | h
        · exfalso
          have hy : Real.logb 2 x < 0 := by
            by_contra hc; push Not at hc; nlinarith
          nlinarith
        · linarith
      exact_mod_cast Finset.card_le_card hsub
  exact ⟨hT, averageLaw_of_typicalLaw hT⟩

end Erdos400FactorialExcess


namespace Erdos400FactorialExcess

open Nat

/-- Sanity check of the definition: `g_1(n) = 0` for `n ≥ 1` (a single factorial `a! ∣ n!`
forces `a ≤ n`). -/
theorem g_one_eq_zero {n : ℕ} (hn : 1 ≤ n) : g 1 n = 0 := by
  obtain ⟨a, ha, hs⟩ := exists_attaining 0 n
  have := ha.le 0
  rw [max_eq_left hn] at this
  simp at hs
  omega

/-- Sanity check of the definition: `g_2(1) = 1` (only `1! · 1! ∣ 1!`). -/
theorem g_two_one : g 2 1 = 1 := by
  obtain ⟨a, ha, hs⟩ := exists_attaining 1 1
  have h0 := ha.le 0
  have h1 := ha.le 1
  have p0 := ha.1 0
  have p1 := ha.1 1
  simp [Fin.sum_univ_two] at hs h0 h1
  omega

/-- The two-factor lower bound from a single witness: if `a, b ≥ 1`, `a! b! ∣ n!` then
`a + b - n ≤ g₂(n)` (truncated subtraction is harmless here). -/
theorem le_g_two {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ! * b ! ∣ n !) :
    a + b - n ≤ g 2 n := by
  have := le_g_of_rep (h := 1) (e := a + b - n) ha hb (by simpa using hd)
  by_cases hab : n ≤ a + b
  · exact this (by omega)
  · omega

/-- `g_2(4) ≥ 1` via `3! · 2! ∣ 4!`. -/
example : 1 ≤ g 2 4 := le_g_two (a := 3) (b := 2) (n := 4) (by norm_num) (by norm_num) (by decide)

end Erdos400FactorialExcess
