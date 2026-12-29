import Conjectures.BbkNonnegativeNumerators.LargeA
import Conjectures.BbkNonnegativeNumerators.SmallA

/-!
# Nonnegative numerators for the q-products of Banerjee, Bringmann and Keith

Conjecture 5.4 of K. Banerjee, K. Bringmann and W. J. Keith, *On a conjecture of Andrews and
Bachraoui* (arXiv:2601.04014v1): for all `k ≥ 1` and `n ≥ 0`,
`G k n = (q^(2k-1); q^2)_n / (q; q^2)_(n+1)` is a sum `∑_{j=0}^n z_j(q) / (1 - q^(2j+1))` with
polynomials `z_j` that have nonnegative integer coefficients (`HasNonnegNumerators k n`). The
written proof is `results/bbk-nonnegative-numerators/PROOF.md`. It derives this statement, its Theorem 3,
from its Theorem 4: for `1 ≤ a < b` the series
`P a b = ∏_{j=1}^{a-1} (1 - q^(2b+1+2j)) / ∏_{j=1}^a (1 - q^(2j+1))` is a sum
`∑_{j=1}^a w_j(q) / (1 - q^(2j+1))` of the same kind (`Split a (P a b)`).

Proved without hypotheses:

* `split_of_large`: Theorem 4 if `2 a ^ 2 + a ≤ 2 b + 3`;
* `split_of_le_fifteen`: Theorem 4 if `a ≤ 15`;
* `hasNonnegNumerators_of_small`, `hasNonnegNumerators_of_large`: the corresponding cases of
  Theorem 3;
* Lemma 1 (`lemma_1`), Lemma 2 (`lemma_2`) and Proposition 3 (`proposition_3`).

`split_of_estimates` and `hasNonnegNumerators_of_estimates` are Theorems 3 and 4 in full, under two
hypotheses that are not proved here: the finite computation `FiniteCheck` for `16 ≤ a ≤ 80`, and the
estimates `FirstProofEstimates` of the proof of Conjecture 5.2 for `a ≥ 81`.
-/

namespace BbkNonnegativeNumerators

open Finset

/-- The finite computation for `16 ≤ a ≤ 80`: the hypotheses of Proposition 3 hold for all `b > a`
with `2 b + 3 < 2 a ^ 2 + a`. All these `b` are less than `a ^ 2 + 3 a`, the range of the programs
of the written proof. -/
def FiniteCheck : Prop :=
  ∀ a b : ℕ, 16 ≤ a → a ≤ 80 → a < b → 2 * b + 3 < 2 * a ^ 2 + a →
    (∀ m ≤ (a - 1) * (b - 1), 0 ≤ y a b m) ∧
      ∀ t ≤ 2, 2 * ∑ d ∈ (Delta a).erase 3, Phi a b d + tau a ≤ y a b ((a - 1) * (b - 1) - t)

/-- **Theorem 4, conditional** on the finite computation for `16 ≤ a ≤ 80` and on the estimates of
the first proof for `a ≥ 81`. -/
theorem split_of_estimates (hfin : FiniteCheck)
    (hest : ∀ a b : ℕ, 81 ≤ a → a < b → b ≤ a ^ 2 + 3 * a - 1 → FirstProofEstimates a b)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : Split a (P a b) := by
  rcases Nat.lt_or_ge (2 * b + 3) (2 * a ^ 2 + a) with h | h
  swap
  · exact split_of_large ha h
  rcases Nat.lt_or_ge a 16 with h1 | h1
  · exact split_of_le_fifteen ha (by omega) hab
  rcases Nat.lt_or_ge a 81 with h2 | h2
  · obtain ⟨hy, hc⟩ := hfin a b h1 (by omega) hab h
    exact proposition_3 ha (by omega)
      ((show 2 ≤ 15 * 16 by norm_num).trans (Nat.mul_le_mul (by omega) (by omega))) hy hc
  · exact split_of_firstProofEstimates h2 hab (hest a b h2 hab (by omega))

/-- **Theorem 3 (Conjecture 5.4), conditional** on the same two hypotheses. -/
theorem hasNonnegNumerators_of_estimates (hfin : FiniteCheck)
    (hest : ∀ a b : ℕ, 81 ≤ a → a < b → b ≤ a ^ 2 + 3 * a - 1 → FirstProofEstimates a b)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : HasNonnegNumerators k n := by
  rcases Nat.lt_or_ge n k with h | h
  · exact hasNonnegNumerators_of_split h fun a b h1 _ h3 _ => split_of_estimates hfin hest h1 h3
  · rcases Nat.eq_or_lt_of_le hk with rfl | hk
    · exact hasNonnegNumerators_one n
    · exact hasNonnegNumerators_of_split' hk h fun a b h1 _ h3 _ =>
        split_of_estimates hfin hest h1 h3

/-- **Theorem 3 for `n ≤ 15` or `k ≤ 16`**, without any hypothesis. -/
theorem hasNonnegNumerators_of_small {k n : ℕ} (hk : 1 ≤ k) (h : n ≤ 15 ∨ k ≤ 16) :
    HasNonnegNumerators k n := by
  rcases Nat.lt_or_ge n k with h' | h'
  · exact hasNonnegNumerators_of_split h' fun a b h1 h2 h3 _ =>
      split_of_le_fifteen h1 (by omega) h3
  · rcases Nat.eq_or_lt_of_le hk with rfl | hk
    · exact hasNonnegNumerators_one n
    · exact hasNonnegNumerators_of_split' hk h' fun a b h1 h2 h3 _ =>
        split_of_le_fifteen h1 (by omega) h3

/-- **Theorem 3 if one parameter is large compared with the square of the other**, without any
hypothesis: `k ≥ n ^ 2 + (n - 1) / 2`, or `2 ≤ k ≤ n` and
`n ≥ (k - 2) ^ 2 + (k - 2) / 2 - 5 / 2`. -/
theorem hasNonnegNumerators_of_large {k n : ℕ}
    (h : n + 1 ≤ k ∧ 2 * n ^ 2 + n ≤ 2 * k + 1 ∨
      2 ≤ k ∧ k ≤ n ∧ 2 * (k - 2) ^ 2 + (k - 2) ≤ 2 * n + 5) :
    HasNonnegNumerators k n := by
  rcases h with ⟨h, h'⟩ | ⟨hk, h, h'⟩
  · refine hasNonnegNumerators_of_split h fun a b h1 h2 _ h4 => split_of_large h1 ?_
    have := Nat.pow_le_pow_left h2 2
    omega
  · refine hasNonnegNumerators_of_split' hk h fun a b h1 h2 _ h4 => split_of_large h1 ?_
    have := Nat.pow_le_pow_left h2 2
    omega

open Finset

/-- **Theorem 3 for `n ≤ 15` or `k ≤ 17`**, without any hypothesis. The case `k = 17` uses
`G 17 16 = G 18 15`. -/
theorem hasNonnegNumerators_of_small' {k n : ℕ} (hk : 1 ≤ k) (h : n ≤ 15 ∨ k ≤ 17) :
    HasNonnegNumerators k n := by
  by_cases h1 : n ≤ 15 ∨ k ≤ 16
  · exact hasNonnegNumerators_of_small hk h1
  obtain rfl : k = 17 := by omega
  rcases Nat.lt_or_ge n 17 with h2 | h2
  · obtain rfl : n = 16 := by omega
    rw [hasNonnegNumerators_iff, G_symm 15 16]
    exact (hasNonnegNumerators_iff.1
      (hasNonnegNumerators_of_small (by norm_num) (Or.inl le_rfl))).mono (odds_mono (by norm_num))
  · exact hasNonnegNumerators_of_split' (by norm_num) h2 fun a b h1 h2 h3 _ =>
      split_of_le_fifteen h1 (by omega) h3

theorem coeff_geom_nonneg {d : ℕ} (hd : d ≠ 0) (m : ℕ) : 0 ≤ PowerSeries.coeff m (geom d) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h := congrArg (PowerSeries.coeff m) (one_sub_mul_geom hd)
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one] at h
    have h3 : (0 : ℤ) ≤ if m = 0 then 1 else 0 := by split_ifs <;> norm_num
    split_ifs at h with h1
    all_goals first
      | have := ih (m - d) (by omega)
        omega
      | omega

/-- Conjecture 5.1 of the source follows from Theorem 3 for each pair `(k, n)`: all coefficients of
`G k n` are nonnegative. -/
theorem HasNonnegNumerators.coeff_nonneg {k n : ℕ} (h : HasNonnegNumerators k n) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (G k n) := by
  obtain ⟨z, hz, h⟩ := h
  rw [h, map_sum]
  refine sum_nonneg fun j _ => ?_
  rw [PowerSeries.coeff_mul]
  refine sum_nonneg fun x _ => mul_nonneg ?_ (coeff_geom_nonneg (by omega) _)
  rw [Polynomial.coeff_coe]
  exact hz j _

/-- The numerators must depend on `n`: already for `k = 1` and `n = 0, 1` no polynomials `z_0, z_1`
with nonnegative coefficients serve both values of `n`. -/
theorem not_uniform_numerators : ¬ ∃ z : ℕ → Polynomial ℤ, (∀ j i, 0 ≤ (z j).coeff i) ∧
    ∀ n ≤ 1, G 1 n = ∑ j ∈ range (n + 1), (z j : PowerSeries ℤ) * geom (2 * j + 1) := by
  rintro ⟨z, hz, h⟩
  have h0 := h 0 (by norm_num)
  have h1 := h 1 le_rfl
  rw [sum_range_succ, ← h0, G_one, G_one] at h1
  have c1 : PowerSeries.coeff 1 (geom 1) = 1 := by
    have e := congrArg (PowerSeries.coeff 1) (one_sub_mul_geom one_ne_zero)
    have e' := congrArg (PowerSeries.coeff 0) (one_sub_mul_geom one_ne_zero)
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one] at e e'
    norm_num at e e'
    omega
  have c3 : PowerSeries.coeff 1 (geom 3) = 0 := by
    have e := congrArg (PowerSeries.coeff 1) (one_sub_mul_geom three_ne_zero)
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one] at e
    norm_num at e
    omega
  have hn : 0 ≤ PowerSeries.coeff 1 ((z 1 : PowerSeries ℤ) * geom 3) := by
    rw [PowerSeries.coeff_mul]
    refine sum_nonneg fun x _ => mul_nonneg ?_ (coeff_geom_nonneg three_ne_zero _)
    rw [Polynomial.coeff_coe]
    exact hz 1 _
  have e := congrArg (PowerSeries.coeff 1) h1
  rw [map_add] at e
  norm_num at e
  rw [c1, c3] at e
  omega

end BbkNonnegativeNumerators
