import Conjectures.HarmonicOvershoots.Logarithmic
import Conjectures.HarmonicOvershoots.Product

/-!
# Harmonic overshoots

For integers `1 ≤ n ≤ m` let `S(n, m) = 1/n + 1/(n+1) + ⋯ + 1/m`, written `blockSum n m`. Let
`overshoot n` be `S(n, t) - 1` for the first `t ≥ n` with `S(n, t) ≥ 1`, and let `blockDist n` be
the minimum of `|S(n, m) - 1|` over all `m ≥ n`.

* `tendsto_rpow_mul_overshoot`: `n ^ (2 + δ) * overshoot n → ∞` for every `δ > 0`. This is the power
  bound asked for by Erdős and Graham.
* `tendsto_rpow_mul_blockDist`: the same for `blockDist`.
* `tendsto_log_mul_blockDist`: `n² (log n / log log n) ^ (2 + η) * blockDist n → ∞` for every
  `η > 0`.
* `box_theorem` and `product_theorem`: the subspace estimates over `ℚ(e)`.
* `no_second_term`: the obstruction to a prescribed second term, for numbers of `ℚ(e)`.
* `transcendental_exp_one`: the transcendence of `e`.

No theorem is assumed. The subspace estimate is proved with Siegel's lemma and a zero estimate for
Wronskians. The transcendence of `e` follows from the analytic estimates in Mathlib. The convergents
of `e` and Legendre's criterion for them are derived from explicit integrals.

The two theorems below state the harmonic results without the auxiliary definitions.
-/

namespace HarmonicOvershoots

open Filter

/-- **The Erdős–Graham power bound.** If `t n` is the first `m ≥ n` with `1/n + ⋯ + 1/m ≥ 1`, then
`n ^ (2 + δ) (1/n + ⋯ + 1/t(n) - 1)` tends to infinity for every `δ > 0`. -/
theorem erdos_graham_power_bound {t : ℕ → ℕ}
    (ht : ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | n ≤ m ∧ 1 ≤ ∑ k ∈ Finset.Icc n m, 1 / (k : ℝ)} (t n))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (2 + δ) * (∑ k ∈ Finset.Icc n (t n), 1 / (k : ℝ) - 1))
      atTop atTop := by
  refine (tendsto_rpow_mul_overshoot hδ).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [(ht n hn).unique (isLeast_firstIndex n)]
  rfl

/-- **The logarithmic bound.** For every `η > 0`, the product of `n² (log n / log log n) ^ (2 + η)`
and the least value of `|1/n + ⋯ + 1/m - 1|` over `m ≥ n` tends to infinity. The least value is
attained by `exists_blockDist_eq`. -/
theorem logarithmic_bound {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (Real.log n / Real.log (Real.log n)) ^ (2 + η) *
      ⨅ m : Set.Ici n, |∑ k ∈ Finset.Icc n (m : ℕ), 1 / (k : ℝ) - 1|) atTop atTop :=
  tendsto_log_mul_blockDist hη

/-- For every fixed `C` and `δ > 0`, eventually no block sum starting at `1/n` lies within
`C / n ^ (2 + δ)` of one. -/
theorem eventually_forall_lt_abs {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ m, n ≤ m →
      C < (n : ℝ) ^ (2 + δ) * |∑ k ∈ Finset.Icc n m, 1 / (k : ℝ) - 1| := by
  filter_upwards [(tendsto_rpow_mul_blockDist hδ).eventually_gt_atTop C] with n hn m hm
  exact hn.trans_le (mul_le_mul_of_nonneg_left (blockDist_le n m hm) (by positivity))

/-- The first overshoot from `1/3` is `13/140`. -/
theorem overshoot_three : overshoot 3 = 13 / 140 := by
  have h : firstIndex 3 = 7 := by
    refine (isLeast_firstIndex 3).unique ⟨⟨by norm_num, ?_⟩, ?_⟩
    · norm_num [blockSum, Finset.sum_Icc_succ_top]
    · rintro m ⟨h1, h2⟩
      by_contra hm
      have : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        norm_num [blockSum, Finset.sum_Icc_succ_top] at h2
  rw [overshoot, h]
  norm_num [blockSum, Finset.sum_Icc_succ_top]

/-- The least distance from one for sums starting at `1/3` is `1/20`, attained below one. -/
theorem blockDist_three : blockDist 3 = 1 / 20 := by
  have h6 : blockSum 3 6 = 19 / 20 := by norm_num [blockSum, Finset.sum_Icc_succ_top]
  have h7 : blockSum 3 7 = 153 / 140 := by norm_num [blockSum, Finset.sum_Icc_succ_top]
  have mono : ∀ a b, a ≤ b → blockSum 3 a ≤ blockSum 3 b := fun a b h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
      (fun _ _ _ => by positivity)
  refine le_antisymm ((blockDist_le 3 6 (by norm_num)).trans (by rw [h6]; norm_num [abs_le])) ?_
  obtain ⟨m, -, h, -⟩ := exists_blockDist_eq 3
  rw [h, le_abs]
  rcases le_or_gt m 6 with hm | hm
  · right; have := mono m 6 hm; linarith
  · left; have := mono 7 m hm; linarith

end HarmonicOvershoots
