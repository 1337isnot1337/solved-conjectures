import Conjectures.Erdos124Powers.Basic
import Conjectures.Erdos124Powers.Covering
import Conjectures.Erdos124Powers.Window
import Conjectures.Erdos124Powers.Growth
import Conjectures.Erdos124Powers.Powers
import Conjectures.Erdos124Powers.Surplus
import Conjectures.Erdos124Powers.Paths
import Conjectures.Erdos124Powers.Prefix
import Conjectures.Erdos124Powers.Enumerate
import Conjectures.Erdos124Powers.Restriction

/-!
# Erdős 124 on sums of distinct powers (`results/erdos-124-powers`)

Partial formalization.  Proved in Lean:

* `prefixLemma : PrefixLemmaStatement` — the finite-prefix density lemma, parts 1–3
  (`prefix-density.md`).
* `labelSums_hasDensity` — for every finite `D` with all bases at least two and `σ(D) ≥ 1`, and
  every cutoff `s`, the labelled sums `P(D)` have a positive natural density, which is also a
  lower bound in every long interval (application of part 3; no gcd hypothesis).
* `two_parts_densities` — the positive densities `α_A, α_B` of `two-parts.md` exist.
* `labelSums_boundedGaps`, `surplus`, `total_upper` — bounded gaps and the surplus estimate.
* `cofinite_of_two_mem` — cofiniteness when `2 ∈ D` and `gcd(D) = 1` (README).
* `not_banachNull_of_gcd_ne_one` — the gcd hypothesis cannot be dropped.
* `labelSums_two`, `labelSums_dvd_of_powers_of_two`, `single_base_sigma` — `two-parts.md`.
* `refSurplus_ge`, `far_path`, `far_edges_unique`, `nearby_path` — `translations.md`.
* `boundedGaps_iff_overshoot`, `cover_of_overshoot`, `tail_gap_bound`, `quadratic_of_doubling`,
  `increment_bound`, `cover_translate_step`, `two_sqrt_le`, `sqrt_four_add_identity` —
  `quadratic-growth.md`, `product.md`.
* `exists_dense_shift`, `window_K_spec`, `windowLog_of_window` — `window.md`.
* `window_restriction` — the restriction (2) on counterexamples (`window.md`).

Stated but **not** proved (exact statements in `Basic.lean`): `DensityOneStatement`,
`TwoPartsStatement`, `QuadraticStatement`, `ProductStatement`, `WindowStatement`,
`WindowLogStatement`.
-/

namespace Erdos124Powers

/-- **The two densities of `two-parts.md` exist and are positive.** For any `A, B` with all bases at
least two and `σ(A), σ(B) ≥ 1` (disjointness is not needed), at every cutoff `s`, `P(A)` and `P(B)` have positive natural densities. -/
theorem two_parts_densities (A B : Finset ℕ) (s : ℕ) (hA : ∀ d ∈ A, 2 ≤ d)
    (hB : ∀ d ∈ B, 2 ≤ d) (hσA : 1 ≤ sigma A) (hσB : 1 ≤ sigma B) :
    ∃ αA αB : ℝ, 0 < αA ∧ 0 < αB ∧ HasNatDensity (labelSums A s) αA ∧
      HasNatDensity (labelSums B s) αB := by
  obtain ⟨αA, hA0, -, hAd, -⟩ := labelSums_hasDensity A s hA hσA
  obtain ⟨αB, hB0, -, hBd, -⟩ := labelSums_hasDensity B s hB hσB
  exact ⟨αA, αB, hA0, hB0, hAd, hBd⟩

end Erdos124Powers


namespace Erdos124Powers

open Finset Filter Topology

/-! ## Reviewer additions (Extra.lean) -/

/-- Sanity: the README example `D = {3,4,7}` has `σ(D) = 1`. -/
example : sigma {3, 4, 7} = 1 := by
  simp only [sigma]; rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]; norm_num

/-- Sanity: `D = {3,4,7}` satisfies every hypothesis of `DensityOneStatement` (nonvacuity). -/
example : (∀ d ∈ ({3, 4, 7} : Finset ℕ), 2 ≤ d) ∧ ({3, 4, 7} : Finset ℕ).gcd id = 1 ∧
    1 ≤ sigma {3, 4, 7} := by
  refine ⟨by decide, by decide, ?_⟩
  simp only [sigma]; rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]; norm_num

/-- Sanity: odd numbers are omitted from `P({2})` at cutoff one. -/
example : (1 : ℕ) ∉ labelSums {2} 1 ∧ (6 : ℕ) ∈ labelSums {2} 1 := by
  rw [labelSums_two]; decide

/-- Sanity: `{2,3}` at cutoff one is cofinite. -/
example : ∃ N : ℕ, ∀ n, N ≤ n → n ∈ labelSums {2, 3} 1 :=
  cofinite_of_two_mem _ _ (by decide) (by decide)

/-- The "in particular" of part 2 of the prefix lemma: `|P_n| / L_n → α`. -/
theorem prefix_card_tendsto (a : ℕ → ℕ) (c : ℕ) (ha : StandardSeq a) (hc : 0 < c)
    (hgap : ∀ᶠ n in atTop, a n ≤ S a n + c) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧
      Tendsto (fun n => ((prefixSums a n).card : ℝ) / (S a n + c : ℕ)) atTop (𝓝 α) := by
  obtain ⟨α, h0, h1, -, part2, -⟩ := prefixLemma a c ha hc hgap
  refine ⟨α, h0, h1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := part2 1 one_pos (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h : |(cnt a n 0 (S a n + c) : ℝ) / ((S a n + c : ℕ) : ℝ) - α| ≤ ε / 2 :=
    hN n 0 (S a n + c) hn (by push_cast; linarith) (by omega)
  rw [← card_prefix_eq_cnt a n c hc] at h
  rw [Real.dist_eq]
  push_cast at h ⊢
  linarith

/-- `window_restriction` without the limit as a hypothesis: the limit exists. -/
theorem window_restriction' (a : ℕ → ℕ) (c : ℕ) (ha : StandardSeq a) (hc : 0 < c)
    (hgap : ∀ n, a n ≤ S a n + c) :
    ∃ α : ℝ, Tendsto (fun n => ((prefixSums a n).card : ℝ) / (S a n + c : ℕ)) atTop (𝓝 α) ∧
      ∀ δ : ℝ, 0 < δ →
        (∀ M : ℝ, ∃ X : ℕ, ∀ x, X ≤ x → (α + δ) * x ≤ (allSums a ∩ Set.Iio x).ncard →
            M * x ≤ S a (cutIndex a x)) ∧
        (∃ C : ℝ, ∃ X : ℕ, ∀ x, X ≤ x → (α + δ) * x ≤ (allSums a ∩ Set.Iio x).ncard →
            (S a (cutIndex a x) : ℝ) ≤ C * x * Real.log x) := by
  obtain ⟨α, -, -, hα⟩ := prefix_card_tendsto a c ha hc (Eventually.of_forall hgap)
  exact ⟨α, hα, fun δ hδ => window_restriction a c ha hc hgap α hα δ hδ⟩

end Erdos124Powers
