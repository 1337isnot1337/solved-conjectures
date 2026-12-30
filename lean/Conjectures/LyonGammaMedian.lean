import Conjectures.LyonGammaMedian.Middle
import Mathlib.Probability.Distributions.Gamma

/-!
# Lyon's conjecture on the median of the gamma distribution

Let `m(a)` be the median of the gamma distribution of shape `a > 0` and unit scale. The function
`A(a) = 2^{1/a} m(a) - a` is strictly decreasing on `(0, ∞)`.

The source is `results/lyon-gamma-median/PROOF.md`. The proof has three ranges.

* `0 < a ≤ 1/10`: `small_range`, analytic.
* `1/10 ≤ a ≤ 7`: `middle_range`, the criterion (7) `criterion` and an integer certificate with
  `4258` median brackets and `4256` cells, checked by kernel reduction (`certificate`).
* `7 ≤ a`: `large_range`, analytic.

The published theorems that the written proof cites are proved here too: Berg and Pedersen's
`0 < m'(a) < 1` and `m''(a) > 0`, and Chen and Rubin's `m(a) > a - 1/3` (`sub_third_lt_med`), with
`stirling_remainder` and the series `P_series` used by the certificate.

The certificate arithmetic is not that of `verify.py`: it uses fixed point integers of scale `2^80`
and its own truncation orders.
-/

namespace LyonGammaMedian

open Real Set MeasureTheory

/-- `med a` exists, is the only positive solution of `P(a, m) = 1/2`, where
`P(a, x) = (∫₀ˣ t^{a-1} e^{-t} dt) / Γ(a)`. -/
theorem existsUnique_median {a : ℝ} (ha : 0 < a) :
    ∃! m : ℝ, 0 < m ∧ (∫ t in (0:ℝ)..m, t ^ (a - 1) * exp (-t)) / Gamma a = 1 / 2 :=
  ⟨med a, ⟨med_pos ha, P_med ha⟩, fun _ h => eq_med ha h.1.le h.2⟩

/-- `m'(a)`, with `0 < m'(a) < 1` (Berg and Pedersen). -/
theorem median_deriv_bounds {a : ℝ} (ha : 0 < a) :
    DifferentiableAt ℝ med a ∧ 0 < deriv med a ∧ deriv med a < 1 := by
  have h := hasDerivAt_med ha
  rw [h.deriv]
  exact ⟨h.differentiableAt, med'_pos ha, med'_lt_one ha⟩

/-- `m''(a) > 0` (Berg and Pedersen). -/
theorem median_second_deriv_pos {a : ℝ} (ha : 0 < a) : 0 < deriv (deriv med) a := by
  have e : deriv med =ᶠ[nhds a] med' := by
    filter_upwards [Ioi_mem_nhds ha] with x hx using (hasDerivAt_med hx).deriv
  rw [e.deriv_eq, (hasDerivAt_med' ha).deriv]
  exact med''_pos ha

theorem median_strictConvexOn : StrictConvexOn ℝ (Ioi 0) med := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0)
    (fun a ha => (hasDerivAt_med ha).continuousAt.continuousWithinAt) (fun a ha => ?_)
  exact median_second_deriv_pos (interior_subset ha)

/-- `log v = g - log E / a`, where `v = e^{log 2 / a} m`. -/
lemma log_v {a : ℝ} (ha : 0 < a) : log (v a) = g a - log (E a (med a)) / a := by
  have m0 := med_pos ha
  have h := log_median ha
  have e : log (med a) = (log (Gamma (1 + a)) - log 2 - log (E a (med a))) / a := by
    rw [eq_div_iff ha.ne']; linarith
  unfold v g
  rw [log_mul (exp_pos _).ne' m0.ne', log_exp, e]
  ring

/-- `v'(a) < 1` for every `a > 0`. -/
theorem v'_lt_one {a : ℝ} (ha : 0 < a) : v' a < 1 := by
  rcases le_or_gt a (1 / 10) with h1 | h1
  · exact (small_range ha h1).trans (by norm_num)
  rcases le_or_gt a 7 with h7 | h7
  · exact middle_range h1.le h7
  · exact large_range h7.le

/-- `A'(a) < 0` for every `a > 0`. -/
theorem deriv_A_neg {a : ℝ} (ha : 0 < a) :
    DifferentiableAt ℝ (fun a => (2:ℝ) ^ (1 / a) * med a - a) a ∧
      deriv (fun a => (2:ℝ) ^ (1 / a) * med a - a) a < 0 := by
  have h : HasDerivAt A (v' a - 1) a := hasDerivAt_A ha
  change DifferentiableAt ℝ A a ∧ deriv A a < 0
  rw [h.deriv]
  exact ⟨h.differentiableAt, sub_neg.2 (v'_lt_one ha)⟩

/-- **Lyon's conjecture**: `a ↦ 2^{1/a} m(a) - a` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_lyon :
    StrictAntiOn (fun a => (2:ℝ) ^ (1 / a) * med a - a) (Ioi 0) := by
  change StrictAntiOn A (Ioi 0)
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun a => v' a - 1) (convex_Ioi 0)
    (fun a ha => (hasDerivAt_A ha).continuousAt.continuousWithinAt)
    (fun a ha => (hasDerivAt_A (interior_subset ha)).hasDerivWithinAt)
    (fun a ha => sub_neg.2 (v'_lt_one (interior_subset ha)))

/-- The same statement without the definition of `med`: it holds for every choice of medians. -/
theorem lyon_conjecture (m : ℝ → ℝ)
    (hm : ∀ a, 0 < a → 0 < m a ∧
      (∫ t in (0:ℝ)..m a, t ^ (a - 1) * exp (-t)) / Gamma a = 1 / 2) :
    StrictAntiOn (fun a => (2:ℝ) ^ (1 / a) * m a - a) (Ioi 0) := by
  have e : ∀ a ∈ Ioi (0:ℝ), m a = med a := fun a ha => eq_med ha (hm a ha).1.le (hm a ha).2
  intro a ha b hb hab
  simp only [e a ha, e b hb]
  exact strictAntiOn_lyon ha hb hab

/-- The same statement for Mathlib's gamma measure with shape `a` and rate `1`. -/
theorem lyon_conjecture_gammaMeasure (m : ℝ → ℝ)
    (hm : ∀ a, 0 < a → ProbabilityTheory.gammaMeasure a 1 (Iic (m a)) = 1 / 2) :
    StrictAntiOn (fun a => (2:ℝ) ^ (1 / a) * m a - a) (Ioi 0) := by
  have e : ∀ a ∈ Ioi (0:ℝ), m a = med a := fun a ha => eq_med_of_gammaMeasure ha (hm a ha)
  intro a ha b hb hab
  simp only [e a ha, e b hb]
  exact strictAntiOn_lyon ha hb hab

end LyonGammaMedian

namespace LyonGammaMedian

open Real Set Finset

/-- The written text says the Stirling remainder is *positive*. -/
lemma D2_eight_pos {z : ℝ} (hz : 0 < z) : 0 < D2 8 z := by
  have e : D2 8 z = (533203385 * z ^ 14 + 3732423695 * z ^ 13 + 13522734303 * z ^ 12 + 32614897783 * z ^ 11 + 57444290215 * z ^ 10 + 77207652795 * z ^ 9 + 80948409227 * z ^ 8 + 66815427641 * z ^ 7 + 43408774729 * z ^ 6 + 22001570085 * z ^ 5 + 8536196757 * z ^ 4 + 2451894445 * z ^ 3 + 491808317 * z ^ 2 + 61550489 * z ^ 1 + 3620617 * z ^ 0) / (510510*z ^ 17*(z + 1) ^ 17) := by
    have h1 : z + 1 ≠ 0 := by positivity
    have := hz.ne'
    unfold D2 S2
    simp only [sum_range_succ, sum_range_zero, stirlingCoeff]
    push_cast
    simp only [inv_pow]
    field_simp
    ring
  rw [e]; positivity

theorem stirling_remainder_pos {z : ℝ} (hz : 0 < z) : 0 < mu z - S 8 z := by
  have hD2 : ∀ t : ℝ, 0 < t → 0 < D2 8 t := fun t ht => D2_eight_pos ht
  have D1le : ∀ t : ℝ, 0 < t → D1 8 t ≤ 0 := fun t ht =>
    nonpos_of_deriv_nonneg (fun u hu => hasDerivAt_D1 8 hu) (fun u hu => (hD2 u hu).le)
      (tendsto_D1 8) ht
  have D1mono : StrictMonoOn (D1 8) (Ioi 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := D2 8) (convex_Ioi 0)
      (fun t ht => (hasDerivAt_D1 8 ht).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_D1 8 (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hD2 t (interior_subset ht))
  have D1neg : ∀ t : ℝ, 0 < t → D1 8 t < 0 := fun t ht => by
    have h1 : (0:ℝ) < t + 1 := by linarith
    exact (D1mono ht h1 (by linarith)).trans_le (D1le _ h1)
  have Danti : StrictAntiOn (D 8) (Ioi 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := D1 8) (convex_Ioi 0)
      (fun t ht => (hasDerivAt_D 8 ht).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_D 8 (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => D1neg t (interior_subset ht))
  have z1 : (0:ℝ) < z + 1 := by linarith
  have Dpos : 0 < D 8 z :=
    (D_nonneg_of_D2 (fun t ht => (hD2 t ht).le) z1).trans_lt (Danti hz z1 (by linarith))
  have next := (stirling_remainder z1).1
  have e : mu z - S 8 z = (mu (z + 1) - S 8 (z + 1)) + D 8 z := by
    unfold D; rw [← mu_sub hz]; ring
  linarith

/-- Small case: at shape `1` the median is `log 2`, so `A(1) = 2 log 2 - 1`. -/
theorem lyon_A_one : (2:ℝ) ^ (1 / (1:ℝ)) * med 1 - 1 = 2 * log 2 - 1 := by
  rw [med_one, div_one, rpow_one]

/-- The hypothesis of `lyon_conjecture_gammaMeasure` is satisfiable. -/
theorem exists_median_function :
    ∃ m : ℝ → ℝ, ∀ a, 0 < a → ProbabilityTheory.gammaMeasure a 1 (Iic (m a)) = 1 / 2 :=
  ⟨med, fun _ ha => gammaMeasure_med ha⟩

end LyonGammaMedian
