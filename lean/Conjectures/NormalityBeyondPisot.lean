import Conjectures.NormalityBeyondPisot.Criterion
import Conjectures.NormalityBeyondPisot.GreedyLaw
import Conjectures.NormalityBeyondPisot.GreedyIdentify
import Conjectures.NormalityBeyondPisot.BranchMain
import Conjectures.NormalityBeyondPisot.Host
import Conjectures.NormalityBeyondPisot.ErgodicComponents
import Conjectures.NormalityBeyondPisot.SpectralScenery
import Conjectures.NormalityBeyondPisot.SelfSimilar
import Conjectures.NormalityBeyondPisot.Examples

/-!
# Pointwise normality in arbitrary real bases

For real `b > 1` let `greedy b x = b x - ⌊b x⌋` and let `parry b` be the Rényi–Parry probability,
whose density on the unit interval is proportional to `∑ b^{-l} 1_{[0, T_b^l 1)}`. The main theorems
give conditions on a measure `μ` on the line under which, for each `C¹` diffeomorphism `f` of the
line, the orbit `T_b^k (f x)`, `k ≥ 1`, is distributed as `parry b` for `μ`-almost every `x`. No
arithmetic condition is imposed on `b` alone.

* `host_equidistribution`: `μ` is a `T_a`-ergodic probability on `[0, 1)` of positive entropy and
  `log a / log b` is irrational. `host_equidistribution_of_components` treats invariant probabilities
  whose ergodic components have positive entropy, and `joint_invariant_of_components` identifies
  the jointly invariant ones.
* `scenery_equidistribution`: `μ` is locally finite and generates a nontrivial distribution on which
  the magnification by `b` is ergodic. `ergodic_zoom_iff` and
  `scenery_equidistribution_of_spectrum` give the equivalent condition on the spectrum.
* `self_similar_equidistribution`: `μ` is an atomless self-similar probability with positive
  weights, and `log |r i| / log b` is irrational for some ratio `r i`.

The three common steps are the greedy cylinder facts (`joint_law_tendsto`, `eq_parry_of_entropy`),
the branch lemma (`Sampling.branch_lemma`) and the resampling criterion
(`resampling_criterion_const`, `resampling_criterion_cond`). The example of the Cantor probability
in base `3/2` is `cantor_three_halves`, and `cantor_equidistribution` below treats every independent base. No published theorem is assumed.
-/

namespace NormalityBeyondPisot

open MeasureTheory Filter Topology Set Real PisotRajchmanNormality
open BugeaudCantorSelfNormal (cantorLaw)

/-- **The Cantor probability in an arbitrary independent base.** If `log 3 / log b` is irrational
then almost every point of the middle-third Cantor set has a greedy orbit in base `b` distributed as
the Rényi–Parry probability, also after a `C¹` change of coordinates. -/
theorem cantor_equidistribution {b : ℝ} (hb : 1 < b) (hirr : Irrational (log 3 / log b)) {f : ℝ ≃ ℝ}
    (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 f.symm) :
    ∀ᵐ x ∂cantorLaw, Equidistributes (fun k => (greedy b)^[k] (f x)) (parry b) := by
  refine self_similar_equidistribution hb cantorLaw_selfSimilar ⟨0, ?_⟩ hf hf'
  have e : log |(1 / 3 : ℝ)| / log b = -(log 3 / log b) := by
    rw [log_abs, one_div, log_inv, neg_div]
  rw [e]
  exact hirr.neg

/-- Equidistribution gives the frequency of every measurable set whose boundary is Lebesgue null,
in particular of every interval, open, closed or half-open. -/
theorem frequency_of_null_frontier {b : ℝ} (hb : 1 < b) {x : ℕ → ℝ} (h : Equidistributes x (parry b))
    {A : Set ℝ} (hA : MeasurableSet A) (h0 : volume (frontier A) = 0) :
    Tendsto (fun N : ℕ => PisotRajchmanNormality.avg (fun k => A.indicator (1 : ℝ → ℝ) (x k)) N) atTop
      (𝓝 ((parry b).real A)) := by
  have hP := isProbabilityMeasure_parry hb
  have hac : parry b ≪ volume :=
    (parry_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous
  have h1 := h.tendsto_of_ae_continuousAt (F := A.indicator 1) (measurable_one.indicator hA) (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hac h0)] with y hy
      exact continuousOn_const.continuousAt_indicator hy) (C := 1) fun y => by
        by_cases hy : y ∈ A <;> simp [hy]
  rwa [integral_indicator_one hA] at h1

end NormalityBeyondPisot
