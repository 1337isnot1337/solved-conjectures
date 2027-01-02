import Conjectures.MubayiInitialInterval.Fill
import Conjectures.MubayiInitialInterval.Threshold

/-!
# An initial interval of Turán densities and non-jumps

Mubayi asked whether, for every uniformity `r ≥ 5`, all numbers from `α_r = r! / r^r` up to one are
non-jumps. This file proves the initial-interval theorem of `results/mubayi-initial-interval`:
one relative length `η > 0` works for every `r ≥ 5`.

The proof is unconditional. It includes the parts of the work of Gu and of Li and Liu on which the
written proof relies:

* `Transfer`: blow-ups, Turán densities of families, non-jumps, and passage to larger uniformities;
* `Scalar`, `Comp`, `Tree`, `Reader`, `List`: the cubic components on caterpillar trees, their
  scalar recursion, and the maximum of the weighted list of components;
* `Graph`: the simple 5-graph with the exchanged pairs, and its edge polynomial;
* `Cycle`, `Outer`, `Localize`: the estimates at weightings with value above one;
* `Value`, `Realize`, `Fill`: the optimization problem, its realization by finite 5-graphs, and the
  overlapping intervals of values;
* `Threshold`: Erdős's theorem that `α_r` is the first possible positive Turán density.
-/

open Erdos1075UniformityFour (IsJump)

namespace MubayiInitialInterval

/-- **Initial interval theorem.** There is an absolute `η > 0` such that for every `r ≥ 5` each
point of `[α_r, (1 + η) α_r]` is the Turán density of a family of `r`-graphs and is not a jump. -/
theorem initial_interval : ∃ η : ℝ, 0 < η ∧ ∀ r : ℕ, 5 ≤ r →
    ∀ z ∈ Set.Icc (alpha r) ((1 + η) * alpha r), IsTuranDensity r z ∧ ¬ IsJump r z := by
  obtain ⟨ε, hε, h⟩ := five_dense
  exact ⟨ε / 2, half_pos hε, interval_transfer hε h⟩

/-- `α_r` is the least positive Turán density of a family of `r`-graphs. -/
theorem alpha_isLeast {r : ℕ} (hr : 0 < r) :
    IsLeast {x : ℝ | 0 < x ∧ IsTuranDensity r x} (alpha r) := by
  refine ⟨⟨?_, ?_⟩, fun x hx => alpha_le_of_isTuranDensity hr hx.2 hx.1⟩
  · have : (0:ℝ) < r := by exact_mod_cast hr
    have : (0:ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
    unfold alpha; positivity
  · simpa using isTuranDensity_of_approx hr zero_le_one fun x hx => single_edge hr hx

end MubayiInitialInterval

/-! ## Further consequences -/

namespace MubayiInitialInterval

open Filter Topology

/-- Turán densities accumulate from above at each point of the initial interval. Thus every such
point is a non-jump also in the sense of the spectrum of Turán densities. -/
theorem initial_interval_accumulation : ∃ η : ℝ, 0 < η ∧ ∀ r : ℕ, 5 ≤ r →
    ∀ z ∈ Set.Icc (alpha r) ((1 + η) * alpha r), ∀ δ > 0, ∃ z' ∈ Set.Ioo z (z + δ),
      IsTuranDensity r z' := by
  obtain ⟨η, hη, h⟩ := initial_interval
  refine ⟨η / 2, half_pos hη, fun r hr z hz δ hδ => ?_⟩
  have ha : 0 < alpha r := (alpha_isLeast (by omega : 0 < r)).1.1
  have hm : 0 < min δ (η / 2 * alpha r) := lt_min hδ (by positivity)
  have h1 := min_le_left δ (η / 2 * alpha r)
  have h2 := min_le_right δ (η / 2 * alpha r)
  have h3 := hz.1
  have h4 := hz.2
  exact ⟨z + min δ (η / 2 * alpha r) / 2, ⟨by linarith, by linarith⟩,
    (h r hr _ ⟨by linarith, by linarith⟩).1⟩

/-- For `r ≥ 5` the number `α_r` is a non-jump. -/
theorem alpha_not_isJump {r : ℕ} (hr : 5 ≤ r) : ¬ IsJump r (alpha r) := by
  obtain ⟨η, hη, h⟩ := initial_interval
  have ha : 0 < alpha r := (alpha_isLeast (by omega : 0 < r)).1.1
  exact (h r hr _ ⟨le_rfl, by nlinarith⟩).2

/-- Turán densities lie in `[0, 1]`. -/
theorem IsTuranDensity.mem_Icc {r : ℕ} {x : ℝ} (h : IsTuranDensity r x) : x ∈ Set.Icc (0:ℝ) 1 := by
  classical
  obtain ⟨𝓕, -, hl⟩ := h
  refine ⟨ge_of_tendsto' hl fun n => by positivity, le_of_tendsto' hl fun n => ?_⟩
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have : ex r 𝓕 n ≤ n.choose r := by
    unfold ex
    refine Finset.sup_le fun F hF => ?_
    have h1 : F ⊆ Finset.powersetCard r Finset.univ := fun e he =>
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hF).2.1 e he⟩
    simpa using Finset.card_le_card h1
  exact_mod_cast this

end MubayiInitialInterval
