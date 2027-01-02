import Conjectures.ErdosRevesOccupationCounts.Walk
import Conjectures.ErdosRevesOccupationCounts.Crossings
import Conjectures.ErdosRevesOccupationCounts.Kernels
import Conjectures.ErdosRevesOccupationCounts.Frequency
import Conjectures.ErdosRevesOccupationCounts.Model
import Conjectures.ErdosRevesOccupationCounts.Criterion
import Conjectures.ErdosRevesOccupationCounts.Statements

/-! # Sites visited exactly `r` times by a simple random walk on the line (partial formalization)

Written results: `results/erdos-revesz-occupation-counts/` (README, PROOF, CRITERION, BOUNDARY,
REVIEW). The walk is `S_n = ξ_0 + ⋯ + ξ_{n-1}` with independent fair signs (`W`, the product of fair
coins on `ℕ → Bool`), `L_n(x)` counts the visits at the times `0, …, n` and `f_r(n)` the sites with
exactly `r` visits.

Proved without hypotheses:

* `Walk`: range and parity; conservation `∑ r f_r(n) = n + 1` (`sum_mul_f`); `f_r(n) = 0` for
  `r > n + 1` and `f_{n+1}(n) = 0` for `n ≥ 1`; the cap bound `exists_small_level`; the README
  example `readme_example`; the change of visit convention `count_from_one`.
* `Crossings`: the deterministic Ray–Knight identities of PROOF §1 and §10 (`two_L_eq`,
  `up_sub_down`, `sum_c`, `B_eq_of_pos` = equation (4), `L_eq_middle`, `L_eq_outer`, `L_at_return`,
  `time_at_return`).
* `Kernels`: the kernels `P`, `Q` of (3) and (5) are stochastic; equation (9); the iterated generating
  functions of BOUNDARY §II and equation (6); the first part of equation (7) and the divergence of the return
  series of zero; the ratio monotonicity and the trial interval of §§9–10; the bridge atoms of §7.
* `Frequency`: the passage from a variance bound to the frequency of successful blocks
  (CRITERION §4), for arbitrary events on any probability space (`block_frequency`).
* `Model`: counting finite walks computes probabilities (CRITERION §1, `W_real_eq_count`);
  confinement `P(|S_t| < T, t ≤ n) ≥ cos(π/(2T))^n` (PROOF §10, `confinement`).
* `Criterion`: blocks, block tests, `p_j` as word fractions, the convergent half of the block
  frequency theorem and its threshold consequence, and `f_localTime_origin_pos`.

Proved from the variance estimate (1) of CRITERION §§2–3, which is not formalized and appears as
the explicit hypothesis `CriterionVarianceBound`: the divergent half of the block frequency
theorem (`block_frequency_theorem`) and the exact threshold formulas `limsup_criterion`,
`liminf_criterion`.

Not formalized (recorded as statements only, in `Statements`): PROOF Theorems 1–3 and the boundary
results of BOUNDARY.md. -/

open Finset

namespace ErdosRevesOccupationCounts

/-- Level zero is a junk value: infinitely many sites are unvisited, and `Set.ncard` of an infinite
set is `0`. The written pages exclude `r = 0`; statements quantified over all `r` are harmless. -/
theorem f_zero (ω : Steps) (n : ℕ) : f ω 0 n = 0 := by
  apply Set.Infinite.ncard
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have h := hM (show (max M n + 1 : ℤ) ∈ {x : ℤ | L ω n x = 0} from
    L_eq_zero_of_not_mem ω (by simp only [sites, mem_Icc]; omega))
  omega

/-- REVIEW, "Visit convention": on `0, 1, 0, 1` no site is visited once when time zero is counted,
and one site is visited once when only the times `1, 2, 3` are counted. -/
def reviewPath : Steps := fun i => decide (i % 2 = 0)

theorem review_visit_convention :
    f reviewPath 1 3 = 0 ∧
      {x : ℤ | ((Icc 1 3).filter fun t => S reviewPath t = x).card = 1}.ncard = 1 := by
  refine ⟨?_, ?_⟩
  · rw [f_eq_card reviewPath le_rfl]; decide
  · rw [count_from_one reviewPath (by norm_num) 1, f_eq_card _ le_rfl]; decide

/-- Conservation of visits on the README example at `n = 4`: `1·1 + 2·2 = 5`. -/
example : ∑ r ∈ Icc 1 5, r * f examplePath r 4 = 5 := sum_mul_f examplePath 4

end ErdosRevesOccupationCounts
