import Conjectures.NemethSeberryShuQuantitativeFourier
import Conjectures.NemethSeberryShuGammaTaylor

/-!
# Dense-row refinement components for Németh–Seberry–Shu (`#1191`)

Umbrella module exporting the newly formalized dense-row `[p/3, 2p/3]`
refinement components for the disproof and quadratic lower bound of Cinna Davis
and GPT-6.2 Astra (`docs/nss/quadratic-refinement.md`):

- `NemethSeberryShu.quantitativeFourierProfiles`: unconditional proof of
  `QuantitativeFourierProfiles` via fourth-moment Bernoulli concentration,
  exact-cardinality support repair, and 12-sector antipodal swaps.
- `NemethSeberryShu.quantitative_logDeterminant_profile`: unconditional `O(1 / p)`
  convergence of `logDeterminantCorrection` to `permanentLogProfile` uniformly
  across all dense row sums `p/3 ≤ k ≤ 2p/3` and `a ∈ [1/24, 1/12]`.
- `NemethSeberryShu.dense_families_of_quantitative_permanentDeterminant`:
  single-hypothesis reduction of the linear-per-row permanent bound on
  `denseRowSums p` to `QuantitativeLogPermanentDeterminant`.
- `NemethSeberryShu.gamma_inverse_first_moment`,
  `NemethSeberryShu.gamma_inverse_variance`,
  `NemethSeberryShu.gamma_tail_probability_le`, and
  `NemethSeberryShu.normalized_permanent_centered_taylor_error`: exact
  `Gamma(n + 1, 1)` inverse moments, exponential Cramér tail bounds outside
  `[3/4, 5/4]`, and the centered second-order Taylor reduction for
  `Matrix.permanent` of `B + J / n`.
-/
