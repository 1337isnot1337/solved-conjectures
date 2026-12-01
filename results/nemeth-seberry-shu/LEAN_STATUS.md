# Németh–Seberry–Shu conjecture

**Status: partial Lean formalization.** Lean proves the uniform Fourier profile of the actual Gram determinant for all sufficiently large primes, dense row sums and allowed amplitudes. It also proves an exact Gamma-integral expression for the actual permanent. The uniform error bound between these quantities is still a proof obligation. The quadratic refinement needs that bound with a rate and a sharper Fourier construction.

## Checked statements

- [NemethSeberryShuCongruence.lean](../../lean/Conjectures/NemethSeberryShuCongruence.lean) defines the binary circulant with entries `1` precisely when `j - i ∈ S`, identifies its permanent with the number of supported permutations, constructs the translation-conjugation action, and identifies its fixed points with the support `S`. The prime-group orbit theorem then proves `permanent_modEq_card`: for every prime `p` and every subset `S` of `ZMod p`, the permanent is congruent to `S.card` modulo `p`.
- `card_eq_of_permanent_eq` proves that equal permanents have equal row sums when both row sums are less than `p`. `row_family_count` injects any family of distinct permanent values at different row sums into the actual finite set of all binary-circulant permanent values.
- [NemethSeberryShuCounting.lean](../../lean/Conjectures/NemethSeberryShuCounting.lean) proves the exact dense-row count and the reduction from uniform dense-row separation to eventual domination of every linear bound. In particular, `dense_family_count` gives the written proof's lower bound `M * (floor(2p/3) - ceil(p/3) + 1)`. `eventually_superlinear_of_dense_families` and `no_eventual_linear_bound_of_dense_families` have an explicit finite-family premise.

These statements quantify over all prime orders. The permanent is Mathlib's `Matrix.permanent`; the value set ranges over every binary support. The supported permutations use `i - σ(i) ∈ S`, matching Mathlib's permutation convention in the permanent sum. The fixed points are consequently translations by `-s`; this sign convention leaves the count `S.card` unchanged.

## Biased Fourier support construction

[Lean verifies the exact-cardinality support construction in §1](../../lean/Conjectures/NemethSeberryShuFourierSampling.lean).
It checks the inclusion probabilities, the exact Fourier means at every frequency,
the independent Bernoulli product, and the two-sided Hoeffding and union bounds.
For each allowed prime, row sum and amplitude, the same support has the prescribed
cardinality and simultaneous unnormalized Fourier error at most
$4\sqrt{p\log p}$. The three prescribed means are computed in
[`inclusionProbability_fourier`](../../lean/Conjectures/NemethSeberryShuFourierTarget.lean).
The [scoped receipt](../../docs/verification/lean-nss-fourier-spectral-20261124/receipt.json)
records the strict source check, full declaration audit and stock kernel replay.

The [spectral module](../../lean/Conjectures/NemethSeberryShuFourierSpectral.lean)
checks the orthogonality of the Fourier characters and proves that the sum
of squared unnormalized Fourier magnitudes is exactly $`p\,|S|`$.
It identifies the Fourier vectors as eigenvectors of the complexification
of `binaryCirculant S` with the support Fourier coefficients as eigenvalues.

## Determinant and permanent

- [Determinant](../../lean/Conjectures/NemethSeberryShuDeterminant.lean) proves that the row-normalized circulant is doubly stochastic, bounds the centered entries by $2/p$, and factors the real Gram determinant using the exact centered Fourier eigenvalues.
- [Logarithmic profile](../../lean/Conjectures/NemethSeberryShuProfile.lean) bounds the determinant profile error by the exceptional squared-modulus error plus the sum of bulk fourth powers. [Asymptotic reduction](../../lean/Conjectures/NemethSeberryShuAsymptoticReduction.lean) applies this estimate to the checked samples to prove `uniform_logDeterminant_profile` unconditionally.
- [Permanent expansion](../../lean/Conjectures/NemethSeberryShuPermanentExpansion.lean) proves the exact Gamma-integral identity behind Divoux–Wang's estimate by expanding Mathlib's `Matrix.permanent`. The profile module specializes it to the actual centered circulant and the same normalized log permanent used in the counting theorem.
- `UniformLogPermanentDeterminant` states the remaining uniform error estimate for dense circulants whose centered Fourier eigenvalues have modulus at most one half. Assuming that estimate, `eventually_superlinear_of_permanentDeterminant` proves that $V(p)/p$ tends to infinity along the primes and `no_eventual_linear_bound_of_permanentDeterminant` rules out the conjecture. The remaining estimate uses the rook-polynomial approximation and weighted Gamma-tail bounds in [Divoux–Wang, Section 3](https://arxiv.org/html/2610.23755v1#S3).

## Quadratic refinement

The [amplitude grid](../../lean/Conjectures/NemethSeberryShuQuadratic.lean) uses a uniform profile slope of at least $1/4096$. Given a uniform profile error of at most $C/p$, it produces a linearly growing family of distinct permanents at every dense row sum. Counting across those row sums gives `quadratic_lower_bound_of_fourier_and_permanentDeterminant` in the asymptotic reduction.

The two explicit hypotheses of that endpoint are `QuantitativeFourierProfiles` and `QuantitativeLogPermanentDeterminant`. The first requires the combined squared peak and bulk fourth-power error to be at most $C/p$. The second requires a uniform $D/p$ error between the normalized log permanent and the determinant. Both inputs still require Lean proofs. [Written quadratic refinement](../../docs/nss/quadratic-refinement.md).

## Source and credit

The formalization follows the repository's [written disproof](PROOF.md) and quadratic refinement. The congruence is the binary case of Brualdi and Newman's [Theorem 3.2](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p159_A1b.pdf). The original conjecture is due to Németh, Seberry and Shu; see their [1979 paper, p. 181](https://documents.uow.edu.au/~jennie/WEBPDF/071_1979.pdf). The repository's existing entry credits the disproof to Cinna Davis and GPT-6.2 Astra and records its external audit. This partial formalization makes no additional claim about priority. The unresolved formal dependency is the uniform asymptotic cited in [Divoux–Wang](https://arxiv.org/html/2610.23755v1#S3).

## Verification

[Current target audit and stock-kernel replay](verification/analytic/receipt.json). The audit covers the new endpoints and the complete local import closure.

### Earlier congruence and counting checkpoint

[Machine-readable receipt](../../docs/verification/lean-nemeth-seberry-shu-20261124/receipt.json). An independent review checked both modules against §3, including Mathlib’s permanent convention, the fixed-point sign, and the uniform dense-row quantifiers; no gap was found within this partial scope.

Target closure verification completed on **24 November 2026 at 16:30:34 UTC**, using Lean `v4.35.0` and the repository's pinned manifest. Both modules also passed with `-DautoImplicit=false -DwarningAsError=true`.

The unchanged repository all-owned declaration audit checked **49 declarations, including 37 theorem declarations**, across the two local modules and required all six endpoints listed below. It found only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The unchanged stock kernel replay checked the entire two-module local import closure. No `sorry`, `admit`, project-specific axioms, or native-evaluation axioms are used.

Required endpoints:

```text
NemethSeberryShu.permanent_modEq_card
NemethSeberryShu.card_eq_of_permanent_eq
NemethSeberryShu.row_family_count
NemethSeberryShu.dense_family_count
NemethSeberryShu.eventually_superlinear_of_dense_families
NemethSeberryShu.no_eventual_linear_bound_of_dense_families
```

Verified source SHA-256 values:

```text
NemethSeberryShuCongruence.lean
5f8d00d7d0dc9731c523b272c8e45abb9204d47566cd9ff82eb447988d5d2daa
NemethSeberryShuCounting.lean
9a86041e1e05cab7433e7827911675d1c3166607ebcb171f30194c917e061a12
```

The target checks do not assert that the full repository gate has run. Integration and repository-wide verification are recorded separately by the campaign maintainer.
