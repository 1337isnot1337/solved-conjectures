# Németh–Seberry–Shu conjecture

The 1979 conjecture predicted only $O(p)$ distinct permanent values among all binary circulants of prime order $p$. The proof gives $V(p)\ge cp^2$ for some absolute $c>0$ and all sufficiently large primes, so $V(p)/p\to\infty$. It counts across row sums close to $p$. It does not settle the separate Resta–Sburlati conjecture for a fixed sparse row sum.

[Yair Lavi’s entry for Minc Conjecture 27](https://yair-lavi.com/mincs-list/conjecture-27/index.html) credits Cinna Davis and GPT-6.2 Astra for the 20 November disproof and its quadratic refinement. The entry reports an independent check and distinguishes the question with a fixed number of ones per row. It describes the November arguments, which are separate from the current Lean proof.

**Related permanent estimates.** [Peter McCullagh](https://arxiv.org/pdf/1205.5723#page=4) stated the determinant approximation with an $`O(1/n)`$ logarithmic error for moderate-deviation sequences. [Andrea Ottolini and Shannon Starr, p. 3](https://arxiv.org/pdf/2605.25274v3#page=3) explain why the passage from individual coefficients to the determinant requires control of the remainder.

After the [20 November counting argument](https://github.com/1337isnot1337/solved-conjectures/commit/1c3524d2454e376b466b7ee5f270d1a3def6729c), Dilan Steven Mejia gave a first correction with uniform $`O(n^{-2})`$ remainder for doubly stochastic matrices with entries $`O(1/n)`$ and a fixed singular gap. See [the queens paper, pp. 56–58](https://doi.org/10.5281/zenodo.24476033) and [the Latin rectangle paper, Lemma A.7](https://doi.org/10.5281/zenodo.24596541). [Brice Pouly, Theorem 1.1](https://hexagonmath.org/pdf/2612.02156v1#page=2) gives a relative $`O(1/n)`$ error with an averaged third-moment bound and a fixed singular gap. These estimates cover the dense analytic step. Counting distinct values also requires constructing and separating the binary circulants.

- [Proof, checked in Lean](PROOF.md)
- [Original written disproof](../../docs/nss/original-disproof.md)
- [Lean bound on weighted counts of numbered cores](../../lean/Conjectures/NemethSeberryShuCoreCountBounds.lean) for the middle-density refinement by OpenAI Codex and Cinna Davis. It converts a count of numbered encodings into the weighted majorant.
- [Lean cardinality of numbered core encodings](../../lean/Conjectures/NemethSeberryShuCoreEncoding.lean) retains the vertex factorial in the middle-density refinement by OpenAI Codex and Cinna Davis.
- [Per-row quadratic refinement](../../docs/nss/quadratic-refinement.md) and [longer manuscript](../../docs/nss/manuscript.md)
- [Lean core summation bound](../../lean/Conjectures/NemethSeberryShuCoreSum.lean) for the low-degree graph count in the middle-density refinement of OpenAI Codex and Cinna Davis
- [Lean Fourier path bound](../../lean/Conjectures/NemethSeberryShuRookPath.lean) and [weighted centered coefficient bound](../../lean/Conjectures/NemethSeberryShuWeightedCoefficient.lean) for the middle-density refinement by OpenAI Codex and Cinna Davis
- [Lean high-degree rook tail bound](../../lean/Conjectures/NemethSeberryShuGaussianTail.lean) for the same refinement, using Fourier phase averages and exponential moments
- [Lean rook coefficient decomposition](../../lean/Conjectures/NemethSeberryShuCoreDecomposition.lean) for the middle-density refinement by OpenAI Codex and Cinna Davis. It separates the pairing contribution from components that meet a vertex of degree at least three.
- [Lean partition into degree-two paths](../../lean/Conjectures/NemethSeberryShuCorePaths.lean) identifies the paths of each rook core in the middle-density refinement by OpenAI Codex and Cinna Davis.
- [Lean reconstruction of numbered cycle orders](../../lean/Conjectures/NemethSeberryShuCoreCycleWords.lean) for the rook count in the middle-density refinement by OpenAI Codex and Cinna Davis
- [Literature check](../../docs/nemeth-seberry-shu-status-search.md)
- [Finite sanity-check script](../../docs/nss/sanity_check.py)
- [Research issue #54](https://github.com/1337isnot1337/solved-conjectures/issues/54)
- [Lean reduction to the low-degree core sum](../../lean/Conjectures/NemethSeberryShuCoreComparison.lean) combines the inverse-order tail bounds and the low-degree comparison for the middle-density refinement by OpenAI Codex and Cinna Davis.
- [Lean bounds on the circulant pairing series](../../lean/Conjectures/NemethSeberryShuMiddlePairing.lean) for the middle-density refinement of OpenAI Codex and Cinna Davis

**Verification:** [Lean checks every step of the proof](FORMALIZATION.md), including the quadratic lower bound. For the per-row bound for every row sum between $p/3$ and $2p/3$ in the written refinement ([#1191](https://github.com/1337isnot1337/solved-conjectures/issues/1191)), [fourth-moment concentration](../../lean/Conjectures/NemethSeberryShuFourthMoment.lean), [12-sector antipodal swaps](../../lean/Conjectures/NemethSeberryShuAntipodalSwap.lean), and [quantitative Fourier profiles](../../lean/Conjectures/NemethSeberryShuQuantitativeFourier.lean) prove `QuantitativeFourierProfiles` in Lean (`quantitativeFourierProfiles`), and [centered Gamma Taylor bounds](../../lean/Conjectures/NemethSeberryShuGammaTaylor.lean) prove the $`\mathop{\mathrm{Gamma}}(n+1,1)`$ inverse moments, Cramér tail bounds outside $`[3/4,5/4]`$, and the centered second-order Taylor permanent reduction (`normalized_permanent_centered_taylor_error`; [combined import](../../lean/Conjectures/NemethSeberryShuDenseRefinement.lean)). [Lean proves the middle-density refinement by OpenAI Codex and Cinna Davis](../../lean/Conjectures/NemethSeberryShuCoreInjection.lean) through `quantitativeLogPermanentDeterminant`, `uniformLogPermanentDeterminant`, and the per-row count `dense_permanent_families`. **★ Outside confirmation:** [Yair Lavi's Conjecture 27 page](https://yair-lavi.com/mincs-list/conjecture-27/index.html) now lists this conjecture as disproved, credits Cinna Davis and GPT-6.2 Astra, and records an independent audit finding no gap in the disproof and its quadratic lower bound (20 November 2026). This is an external mathematical check, not journal peer review. The finite checks are not part of the asymptotic proof.

The [Lean bound on factorial rook weights](../../lean/Conjectures/NemethSeberryShuMiddleWeights.lean) controls the low-degree weights in the middle-density refinement. [Combined verification](FORMALIZATION.md#middle-density-per-row-theorem).

Run from the repository root:

```bash
python3 docs/nss/sanity_check.py --output /tmp/nss-sanity-results.json
```

## Prove2Me submissions

- [Quadratic lower bound on distinct permanent values](../../integrations/prove2me/missions/nemeth-seberry-shu-permanent-values/goal.lean) · [Lean port](../../integrations/mission-proofs/live/nemeth-seberry-shu-permanent-values.lean) · [@vincentmele](https://prove2.me/submissions/4a833414-f34b-46c2-a3d6-96f01732a32e) · 2026-12-21. Cinna Davis formalized the disproof by OpenAI Codex and Cinna Davis. OpenAI Codex and Cinna Davis found the disproof and quadratic refinement. Cinna Davis formalized the proof, using the Brualdi–Newman congruence. Ricardo Pinho contributed related circulant lemmas. @vincentmele ported the proof and identified the Fin and ZMod definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/NemethSeberryShu.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
