# Source and verification record

**12 December 2026.** This is a written partial result for [issue 56](https://github.com/1337isnot1337/solved-conjectures/issues/56), continuing the [earlier spectral comparison](../real-radius/dense_spectral_comparison.md). The proof and calculations were developed with OpenAI Codex in Cinna Davis's project. There has been no independent mathematical review or Lean verification of this extension.

## Target

The statement used is [Cheon and Wanless, Conjecture 20, equation (18), p. 327](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=14), also recorded in [Lavi's maintained Minc list](https://yair-lavi.com/mincs-list/conjecture-20/index.html). It asks whether

```math
 4(\mathop{\mathrm{per}} A)^2 \ge
 \frac{n!}{n^n}\left(\mathop{\mathrm{per}}(AA^T)
      +\mathop{\mathrm{per}}(A^TA)+2\mathop{\mathrm{per}}(A^2)\right)
```

for every doubly stochastic $A$, with equality precisely at the constant matrix. We used the printed survey formulation. We did not inspect Gyires's original 1978 text. The problem compares a perfect assignment probability with the corresponding two-step probabilities. Its difficulty includes inputs that are almost decomposable into unequal pieces. A normalized Gram permanent can grow without bound there.

The [proof](README.md) gives a uniform comparison up to factors depending only on the sum-of-squares bound. It proves strictness away from the constant matrix under an additional small-entry hypothesis. No effective cutoff is claimed. Fixed rank implies bounded sum of squares since every singular value is at most one. Unbounded rank is allowed. A fixed sum-of-squares bound by itself does not imply the small-entry hypothesis, even in arbitrarily large order.

## Dependencies and distinction from earlier work

- [McCullagh](https://arxiv.org/abs/1205.5723) gives a determinant approximation under moderate deviations. [The earlier centered coefficient estimate and diffuse limit](../real-radius/hilbert_schmidt_limit.md) give the geometric coefficient bound used on the residual blocks, and strictness for the part with a fixed spectral gap. We use the coefficient bound even for a singleton or a block with large entries. Only the final use of the diffuse limit needs small entries.
- [The previous tree argument](../real-radius/dense_spectral_comparison.md) needs a fixed bound on $`n\max_{ij} A_{ij}`$ for its comparison theorem. We reuse its integer-table lower bound for arbitrary partitions with a bounded number of classes. That step uses [Sra, Theorem 2.1](https://suvrit.github.io/papers/gurvits-lower/gurvits-lower-v1.pdf). See also [Eriksson, Theorem 4, v1](https://airr.science/papers/ARR-2026-5P2KW45T778HQAJN/versions/v1/) on capacity reduction.
- [Kwok, Lau, Lee, Oveis Gharan and Trevisan, Lemma 3.1](https://arxiv.org/abs/1301.5584) motivates the step approximation. We prove the trace version needed here. We also reuse the [block diagonal majorization](../extremal-graphs/dense_maxima.md#permanent-upper-bound-from-a-partition).
- The diagonal correction in (1), assignment of columns to row classes allowing absent labels, and recovery of missing powers by conditional Gaussian variance allow arbitrary size ratios. This includes the regime of a vanishing spectral gap and entries much larger than $1/n$ simultaneously. The [rank-two argument](https://github.com/1337isnot1337/solved-conjectures/pull/1424) is a separate result for all entries at a particular rank.

## Bounded earlier-resolution search

On 12 December we searched for Gyires, Minc conjecture 20, the Gram and permanent ratio inequalities, the two-step matrix products and determinant estimates for permanents of doubly stochastic matrices with bounded Frobenius norm. We compared both permanent branches, issues and pull requests, including the previous approaches under [Minc](../). We found no proof of the unrestricted conjecture or of the comparison (1) for this range of inputs.

Relevant results include [McBee on order four and special families](https://hexagonmath.org/pdf/2612.00116v1), [Wang and Zhu on neighborhoods and mixtures](https://hexagonmath.org/pdf/2611.01267v1), [Goyal on structured matrices](https://github.com/dvgyl/math-and-theory/blob/8f1442ce2683f482365437b1ab0910f1e9a2a0d9/papers/mathematics/gyires/paper.tex) and [Schubr on the two-group case](https://doi.org/10.5281/zenodo.25030498). Bounds on rank, prescribed symmetry or proximity to the constant matrix do not impose or cover the general hypotheses of (1). The [aiXiv entry](https://aixiv.online/problems/gyiress-permanent-conjecture) still lists partial progress.

The search followed the [venue list](../../../docs/prior-art-venues.md). It included DataCite (Zenodo, figshare, ResearchGate and Valency), Crossref, arXiv, Hexagon, Palomar, the source and authors' pages, GitHub repository, issue and PR searches, Omega and its problem records, Principia Math, AI Math Results, Mathlib, formal-conjectures, open-math-agents, OpenAI's collection, mathdiscoveries, the graph-theory-AI collections, 10m-u, count-ex-machina, the Justin Sun Prize, aiXiv, Erdős and Ulam resources, Wikipedia and indexed social posts. There is no specific Erdős, OEIS or Kourovka number for this target. OpenAlex and Semantic Scholar rate-limited queries. Large GitHub trees were sometimes truncated, so we supplemented them with issue and PR queries. This is a bounded search with no claim of exhaustive citation coverage.

## Reproduction

From the research checkout with Python 3.12 and SymPy 1.12, run

```sh
python3 research/minc/gyires-transport/check.py
python3 research/minc/real-radius/verify_dense_spectral.py
```

The [first script](check.py) uses the [existing exact routines](../real-radius/verify_dense_spectral.py). It checks 32 rational partition examples, including ten with absent labels, and 432 factorial-normalized repeated-matrix moments. The second checks 40 weighted tree identities, 36 occupation identities, one full Gaussian contraction and 25 contingency counts. Both passed on the homelab. These checks illustrate finite identities used in the proof. They cannot verify the uniform constants or the limiting argument.

## Extension to a uniform small-entry theorem

The [second theorem](small-entries.md) removes the sum-of-squares restriction on the small-entry assertion and allows large entries with sufficiently small share of the sum of squares. In particular it handles a fixed degree beyond an unspecified absolute threshold in all orders. It assumes a small ratio of the sum of cubes to the sum of squares. This is a new partial result for the same question.

The [earlier diffuse estimate](../real-radius/diffuse_log_upper.md) treats growing Frobenius norm for the Gram comparison under a spectral condition, for example second singular value at most 0.95. The [overlap argument](../gyires-operator/overlap/README.md) treats some regular graphs of unbounded degree, with an additional restriction on codegrees. Neither condition is needed here. The older proof of a multicolumn estimate in [the zero-diagonal notes](../nov20-independent/inequalities/explicit_eventual_zero_diagonal.md#3-a-multicolumn-permanent-bound) is used as a lemma. The zero-diagonal minimum itself was [resolved separately](https://doi.org/10.5281/zenodo.24656924) and is not a discovery target.

We searched further for small-entry, spectral-gap and large-degree forms of Gyires, Gram permanents, covariance determinant bounds on counts, integer means of Poisson multinomial distributions and stable polynomial coefficient bounds. The additional searches included arXiv and indexed papers, DataCite, Hexagon and Palomar. We found no earlier result covering the new theorem. The [Lax representation](https://arxiv.org/abs/math/0304104) and the use of separate ternary representations in [the project stability proof](../finite-chord/stability.md) are inputs to the coefficient estimate. The scalar estimates are related to [Boistard, Lopuhaä and Ruiz-Gazen](https://arxiv.org/abs/1207.5654). The proof supplies the required uniform bounds directly, including small variances. The partition argument uses the elementary objective of squared-distance clustering with a cost per center. No algorithmic guarantee for finding an optimal partition is required.

In addition to the two scripts above, run

```sh
python3 research/minc/gyires-transport/check_counts.py
```

[The script](check_counts.py) passed on homelab for 16 determinant pencils, including noncommuting matrices and repeated eigenvalues, and 15 tests of the compression and Gaussian identities, including singular Gram matrices. Checks include both finite-difference identities for the inclusion probabilities, the entire conditional polynomial, its first two count moments, the Schur determinant and regularized covariance formulas. The asymptotic estimates are proved analytically.

Self-checks addressed compatibility of distinct ternary representations, the order of the entropy supremum and capacity infimum, the small-class removal argument, and summing over sets of revealed Gaussian coordinates without assuming independence after adaptive selection. The large covariance eigenvalue estimate separates the largest one before summing thresholds. There has been no independent mathematical review or Lean verification.
