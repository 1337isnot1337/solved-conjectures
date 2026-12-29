# Non-bent components of quadratic APN maps

**Written theorem with finite checks.** Cinna Davis directed the research. Codex developed and checked the argument. No independent mathematical review or external refereeing has been performed.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the preliminary facts in Section 1, except for the reduction to a sequence, and the bound $`|N_F|\ge2^m-1`$. The stronger bound in the main theorem is stated in Lean. Its proof remains entirely written.

For a quadratic almost perfect nonlinear (APN) map $`F:\mathbb F_2^{2m}\to\mathbb F_2^{2m}`$, let $`N_F`$ consist of the nonzero linear functionals $`b`$ for which $`b\circ F`$ is not bent. Here a bent Boolean function has all Walsh coefficients of absolute value $`2^m`$. For every $`m\ge2`$, with $`c=2^{-21}`$, we obtain

```math
|N_F|\ge c\,m2^m.
```

In particular, the ratio of the minimum count to the square root of the input size tends to infinity. This answers the asymptotic question in [#1761](https://github.com/1337isnot1337/solved-conjectures/issues/1761).

[Open Problem VI.2](https://arxiv.org/pdf/2510.12008v3#page=13) asked for an improvement to an earlier bound. [Deryck](https://maximederyck.be/assets/Cryptography%20meets%20Finite%20Geometry.pdf) and [Rowen at Studio Quire](https://github.com/studio-quire/findings/blob/e56267363312834281aa6634d2108c622455086d/bent-components-rm.md) already obtained improvements. The new result rules out every fixed multiple of $`2^m`$ as an upper bound along an infinite sequence. The optimal order and the classification of possible Walsh spectra remain open. This is an unranked strengthening.

## Argument

A small number of non-bent masks would force many of their polar forms to have radicals of nearly half the input dimension. The mask set, with zero included, is the support of a binary polynomial of degree at most $`m`$. Slicing that support by random linear equations forces the large radicals to occur densely on an affine flat. In that flat the disjointness of the radicals makes a family of matrices close to projections. Counting equal images along edges of a graph gives incompatible estimates for the rank of an alternating form. The explicit constant uses [Lampert’s quantitative estimate for trilinear forms](https://arxiv.org/pdf/2404.19704v2#page=2). Section 5 of the matrix argument gives a factor of $`m/\log(2m)`$ using an elementary substitute for this step.

1. [Proof of the bound and the additive energy estimate](PROOF.md)
2. [Matrix lemma and a variant with an elementary matrix step](MATRICES.md)
3. [Sources, scope and verification record](REVIEW.md)
4. [Finite cross-checks](check.py)

If you use this result, please credit the authors and cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/quadratic-apn-mask-bound). When author context helps, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
