# Bukh’s algebraically independent distance conjecture

**Disproof, in every dimension from two up.** For each $`d\ge2`$ and $`k\ge1`$, some $`k`$ positive distances algebraically independent over the rationals force at least $`m^{-k}`$ colours on a finite set of points in $`\mathbb R^d`$. Here $`m`$ is the supremal density of measurable sets avoiding distance one in dimension $`d`$. In particular $`m\le1/2`$. This is the exact exponential rate even when the independence restriction is dropped.

[Boris Bukh, *Measurable sets with excluded distances*, p. 21 before Theorem 22](https://arxiv.org/pdf/math/0703856#page=21) proposed a bound depending only on dimension for the **ordinary** chromatic number. His Theorem 22 does bound the clique number. The examples show that the colour requirement can grow exponentially despite this clique bound. The planar question is also [James Davies, Barbados 2022, Problem 9](https://web.math.princeton.edu/~tunghn/2022bbda.pdf#page=2). Dimension one is bipartite as Bukh notes.

## Two ways to see the disproof

* [A short argument for the plane](planar.md) gives $`1+k/6`$ colours for **any** $`k`$ lengths with successive ratios at least four. It uses [Plasma AI’s one-parameter rigidity theorem](https://github.com/plasma-ai/erdos-173/blob/aecd9f4346a62acacbef0f430cadd86055866207/paper/monochromatic_triangles.tex#L64-L70), extending [OpenAI’s Theorem 2.3](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/spectral.tex). Each one-parameter field contains the algebraic plane. Restriction to this common plane synchronizes the ordinary characters and their frequencies.
* [A self-contained finite construction in dimension three](finite.md) proves unboundedness using only finite Fourier estimates and linear algebra. Two signed sums of the normalized squared lengths are paired so all but one term cancel. Orthogonal directions realize the prescribed length, and a variable height controls the Fourier average. This proof is independent of the recent rigidity theorems.

There is even a single countable algebraically independent set with countably infinite chromatic number. Choose each successive length greater than four times its predecessor, avoiding the countable algebraic closure of all previous choices. The planar bound excludes every finite palette. [Komjáth and Schmerl](https://doi.org/10.1112/S0025579311001999) give countability.

## The stronger results

1. [Transfer for arbitrary real distances](transfer.md) shows that in every dimension at least two any finite proper colouring can be replaced by a Lebesgue-measurable one with the same palette. This works for any prescribed set of positive distances. The proof also identifies the infimum of finite independence ratios with measurable avoidance density.
2. [The exact exponential rate](growth.md) follows by combining transfer with Bukh’s density theorem and covering products of a torus by translates. It works for unions of dilates of a fixed finite set. In particular a set of positive forbidden distances admits a finite colouring precisely when bounded above and bounded away from zero.
3. The [four-dimensional sign argument](PROOF.md) and its [three-dimensional version](three.md) give linear bounds for constructed lists using only the algebraic rigidity input of OpenAI. They record the intermediate spectral approach.

## Verification and credit

**Lean status:** partial. [`BukhIndependentDistances.lean`](../../lean/Conjectures/BukhIndependentDistances.lean) formalizes the [finite proof](finite.md) and the negative answer in every dimension from three up, with no external theorem as a hypothesis. The planar argument, transfer and the exact rate are not formalized. See the [formalization scope](FORMALIZATION.md).

These are written proofs with author checks. No independent review of the new arguments is claimed. See the [scope, sources and review](REVIEW.md) and [issue 1540](https://github.com/1337isnot1337/solved-conjectures/issues/1540). Run `python3 -I -O -B verify.py` from this directory for exact checks of selected identities in the sign constructions.
