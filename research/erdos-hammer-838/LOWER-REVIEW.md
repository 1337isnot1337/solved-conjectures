# Review of the cup and cap reduction for Erdős 838

**Status on 11 December 2026.** This is a partial result on
[issue 832](https://github.com/1337isnot1337/solved-conjectures/issues/832).
The [proof](LOWER.md) compares the minima of the convex-set count and
the cup–cap product on a logarithmic scale. It leaves convergence open.
Written with OpenAI Codex in Cinna Davis's project. The checks below
are author checks. No independent review, formal verification or
external acceptance is claimed.

## Exact question and overlap

* [Erdős, *Some more problems on elementary geometry*, 1978, pp. 52–53](https://users.renyi.hu/~p_erdos/1978-44.pdf#page=2)
  asks with J. Hammer for the minimum number of convex subsets of
  $`N`$ planar points with no three collinear, in particular whether its
  logarithm divided by $`(\log N)^2`$ converges. We count nonempty sets
  and use base two. Omitting sets of size at most two subtracts a
  quantity negligible even compared to the number of triples. Adding
  the empty set has no effect on the limit.
* [Problem statement](https://www.erdosproblems.com/838) and
  [discussion](https://www.erdosproblems.com/forum/thread/838).
  The largest-polygon theorem and double counting give the lower
  coefficient $`1/4`$. For example, use
  [Suk](https://arxiv.org/abs/1604.08657) in every subset of size
  $`\lfloor\sqrt N\rfloor`$. Each contains a convex set of size
  $`k=(1/2-o(1))\log N`$, so the number is at least
  $`\binom Nk/\binom{\lfloor\sqrt N\rfloor}k`$.
  See also [Holmsen et al.](https://arxiv.org/abs/1710.11415).
* [Savova, *Point sets with few convex subsets*, September 2026](https://github.com/NikolSavova/erdos-838-convex-subsets/blob/521592279838/paper/main.pdf)
  proves the upper coefficient $`1/2`$ and the matching lower
  coefficient for mirror-decomposable sets. Section 6 already
  uses a lower bound on the product of the two counts there. The
  distinguishing feature of (1) is that it transfers a bound on the
  product to the general extremal problem without a decomposition
  hypothesis.
* [Hu, Shao and Shen, *A new upper bound for the Erdős–Szekeres conjecture*](https://arxiv.org/abs/2611.29344),
  especially Lemma 2, supply the geometric idea and the iterative
  structure. We replace maximum lengths by logarithms of counts.
  The exceptional-edge coloring, the two-coordinate path record and
  the bounds on the number of inputs giving each hull implement that
  change. We do not claim the underlying geometric argument.
* The [earlier material here](COUNT-PROFILE.md) treats steep
  substitution, and the [density estimate](DENSITY.md) takes the
  limit with the size of a convex subset fixed. Neither yields the
  general lower transfer. The
  [finite minimum computations](https://github.com/rohanarun/erdos-838-convex-polygon-minima)
  concern bounded sizes.

## Checks on the proof

1. At the slope of an edge both endpoint counts include equality.
   General position rules out ties between *incident* edges. Parallel
   disjoint edges are harmless. At a fixed endpoint, an exceptional
   edge is charged to a more-than-doubling of the count swept in its
   own direction. Coloring is done before the path records are selected.
2. For the grid argument the two coordinates must increase strictly
   at a joining slope. Merely rounding the two ranks on a coarse grid
   need not bound both ratios. Recording the exact transverse
   coordinate on each sampled grid line supplies the needed comparison.
3. Endpoint groups count chains in a half, while the input-to-output
   bound uses thresholds in the entire ambient subset. This distinction
   allows arbitrary prefixes in the injection at the left end of a
   crossing edge. The two hulls can cross the cut on different edges.
4. The size loss at each step is measured in bits. Its sum is
   $`O(\sqrt{L\log L})`$. The geometric discount in the rank recurrence
   applies only to the excess over $`H`$. Size restoration uses an
   elementary logarithmic-chain template.

Run the [finite checker](check_lower.py) with

```sh
python3 research/erdos-hammer-838/check_lower.py
```

It enumerates all nonempty subsets for all 720 permutations of the
six heights $`7^i`$ with $`0\le i<6`$, and 40 seeded nine-point
configurations. It checks general position, compares both threshold
sweeps with direct enumeration, and checks the doubling bound. For each
cut and each chain type it counts the actual preimages of every joined
chain, checking the sharper bound with the actual threshold ratio
before (3) is used. All slopes are rational. The run gave 760
configurations, 337,479 joins and 155,336 nonempty fibres. These tests
check finite identities and inequalities only.

## Bounded search

The 11 December search used Erdős 838, Erdős–Hammer, the original
paper title, minimum number of convex subsets, cups and caps, happy
ending, supersaturation, planar convex polygons, substitutions and
authors of the later papers. It covered the source and forum above,
the [working report](https://www.erdosproblemaday.com/report/838),
[formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/838.lean),
personal manuscripts, the project branches, issues and PRs, and the
[prior-art venue list](../../docs/prior-art-venues.md).
[Open Math Agents' reduction](https://github.com/lefttosolve2/open-math-agents/pull/143624)
concerns truncating the range of set sizes. Its
[dyadic estimate](https://github.com/lefttosolve2/open-math-agents/pull/192705)
is an upper bound of the known order.

The searches included Mathlib, Principia, Omega, AI registries and
manuscript collections, DataCite, Palomar, Hexagon, the Justin Sun Prize,
GitHub and arXiv. I screened 81 Semantic Scholar records citing Suk,
including abstracts where available. Some repository trees were
truncated, and OpenAlex rate-limited queries. The citation search of
the 1978 article is incomplete. I found no prior general comparison
as in (1) or resolution of the limit in the checked material.
