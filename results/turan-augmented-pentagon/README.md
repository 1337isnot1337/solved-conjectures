# The Turán density of the augmented pentagon

[Proof](PROOF.md) · [Sources and verification](REVIEW.md) · [Finite checks](verify_checksum.py) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1356)

How many $`r`$-sets can we take if, whenever we fix $`r-2`$ vertices, the
remaining pairs never form a five-cycle? [Pikhurko, Yang and Zhu, Open
Problem 6.1](https://arxiv.org/pdf/2610.11757v2#page=23) ask for the order
of the maximum limiting density as $`r`$ grows.

**The density has order $`1/r`$.** In fact, let $`F^{(r)}`$ be the result
of adding the same $`r-2`$ vertices to every edge of a fixed graph $`F`$
of chromatic number three. Then

```math
 \frac{1}{728r}\le \pi(F^{(r)})\le \frac1r .
```

The [previous general lower bound](https://arxiv.org/pdf/2610.11757v2#page=5)
loses a factor of $`(\log r)^{1+o(1)}`$ against the upper bound.
The new construction makes **every** graph of remaining pairs bipartite.
It applies at every $`n\ge r\ge2`$. The leading constant is still open.

## Why crowded bins help

Place vertices into numbered bins. A checksum tells us which bin can
supply the missing vertex of a nearly complete edge. This takes care of
components that cross between bins. Within a bin we use binary tests on
consecutive vertices to construct the two colors.

The checksum counts ordered pairs of bins at successive occupancy
levels with alternating signs. Two possible bins reaching size $`t`$
give changes at least $`t!`$ apart. We use the space between them to
record which tests pass. Very few bins ever reach a large size, so the
whole checksum fits into a linear number of residues.

## Verification

This is a self-reviewed written proof. Independent review and refereeing
have not been performed.

**Lean status:** full. [`TuranAugmentedPentagon.lean`](../../lean/Conjectures/TuranAugmentedPentagon.lean) proves the construction and its edge count for all $`n\ge r\ge2`$. [`TuranAugmentedPentagonDensity.lean`](../../lean/Conjectures/TuranAugmentedPentagonDensity.lean) proves both density bounds, including the upper bound that the written proof cites. Only the standard axioms are used. See the [formalization scope](FORMALIZATION.md).

The finite checks are
diagnostics. From the repository root run

```sh
python3 -I -B results/turan-augmented-pentagon/verify_checksum.py
```

The [audit](REVIEW.md) records the calculations, earlier ingredients,
source comparison and scope of the search.

## Prove2Me submissions

- [An upper bound for augmented three-chromatic graphs](../../integrations/prove2me/missions/turan-augmented-pentagon/goal.lean) · [@vincentmele](https://prove2.me/submissions/d0dbae7e-fb26-441b-826c-075440ba3636) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/turan-augmented-pentagon.lean)

  For each fixed r ≥ 2, finite graph of chromatic number three and ε > 0, every sufficiently large r-uniform hypergraph avoiding its common-stem augmentation has edge density at most 1/r + ε. OpenAI Codex and Cinna Davis proved the general bounds. @vincentmele ported @FarzanAhmedHossain’s Lean work with Claude Opus 5.5 and 5.6, identified the two definitions of a copy and derived the finite upper bound. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/d2f3068195c6c5f58b4197a619e16fd4af1434f0/lean/Conjectures/TuranAugmentedPentagonDensity.lean) · [Initial bound](https://github.com/1337isnot1337/solved-conjectures/blob/e99d0c81752a7afc6b597f631c8f26219d8020a8/lean/Conjectures/TuranAugmentedPentagon.lean) · [Growing facets](https://github.com/1337isnot1337/solved-conjectures/blob/8a0422aca54c812796c40650724a3916e17ffd54/lean/Conjectures/TuranGrowingFacets.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
