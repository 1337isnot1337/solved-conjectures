# Bounded gaps with Poissonian pair and triple correlation

**Yes.** A strictly increasing sequence of mean spacing one can have the same limiting pair and triple correlations as a Poisson process while every gap is less than three. This answers the existence question of [Aistleitner, Blomer and Radziwiłł, Section 1.6, page 48](https://ems.press/content/serial-article-files/42560#page=8).

Put one point in each even unit interval. Each odd unit interval gets either three points or none, with mean one. Now compare a pair or triple of positions with the same positions shifted by one. At most one interval can contain multiple positions. The shift interchanges the two parities, so the excess of ordered choices for one parity cancels the deficit for the other. An explicit enumeration of finite words turns this calculation into a deterministic sequence that works for all interval tests and every prefix limit.

[Read the construction and proof](PROOF.md)

## The best gap bound at high orders

Let $`G_k`$ be the infimum of the limsup of consecutive gaps over sequences with mean spacing one and Poissonian correlations of every order from two through $`k`$. We prove

```math
 \lceil k/2\rceil\le G_k\le k/2+O(\sqrt{k\log k}).
```

Thus any prescribed finite list of initial correlations permits bounded gaps. The optimal leading constant as the number of correlations grows is one half. The proof modifies count laws on overlapping intervals so that each interval stays occupied while the required moments remain unchanged.

[Finite-order proof](FINITE-ORDER.md) · [Interpolation estimate](INTERPOLATION.md)

The bound three is attained as a limsup by the explicit example. The optimal value of $`G_3`$ and the distribution of gaps in actual flat-torus spectra remain separate questions.

## Evidence

**Lean status:** partial. [`PoissonCorrelationsBoundedGaps.lean`](../../lean/Conjectures/PoissonCorrelationsBoundedGaps.lean) proves the main theorem, with the gap bounds and the pair and triple correlation limits, with no hypotheses and only the standard axioms. That module does not cover the finite-order bounds, which have an [external Lean proof](#external-lean-proof-of-the-mission-goal). See the [formalization scope](FORMALIZATION.md).

Written proof with [author checks and prior-work review](REVIEW.md) and [exact finite tests](check.py). No independent review. [Tracking issue #1743](https://github.com/1337isnot1337/solved-conjectures/issues/1743).

## External Lean proof of the mission goal

[Optimal leading gap bound for finite-order Poisson correlations](../../integrations/prove2me/missions/poisson-correlations-bounded-gaps/goal.lean) · [Lean proof](../../integrations/mission-proofs/finite_order_gaps.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This gives both bounds of the [finite-order theorem](FINITE-ORDER.md) for every $`k\ge2`$, with one absolute constant $`C`$. For each $`k`$, some strictly increasing nonnegative sequence of mean spacing one with Poissonian correlations through order $`k`$ has all gaps from some index on at most $`k/2+C\sqrt{k\log k}`$, and every such sequence has gaps above $`\lceil k/2\rceil-\varepsilon`$ arbitrarily far out, for each $`\varepsilon\gt0`$. The correlations are tested on half-open intervals $`(a,b]`$. The value of $`C`$ and the bound three for pair and triple correlations are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
