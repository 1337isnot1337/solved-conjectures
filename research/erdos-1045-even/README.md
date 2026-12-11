# Erdős 1045 for even orders

[Issue 1379](https://github.com/1337isnot1337/solved-conjectures/issues/1379) tracks this research. **Partial results only.** The arguments below are unrefereed and have no independent review or Lean verification.

Let $`n\ge6`$ be even. Among $`n`$ planar points of diameter at most two, maximize

```math
\Delta=\prod_{i\ne j}|z_i-z_j|.
```

Draw an edge for each pair at distance two. Must every maximizing graph be a cycle of length $`n-3`$ with three pendant edges? Must every maximizing point set have an axis of reflection, and also a rotation of order three when $`6\mid n`$? These are the even predictions of [Cambie, Decadt, Dong, Hu and Tang, Conjecture 4(ii)–(iii)](https://arxiv.org/pdf/2603.07088#page=5). Order four, treated separately in their paper, has a triangle and one pendant edge. A simple graph cannot have a one-cycle. [Issue 1363](https://github.com/1337isnot1337/solved-conjectures/issues/1363) handles odd orders and the perimeter approach.

Theorem 1 of the same paper shows that the graph is a caterpillar or an odd cycle with leaves. The geometric challenge is to control **every** active contact, even if an edge carries no first-order multiplier. [Hu's eventual theorem](https://github.com/Rogerhu12/Erdos1045) supplies both even predictions for sufficiently large orders, with a very large threshold. The objective here is a uniform proof or counterexample without that restriction. See the [source and priority check](sources.md).

## Progress

- [Excluding short diameter trees](short-trees.md) gives a two-sided motion for any double star. It makes all pairwise log distances convex, with strict convexity across the two fans. This excludes stars and double stars even for arbitrary positive weights and local maxima. It does not exclude every caterpillar.

The next question is whether compatible motions exist on longer spines, where the same leaf participates in distances across more than one fan.
