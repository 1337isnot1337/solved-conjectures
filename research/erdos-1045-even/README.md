# Erdős 1045 for even orders

**Source update, 29 December 2026.** [Hu](https://github.com/Rogerhu12/Erdos1045/blob/278303faeaad3d74b9e6eac8a82e2fe51e390a28/paper/Erdos1045.pdf) gives the classification at sufficiently large even orders. [Brian Yu’s 28 December preprint](https://hexagonmath.org/pdf/2612.09875v2#page=1) reports it for every even $`n\ge6`$, including the cycle of length $n-3$ and three leaves. Yu credits this project for a structural step. We have not independently checked the all-orders argument. [Catalogue entry and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1045-even/README.md).

[Issue 1379](https://github.com/1337isnot1337/solved-conjectures/issues/1379) tracks this research. **Partial results only.** The arguments below have no independent review or Lean verification.

Let $`n\ge6`$ be even. Among $`n`$ planar points of diameter at most two, maximize

```math
\Delta=\prod_{i\ne j}|z_i-z_j|.
```

Draw an edge for each pair at distance two. Must every maximizing graph be a cycle of length $`n-3`$ with three pendant edges? Must every maximizing point set have an axis of reflection, and also a rotation of order three when $`6\mid n`$? These are the even predictions of [Cambie, Decadt, Dong, Hu and Tang, Conjecture 4(ii)–(iii)](https://arxiv.org/pdf/2603.07088#page=5). Order four, treated separately in their paper, has a triangle and one pendant edge. A simple graph cannot have a one-cycle. [Issue 1363](https://github.com/1337isnot1337/solved-conjectures/issues/1363) records an [external solution of the odd and perimeter questions](https://github.com/1337isnot1337/solved-conjectures/issues/1363#issuecomment-7652548752).

Theorem 1 of the same paper shows that the graph is a caterpillar or an odd cycle with leaves. The geometric challenge is to control **every** active contact, even if an edge carries no first-order multiplier. [Hu's eventual theorem](https://github.com/Rogerhu12/Erdos1045) supplies both even predictions for sufficiently large orders, with a very large threshold. The objective here is a uniform proof or counterexample without that restriction. See the [source and priority check](sources.md).

## Progress

- [Excluding short diameter trees](short-trees.md) gives a two-sided motion for any double star. It makes all pairwise log distances convex, with strict convexity across the two fans. This excludes stars and double stars even for arbitrary positive weights and local maxima. It does not exclude every caterpillar.
- [The signed radial variation](tree-instability.md) excludes **all** diameter trees for every order at least 100,000. It also proves that each active multiplier is positive in that range, including when one tests a potentially redundant cycle edge. This uses [a quantitative arc count](angular-counts.md) and an [exact check of the constants](check_constants.py). Run `python3 -I -B check_constants.py` in this directory. The script verifies numerical inequalities only.
- [A two-motion test](trace.md) gives two necessary inequalities for a diameter tree or a zero multiplier at **every** order. At diameter one the mean squared radius about the centroid would have to exceed one quarter. A stronger test uses the point coordinates alone. Run `python3 -I -B check_trace.py` here for the exact [algebra checks](check_trace.py).
- [The Fourier estimate](fourier.md) lowers the cycle and strict multiplier cutoff to **1,600** by applying the two-motion test at an origin chosen to cancel one harmonic. This uses [Puniru’s chord-layer entropy theorem](sources.md#even-order-continuation-12-december-2026), including its computer-assisted part. Run `python3 -I -B check_fourier.py` for the new [scalar checks](check_fourier.py).

The remaining steps include excluding longer trees below 1,600 and proving the exact number of leaves and the symmetry of the maximizing configurations. No assertion on the full classification follows from having a single odd cycle.
