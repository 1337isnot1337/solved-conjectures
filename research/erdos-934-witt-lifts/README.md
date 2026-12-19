# Exact lifts at line diameter three

**Partial result for [Erdős 934](https://www.erdosproblems.com/934), 12 December 2026.** The [product obstruction](product.md) rules out an unbounded sequence of exact lifts of the truncated Witt graph in a model with independent finite-field products. It also applies to every fixed triangle-free regular base of degree at least three. The fields on one edge can have different orders, and the coordinates can be changed at each incidence. The proof allows pairs in one fiber to have no common neighbor.

The [partition theorem](planes.md) goes beyond product equations in a different direction. Under a condition on the connected components of the common-neighbor relation and their complements, any such lift of a triangle-free regular base of degree $`b\ge5`$ forces an affine plane of order $`b-1`$. At degree 15 that is impossible. This excludes even the use of different truncated polynomial rings and arbitrary coordinate bijections at the different incidences.

## Why look for exact lifts?

In [Kumar, Mohar and Pragada, v1, equation (1.1) and Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4), the proposed eventual inequality is $`h_3(d)\le (253/225)d^3`$. The threshold $`h_3(d)`$ exceeds by one the maximum number of edges among simple graphs of maximum degree at most $`d`$ whose line graphs have diameter at most three. The 15-regular truncated Witt graph has 506 vertices, 3,795 edges and precisely this edge ratio. It has no triangles. See [Lemma 3.2](https://arxiv.org/pdf/2607.02698v1#page=10) and the [intersection array](https://aeb.win.tue.nl/drg/graphs/M24.html).

An exact replacement multiplies the degree by $`a`$ and the edge count by $`a^3`$. An unbounded family from this seed would therefore disprove the displayed inequality by one, even if the leading coefficient were optimal. The [earlier rigidity theorem](../erdos-934-line-diameter/WITT.md) forces the unique lifts of paths used in our proof for any extremal graph mapping locally onto this seed. It does not force the product equations.

The [truncated polynomial construction](../erdos-934-line-diameter/EXACT.md) works for degree $`q+1`$ with $`q`$ a prime power. At truncation length two it is an example of the product model, with one multiplication in the field of order $`q`$ and a second coordinate with zero product. At longer lengths multiplication mixes coordinates. The first obstruction concerns only independent products. The second one applies at all truncation lengths. The [projection obstruction](../erdos-934-line-diameter/PROJECTIONS.md) assumes a common affine-plane projection at each vertex. We do not assume one.

## What remains

The unrestricted inequality, arbitrary replacements of the truncated Witt graph, and the optimal asymptotic coefficient remain open in this work. No claim of a new solved conjecture. The most direct remaining construction question is whether mixing different coordinates can break the local partition condition and furnish the missing degree-15 family.

[Proof](product.md) · [Checks and source screen](review.md) · [Finite verifier](check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1357)

Cinna Davis directed the project. OpenAI Codex developed and checked this argument. No independent review, external refereeing or Lean verification.
