# Preserving the exact edge ratio at line diameter three

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7646851385) · [Earlier limit theorem](README.md) · [Finite checks](check_exact.py) · [Sources](SOURCES.md)

**Research checkpoint, 12 December 2026.** The construction below has no rounding loss, but the degree restriction excludes the truncated Witt graph. This is partial progress on [Kumar, Mohar and Pragada, Problem 1.12, version 1, p. 4](https://arxiv.org/pdf/2607.02698v1#page=4). It is a written argument by OpenAI Codex for Cinna Davis's collection, without independent review or Lean verification.

## Why exactness matters

By equation (1.1) of the cited paper, $`h_3(d)-1`$ is the maximum edge count at maximum degree at most $`d`$ and line graph diameter at most three. Problem 1.12 asks whether $`h_3(d)\le(253/225)d^3`$ for every sufficiently large integer $`d`$. An infinite sequence attaining that many **edges** would refute the proposed bound by one. It would still leave the sharp asymptotic coefficient open.

For a regular seed of degree $`b`$, write $`m`$ for its edge count. The projective-plane product in the paper has degree $`b(q+1)`$ and $`m(q+1)(q^2+q+1)`$ edges. This multiplies the ratio of edge count to cubed degree by $`1-q/(q+1)^2`$. Our construction preserves the ratio exactly under a restriction on $`b`$.

## A sufficient local condition

Replace every vertex of a simple graph $`H`$ by a set of $`a^2`$ points, its fiber. For each edge of $`H`$, place a simple $`a`$-regular bipartite graph between its fibers. Add no other edges. Require the following properties.

1. For every two-edge path with distinct endpoints in $`H`$, any points above its endpoints have a common neighbor in the middle fiber.
2. Within each fiber, every pair of distinct points has a common neighbor.

If $`\mathop{\mathrm{diam}} L(H)\le3`$, the new graph also has line graph diameter at most three. For edges over the same base edge, take their endpoints in the same fiber and use condition 2 if they differ. For two different base edges sharing a vertex, their other ends give the endpoints of a two-edge path. For disjoint base edges, some endpoints are at distance one or two. In the distance-one case extend the joining edge by one of the two base edges. In all these cases condition 1 puts endpoints of the lifted edges at distance at most two.

## Construction over a truncated polynomial ring

**Theorem.** Let $`q`$ be a prime power. Every $`(q+1)`$-regular simple graph $`H`$ of line graph diameter at most three admits such a replacement with $`a=q^k`$ for every positive integer $`k`$. The new graph is regular of degree $`a(q+1)`$ with exactly $`a^3m`$ edges.

**Proof.** Use the ring $`R=\mathbb F_q[t]/(t^k)`$ and identify each fiber with $`R^2`$. At each base vertex assign its incident edges bijectively to the one-dimensional subspaces of $`\mathbb F_q^2`$. Assignments at different vertices are independent.

For each incidence choose linear coordinates $`(x,y)`$ on the fiber so that the assigned subspace is $`y=0`$ over the residue field. Use the same coefficients in $`R`$. On a base edge with local coordinates $`(x,y)`$ and $`(u,v)`$ at its two ends, put an edge exactly when

```math
y+v=t x u .
```

For a fixed point at one end the first coordinate at the other end is free, then the second is determined. Thus there are $`a`$ neighbors in the opposite fiber and $`a^3`$ edges above each base edge.

For condition 1, the two equations imposed on the middle point are linear over $`R`$. Modulo $`t`$ the two left-hand linear forms on this point have distinct kernels, by the incidence assignments. Their determinant has nonzero constant term and is a unit of $`R`$. The equations have a unique simultaneous solution.

For condition 2, let $`j`$ be the least index at which the two points have different coefficient vectors. Use the incident edge assigned to the direction of the nonzero difference at that index. In its coordinates the difference $`\Delta x`$ is $`t^j`$ times a unit and $`\Delta y`$ belongs to $`t^{j+1}R`$. Consequently

```math
t\,\Delta x\,u=\Delta y
```

has a solution, including when $`j=k-1`$ and both sides vanish. Using either point to set $`v`$ gives a common neighbor. This proves the theorem.

As an example, the odd graph on the triples of a seven-element set, adjacent for disjointness, has order 35 and degree four. Its line graph diameter is at most three by [Kumar, Mohar and Pragada, Lemma 3.1](https://arxiv.org/pdf/2607.02698v1#page=9). Thus $`h_3(4\cdot3^k)\ge70\cdot3^{3k}+1`$. The resulting coefficient $`35/32`$ is smaller than $`253/225`$.

## What is missing for the Witt graph

The truncated Witt graph has 506 vertices, degree 15 and 3,795 edges. Its ratio is exactly $`253/225`$ by [Lemma 3.2 and the count on p. 10](https://arxiv.org/pdf/2607.02698v1#page=10). The theorem would need a residue field of order 14, which does not exist.

Using only 15 of a larger collection of directions in the displayed construction fails on a triangle-free base. At each end of any edge choose an unassigned direction. In the local coordinates it has a representative with second coordinate one. Start with the all-zero lifted edge and take a second edge whose endpoints are $`t^{k-1}`$ times these two representatives, negating the second representative. The edge equation holds. In either fiber the two endpoints have no common neighbor because the coefficient direction of their difference is unassigned. The cross pairs are nonadjacent by the equation and cannot have a common neighbor since the base edge lies in no triangle. Thus the two lifted edges are at line graph distance greater than three. This obstruction applies only to this construction.

## Checks

Run `python3 check_exact.py` in this directory. The script builds whole graphs for small prime fields, checks degrees, sizes and all edge pairs using the [earlier bitset checker](check.py), and checks the failure when a direction is omitted. The argument above applies to all finite fields and all positive truncation lengths independently of those examples.
