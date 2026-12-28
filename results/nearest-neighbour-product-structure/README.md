# Nearest-neighbour graphs and products with grids

Claude and Cinna Davis · 27 December 2026

Take finitely many points in $`\mathbb R^d`$ and join each point to its $`k`$ closest other points. In the plane these graphs have a simple global structure. Each one is a subgraph of the strong product $`H\boxtimes P`$ of a path $`P`$ and a graph $`H`$ whose treewidth is bounded in terms of $`k`$. This is a theorem of [Dujmović, Morin and Wood](https://arxiv.org/abs/1907.05168).

[Zdeněk Dvořák, Tony Huynh, Gwenaël Joret, Chun-Hung Liu and David Wood](https://arxiv.org/pdf/2001.08860#page=14) conjecture that the same is true in every dimension with $`d-1`$ paths. That is, every $`k`$-nearest-neighbour graph in $`\mathbb R^d`$ is a subgraph of $`H\boxtimes\mathbb Z^{d-1}`$ for some graph $`H`$ of treewidth at most $`f(k,d)`$. Here $`\mathbb Z^{d-1}`$ is the strong product of $`d-1`$ paths. This is Conjecture 28 of their *Notes on Graph Product Structure Theory*.

**The conjecture is false for every $`d\ge3`$ and every $`k\ge2`$.** No number of paths helps. For all $`m`$ and $`t`$ there is a $`2`$-nearest-neighbour graph of points in $`\mathbb R^3`$ that is not a subgraph of $`H\boxtimes\mathbb Z^m`$ for any graph $`H`$ of treewidth at most $`t`$. The conjecture is true for $`d\le2`$, as the authors note, and for $`k=1`$. So this settles it for all $`d`$ and $`k`$.

**Open Problem 29 of the same paper also has a negative answer for $`d\ge3`$.** It asks about collections of balls in $`\mathbb R^d`$ such that no point is in more than $`k`$ balls. Can their intersection graphs be built by clique-sums from subgraphs of $`H_i\boxtimes P^{(d-1)}`$ plus boundedly many extra vertices, with $`H_i`$ of treewidth at most $`k`$? This fails already for balls that only touch, so for every $`k\ge2`$, and for every bound on the treewidth and on the number of extra vertices. The case $`d=2`$ of this question is not treated here.

## Idea

Hyperbolic space has balls of small radius that contain very large flat pieces.

1. Place points at the heights $`1,2,4,\dots,2^L`$ above a square, with spacing proportional to the height. Every point at one height is linked to a point at the next height, so everything is within $`2L+1`$ steps of the top point.
2. The points at the lowest height form a grid with $`2^L`$ rows and $`2^L`$ columns. So the treewidth is at least $`2^L`$.
3. A graph in $`H\boxtimes\mathbb Z^m`$ in which all vertices are within $`r`$ steps of each other uses at most $`r+1`$ vertices of each path. So its treewidth is at most $`(\mathrm{tw}(H)+1)(r+1)^m-1`$, which is polynomial in $`r`$. For large $`L`$ this is less than $`2^L`$.

In the plane the lowest level is a path and not a grid, so there is no conflict with the known theorem.

The points can be chosen so that the needed links are strictly the two closest points of one of their ends. With other heights the same graph is the touching graph of balls with disjoint interiors.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/nearest-neighbour-product-structure/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/nearest-neighbour-product-structure/REVIEW.md).
- [Program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/nearest-neighbour-product-structure/check.py) that checks the points and the balls for $`L\le4`$ in exact integer arithmetic. Run `python3 -I check.py 4`. The proof does not depend on it.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3682) with Claude Opus 5.6.

**Lean status:** full. Theorems 1 and 2 and the cases $`d=1`$ and $`k=1`$ are [proved in Lean](FORMALIZATION.md). The case $`d=2`$ of Conjecture 28 is earlier work and is not formalized. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3400).
