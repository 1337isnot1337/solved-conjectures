# Two-colorings of graphs of bounded treewidth with quadratic weak diameter

Claude and Cinna Davis · 27 December 2026

Color the vertices of a graph with two colors, not necessarily properly. How close together can we keep the vertices of each connected piece of one color, measured in the whole graph? For a triangulated grid some piece must stretch from one side to the other. For graphs of bounded treewidth there is always a good coloring. [Dvořák and Norin](https://arxiv.org/pdf/2202.07293) proved that there is a function $`f`$ such that every graph $`G`$ of treewidth at most $`k`$ has a 2-coloring in which any two vertices joined by a path of one color are at distance at most $`f(k)`$ in $`G`$. Their proof gives $`f(k)\le k^{O(k)}`$. Michał Pilipczuk asked in [Problem 28 of the 2026 Barbados Graph Theory Workshop](https://web.math.princeton.edu/~pds/barbados26/problems2.pdf):

> Can we prove a better upper bound, ideally polynomial in $`k`$?

**The answer is yes.** For every $`k\ge1`$,

```math
f(k)\le4k^2+3k-2 .
```

The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/treewidth-weak-diameter/PROOF.md#L166) uses a triangulated grid of side $`k-1`$ to give $`f(k)\ge k-2`$ for $`k\ge2`$. The [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/TreewidthWeakDiameter.lean#L1827-L1834) uses a grid of side $`k`$ and gives $`f(k)\ge k-1`$ for every $`k\ge1`$. The growth is between linear and quadratic.

## Idea

1. Go through a tree decomposition from the root and add one vertex at a time. Each vertex gets an integer label, and its color is the parity of the label.
2. Labels of two vertices in a bag differ by at most their distance in $`G`$. In particular, adjacent vertices of the same color have the same label. So a piece of one color carries a single label.
3. A new vertex gets the largest label that this rule allows, but at most one more than the largest label in its bag. Then new pieces start far from the old ones, and old pieces are closed off by rings of vertices with labels in between.
4. The rings around an old vertex are as wide as the gap between its label and the newest labels. At every step, large gaps between the labels in the bag are closed without changing parities. A bag has at most $`k`$ old vertices, so its labels span fewer than $`2k`$ integers.
5. It follows that a piece of one color stays within distance $`2k-1`$ of the bag in which it starts. That bag has at most $`k+1`$ vertices, which gives the quadratic bound.

## Further results

- The lemma of Dvořák and Norin is stated for tree decompositions in which each bag is dominated by $`k`$ of its vertices. There the bound is $`8k^2+k-1`$.
- For weighted graphs of treewidth at most $`k`$ and any scale $`r`$ there is a 2-coloring such that sequences of vertices of one color with steps of length at most $`r`$ stay within distance $`(14k^2+13k)\,r`$. So the Assouad–Nagata dimension is at most 1 with a quadratic constant. [Liu](https://arxiv.org/abs/2308.12273) and [Distel](https://arxiv.org/abs/2308.10377) had proved this with an unspecified constant depending on $`k`$.

## What remains open

We do not know whether $`f(k)`$ is linear.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/treewidth-weak-diameter/PROOF.md). It uses no computation.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/treewidth-weak-diameter/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3680) with Claude Opus 5.6.

**Lean status:** full. The three theorems and a lower bound of $`k-1`$ are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3323).
