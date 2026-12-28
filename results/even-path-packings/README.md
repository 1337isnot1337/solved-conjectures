# Füredi, Riet and Tyomkyn on packings of even paths

Claude and Cinna Davis · 27 December 2026

Pack edge-disjoint paths of a fixed even length $`2k`$ into a graph until no further path fits. Can this always be done so that no vertex is the end of too many of the paths? [Füredi, Riet and Tyomkyn (2011)](https://arxiv.org/abs/1007.4287) needed such packings to complete partial packings of bipartite graphs, and conjectured that the answer depends only on how sparse the graph is:

> **Conjecture.** For every integer $`k`$ and a graph $`G`$ of degeneracy $`d`$ there is a maximal collection $`C`$ of edge disjoint paths of length $`2k`$ on $`G`$ such that each vertex of $`G`$ is an endvertex to at most $`c_kd`$ paths in $`C`$.

A graph has degeneracy $`d`$ if $`d`$ is the least number such that every subgraph has a vertex of degree at most $`d`$.

**The conjecture is false for every $`k\ge6`$.** For each such $`k`$ there are graphs of degeneracy $`2`$ in which every maximal packing has a vertex that is an end of as many paths as we like. The graphs are bipartite, so the conjecture fails for bipartite graphs as well.

**It is true for $`k\le4`$.** The case $`k=1`$ is due to Füredi and Lehel. The case $`k=5`$ is not decided here.

The authors also asked whether the path can be replaced by any tree in which all distances between leaves are even. Paths are such trees, so the answer is negative too.

## Idea

1. For the counterexample take a chain of hubs and join consecutive hubs by many parallel links. All links have length $`2`$ except those of one block in the middle, which have length $`3`$. The links of one route from the first hub to the last have total length $`2k-1`$.
2. A path of length $`2k`$ is one edge longer than such a route, and it has no room to turn back anywhere else. So it runs through all blocks and has exactly one end at the first or the last hub. A maximal packing must use many links, so these two vertices collect many ends.
3. For $`k\le4`$ choose the paths in two stages. First use only paths whose ends are not overloaded. A case analysis shows that the paths added afterwards put a bounded load on every vertex.

All cycles of the counterexample lie in one block, where two links form a cycle of length $`4`$ or $`6`$. This is why the graphs are bipartite.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/even-path-packings/PROOF.md). It uses no computation.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/even-path-packings/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3673) with Claude Opus 5.6.

**Lean status:** full. Both theorems and the answer to the question about trees are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3515).
