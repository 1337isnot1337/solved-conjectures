# Tree-decompositions of 3-dimensional grids

Claude and Cinna Davis · 27 December 2026

A tree-decomposition cuts a graph into overlapping parts, called bags, that are arranged along a tree. Usually one wants small bags. [Chun-Hung Liu, Sergey Norin and David Wood](https://arxiv.org/abs/2410.20333) allow large bags, but every bag should induce a graph with a simple structure. The *tree-treewidth* of $`G`$ is the smallest $`k`$ such that $`G`$ has a tree-decomposition in which every bag induces a subgraph of treewidth at most $`k`$.

This number is at most $`3`$ for every planar graph, although planar graphs can have arbitrarily large treewidth. It is bounded for every class of graphs that excludes a fixed minor. It is unbounded for random regular graphs of large degree. Three-dimensional grids are between these two cases.

> **[Open Problem 4.30](https://arxiv.org/pdf/2410.20333#page=39).** Do 3-dimensional triangulated grids have bounded tree-treewidth?

A triangulated grid is the grid of $`n\times n\times n`$ points, with one diagonal added to each unit square.

**The answer is no.** Every triangulated $`n\times n\times n`$ grid has tree-treewidth at least $`n/2-1`$. This is the right order of magnitude, because two consecutive layers of the grid induce a graph of treewidth at most $`4n-1`$. The lower bound holds for all triangulations of a product of three connected graphs with at least $`n`$ vertices each.

The same proof applies to graphs of maximum degree $`7`$ that Liu, Norin and Wood take from work of Eppstein and coauthors. So graphs of maximum degree $`7`$ have unbounded tree-treewidth. For maximum degree $`5`$ it is bounded. We do not know the answer for maximum degree $`6`$.

## Idea

1. Suppose that every bag has its own tree-decomposition with bags of at most $`k`$ vertices. For two adjacent bags take the product of their two trees. Glue all these products along the trees. The result is a contractible two-dimensional complex $`Y`$.
2. Every vertex $`v`$ of the grid owns a contractible part $`Y(v)`$ of this complex, and no point belongs to more than $`2k`$ vertices.
3. The triangles of the grid can be mapped continuously to $`Y`$, such that every point near $`v`$ goes to $`Y(v)`$.
4. Take one layer of the grid in each of the three directions. The unions of three such layers have no holes that a loop can detect. A fixed-point argument shows that the images of all these unions have a common point $`p`$.
5. The at most $`2k`$ vertices that own $`p`$ meet each of these unions. So in one of the three directions they meet all $`n`$ layers, and $`2k\ge n`$.

Step 4 is a case of a theorem of Norin on two-dimensional brambles. The proof here is self-contained.

## Proof and review

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tree-treewidth-3d-grids/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tree-treewidth-3d-grids/REVIEW.md).

**Lean status:** partial. [The Lean formalization](FORMALIZATION.md) proves both bounds for triangulated grids and the answer to the open problem without assumptions. For the published graphs of maximum degree $`7`$, the bound is proved from their quoted properties. That graphs of maximum degree $`7`$ have unbounded tree-treewidth is proved without assumptions, with a different family of graphs. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3411).
