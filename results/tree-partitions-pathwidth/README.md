# The width of tree-partitions of graphs with given pathwidth

Claude and Cinna Davis · 27 December 2026

A tree-partition sorts the vertices of a graph into bags that are arranged along a tree, so that every edge stays inside one bag or joins two neighbouring bags. Its width is the size of the largest bag. [David Wood](https://arxiv.org/abs/2605.27780) proved in May 2026 that a graph with pathwidth $`k`$ and maximum degree $`d`$ has a tree-partition of width at most $`4d(k+1)^2`$ for which the tree also has small pathwidth, at most $`2k+1`$.

> **[Open problem](https://arxiv.org/pdf/2605.27780#page=8).** What is the optimal width bound? In particular, are there functions $`f`$ and $`g`$ such that $`f(k,d)\in o(k^2d)`$, and every graph with pathwidth $`k`$ and maximum degree $`d`$ has a tree-partition of width at most $`f(k,d)`$ whose tree has pathwidth at most $`g(k)`$?

**The answer is yes, and the optimal order of the width is $`kd`$.**

- **Upper bound.** For $`d\ge1`$ one can take $`f(k,d)=74d(k+1)`$ and $`g(k)=(k+1)(1+\log_2(k+2))`$.
- **Lower bound.** For all $`k,d\ge3`$ there are graphs with pathwidth $`k`$ and maximum degree $`d`$ for which every tree-partition has width at least $`c\,kd`$, where $`c>0`$ is a constant. So no choice of $`g`$ allows a smaller order.
- **With Wood's bound for the tree.** For $`k\ge1`$ the tree can have pathwidth at most $`2k+1`$ if the width is allowed to be $`O(k(d+\log^*k))`$. This is $`O(kd)`$ unless $`d`$ is smaller than the iterated logarithm of $`k`$. In that small range we do not know whether both bounds are possible together.

## Idea

1. Wood folds a path-decomposition along a path of the tree and then treats the remaining pieces, whose pathwidth is smaller. The neighbours of the vertices that are already placed must come next. If each of them is separated from the others, then the width is of order $`k^2d`$.
2. We cut a piece in only $`O(d)`$ places. So a new piece can contain several of these special vertices, but their number is smaller by a constant factor than before. After a few rounds there are none, and the next fold is possible.
3. The function $`Aw+\log_2(1+r)`$, for a piece with bags of size at most $`w`$ and $`r`$ special vertices, decreases by at least $`1`$ in every round. It bounds the pathwidth of the tree.
4. For the lower bound we take a long sequence of columns, each a small expander, and hubs that join $`d`$ consecutive vertices of a row. The hubs of different rows end at different places. Every bag that separates the graph then has a neighbourhood of size $`\Omega(kd)`$ inside one bag, or it is that large itself.

## Proof and review

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tree-partitions-pathwidth/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tree-partitions-pathwidth/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3748) with Claude Opus 5.6.

**Lean status:** full. Both theorems are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3442).
