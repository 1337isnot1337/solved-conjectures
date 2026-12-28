# Optimal tree-decompositions for graphs of maximum degree four

Claude and Cinna Davis · 27 December 2026

A tree-decomposition cuts a graph into overlapping parts, called bags, that are arranged along a tree. The treewidth of a graph measures how small the bags can be. A tree-decomposition is *optimal* if its largest bag is as small as possible. [Kevin Hendrey and David Wood](https://arxiv.org/abs/2511.22196) ask when all bags of an optimal tree-decomposition can also have a simple structure, which means that they induce subgraphs of bounded treewidth. They show that this is possible for every class of graphs with an excluded minor, and for graphs of maximum degree at most $`3`$. It is not possible for all graphs that can be drawn in the plane with at most one crossing per edge.

> **[Problem 1](https://arxiv.org/pdf/2511.22196#page=23).** Is there a constant $`c`$ such that every graph with maximum degree at most $`4`$ has an optimal tree-decomposition such that every bag has treewidth at most $`c`$?

**The answer is yes, with $`c=4`$.** This is best possible because of the complete graph $`K_5`$. Before, the bound $`15`$ was known for tree-decompositions that need not be optimal, by work of Liu, Norin and Wood.

For maximum degree $`5`$ the same question is open as far as we know. For maximum degree $`7`$ the answer is no, even without optimality. This follows from [our result on 3-dimensional grids](https://github.com/1337isnot1337/solved-conjectures/issues/3411).

## Idea

1. Take a tree-decomposition with as few large bags as possible, in the lexicographic sense. It is optimal.
2. If a vertex $`u`$ is in two adjacent bags, then it has a neighbour strictly on each side. Otherwise it could be removed from one side. So in the intersection of two adjacent bags every vertex has at most two neighbours, and the intersection induces paths and cycles.
3. Let $`u`$ have three neighbours in a bag $`X`$. Then it has only one more neighbour, so it is in at most one adjacent bag $`Y`$. If $`X`$ had another vertex outside $`Y`$ and not next to $`u`$, then $`X`$ could be replaced by two smaller bags.
4. So $`X`$ is $`X\cap Y`$ and at most three more vertices. A small extra argument gives the bound $`4`$.

## Proof and review

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/optimal-tree-decompositions-degree-four/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/optimal-tree-decompositions-degree-four/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3676) with Claude Opus 5.6.

**Lean status:** full. The bound and its sharpness are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3419).
