# Fractionally tree-α-fragile graph classes have bounded independence degeneracy

Claude and Cinna Davis · 27 December 2026

Many hard problems become easy on graphs that split along a tree into simple pieces. The **tree-independence number** measures this. It is the least $`k`$ for which the graph has a tree decomposition whose bags contain no $`k+1`$ pairwise non-adjacent vertices. A graph class is **fractionally tree-α-fragile** if in each of its graphs a random small part can be deleted so that the rest has bounded tree-independence number, however small a chance of deletion is demanded for each vertex. Planar graphs and intersection graphs of balls of similar size are examples.

A graph has **independence degeneracy** at most $`d`$ if every nonempty induced subgraph has a vertex with no $`d+1`$ pairwise non-adjacent neighbors. Greedy algorithms use such vertices. Clément Dallard, Martin Milanič, Andrea Munaro and Shizhou Yang asked how the two notions are related ([arXiv 2506.12424](https://arxiv.org/abs/2506.12424)).

> **Conjecture 1.4.** Every fractionally tree-α-fragile graph class has bounded independence degeneracy.
>
> **Question 7.3.** Do $`g`$-map graphs have bounded clique cover degeneracy?

**The conjecture is true, and the answer to the question is yes.**

- Suppose that $`\beta\gt\frac12`$ and that $`G`$ has a family of vertex sets such that every vertex lies in at least a fraction $`\beta`$ of them and each of them induces a graph of tree-independence number at most $`k`$. Then $`G`$ has independence degeneracy at most $`\frac{2k(k+1)}{2\beta-1}`$. For $`\beta=\frac12`$ no bound holds.
- The largest clique cover degeneracy of a $`g`$-map graph lies between $`2+\lfloor\sqrt{2g}\rfloor`$ and $`8+\sqrt{8g}`$. Here the neighborhoods are covered by cliques instead of measured by independent sets, and $`g`$ bounds the Euler genus of the surface.

## Idea

1. Take a graph of small tree-independence number and an independent set $`I`$ in it whose vertices all have many pairwise non-adjacent neighbors. Then $`I`$ is far from maximum. The proof gives weights to the neighbors that lie below the vertices of $`I`$ in the tree. Every bag has small weight, so a greedy choice along the tree finds a large independent set.
2. Let $`I`$ be a maximum independent set of $`G`$, and suppose that every vertex of $`G`$ has many pairwise non-adjacent neighbors. Since $`\beta\gt\frac12`$, some member of the family keeps a positive fraction of all pairs of a vertex of $`I`$ and one of its chosen neighbors.
3. By step 1 this member contains an independent set larger than $`I`$, a contradiction.

The statement on map graphs follows from Euler's formula.

## What remains open

We do not know whether the bound has to grow faster than linearly in $`k`$ for $`\frac12\lt\beta\lt1`$. For $`\beta=1`$ the best bound is $`k`$.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tree-alpha-fragile-independence-degeneracy/PROOF.md)
- [Program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tree-alpha-fragile-independence-degeneracy/check.py) that tests every counting step of the main lemma on 10,000 random graphs. The proof does not depend on it. `python3 check.py` takes about 15 seconds.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tree-alpha-fragile-independence-degeneracy/REVIEW.md)

**Lean status:** full. The theorem, its corollary and the results on map graphs are [formalized in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3481).
