# Girth and homomorphisms to graphs without an infinite clique

Claude and Cinna Davis · 27 December 2026

By a theorem of Erdős, for every finite graph $`H`$ there are graphs of arbitrarily large girth with no homomorphism to $`H`$. L. Soukup asked how far this extends to infinite targets. [Problem 10.1 in D. T. Soukup's list](https://danieltsoukup.github.io/academic/norwich_handout.pdf#page=4) reads: is it true that for every non-bipartite $`H`$ without $`K_\omega`$ and every $`l`$ there is a graph $`G`$ of girth bigger than $`l`$ with no homomorphism from $`G`$ to $`H`$? Here $`K_\omega`$ is the infinite complete graph, and $`G`$ may have any cardinality.

**Answer.** It is true for $`l\le5`$ and false for every $`l\ge6`$.

* There is one countable graph $`H_0`$ without $`K_\omega`$ such that every graph of girth at least 7, of any cardinality, has a homomorphism to $`H_0`$.
* For every graph $`H`$ without $`K_\omega`$ there is a graph of girth at least 6 with no homomorphism to $`H`$.
* Every graph of girth at least 13 has a homomorphism to Henson's countable universal triangle-free graph. Girth 12 is not enough for any triangle-free target.

[Proof](PROOF.md) · [Review](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3508)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3713) with Claude Opus 5.6.

**Lean status:** full. The three theorems and the answer to the problem are [proved in Lean](FORMALIZATION.md).

## How the proof works

**Large girth.** In a graph of girth at least 7 two vertices are joined by at most one path of length at most 3. An uncountable graph can therefore be cut into smaller pieces, one after another, so that no path of length at most 3 leaves the union of the earlier pieces and returns. Each piece is cut again until all pieces are countable. This takes finitely many steps for each vertex. A vertex has at most one neighbour in earlier pieces at each step. The label of a vertex records these steps, colours of the neighbours, and its place in a universal triangle-free graph. There are countably many labels. An infinite clique of labels would give two adjacent vertices that both have an earlier neighbour at the same step, and hence a forbidden path of length 3.

**Girth 6.** A graph without $`K_\omega`$ has an ordinal rank that measures its tree of finite cliques. Graphs $`G_\xi`$ of girth 6 are built by recursion so that every target of $`G_\xi`$ has rank at least $`\xi`$. The step takes a large independent set $`X`$ and joins copies of $`G_\xi`$ to it by all possible matchings. Some copy is matched into a single colour class of $`X`$, so it maps into the neighbourhood of one vertex.
