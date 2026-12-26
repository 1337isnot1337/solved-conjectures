# Rows and strong valency

Fix a vertex set $V$ of cardinality $\aleph_1$ and an index set $I$ of cardinality $\aleph_2$. Only their sizes matter. Throughout, countable means at most countable, including finite and empty sets, and $\mathbb N$ includes zero.

**Transversal hypothesis.** There exists a family of functions $f_i\colon V\to\mathbb N$, one for each $i\in I$, such that for every pair of distinct indices $i,j\in I$ the agreement set
```math
\{x\in V\mid f_i(x)=f_j(x)\}
```
is countable. This set may depend on the pair.

**Countable strong valency.** Let $H$ be any set of subsets of $V$. Edges have no multiplicities or size restrictions, so even the empty set is allowed. The family $H$ has countable strong valency if, for every $x\in V$, every subfamily $S\subseteq H$ satisfying
```math
E\cap F=\{x\}\qquad\text{for all distinct } E,F\in S
```
is countable. When $S$ has at least two members, each contains $x$ and their remainders after removing $x$ are pairwise disjoint. For an empty or one-member subfamily the intersection condition holds vacuously, even if its sole edge omits $x$. The count applies to the edges in $S$, without requiring all edges through $x$ to form a countable family.
