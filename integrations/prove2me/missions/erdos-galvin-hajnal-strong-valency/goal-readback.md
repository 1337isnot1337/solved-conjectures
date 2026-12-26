# Countable coloring under the transversal hypothesis

Fix a vertex set $V$ of cardinality $\aleph_1$ and an index set $I$ of cardinality $\aleph_2$. Write $`\mathbb N=\{0,1,2,\ldots\}`$. Countable means at most countable, including finite and empty sets.

Assume there exist functions $f_i\colon V\to\mathbb N$ indexed by $i\in I$ such that for all distinct $i,j\in I$ the set
```math
\{x\in V\mid f_i(x)=f_j(x)\}
```
is countable. The agreement set may vary with the pair of indices.

Then every hypergraph $H\subseteq\mathcal P(V)$ satisfying both of the following conditions admits a coloring with countably many available colors.

1. Every edge $E\in H$ has cardinality exactly $\aleph_1$.
2. For every vertex $v\in V$ and every subfamily $S\subseteq H$, if $`E\cap F=\{v\}`$ for all distinct edges $E,F\in S$, then $S$ is countable. This is countable strong valency. The same vertex $v$ must serve for all pairs in $S$. For families of size zero or one the pairwise condition is vacuous.

More precisely, for each such $H$ there exists a single function $c\colon V\to\mathbb N$ such that for every edge $E\in H$ there are vertices $x,y\in E$ with $c(x)\ne c(y)$. These vertices are necessarily distinct and may depend on $E$. Two different colors on an edge suffice. The coloring need not use every natural number or be one of the functions $f_i$. If $H$ is empty, every coloring of $V$ qualifies.
