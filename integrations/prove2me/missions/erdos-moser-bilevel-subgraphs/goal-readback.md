# G1. Statement of `Prove2MeErdosMoserBilevelSubgraphs.sharp_bilevel_bounds`

Natural numbers include zero. Write $`[s]=\{i\in\mathbb N:i<s\}`$, so $`[0]=\varnothing`$. For a simple undirected graph $`G`$ on a vertex set $`V`$, write $`E(G)`$ for its set of unordered edges.

Say that $`G`$ **admits bilevel size** $`k\in\mathbb N`$ if there exist $`r\in\mathbb N`$ and finite vertex sets $`A_i,B_i\subseteq V`$ for every $`i\in[r]`$ such that

the $`2r`$ indexed sets are pairwise disjoint, including $`A_i\cap B_i=\varnothing`$ for each $`i`$,

for every $`i\in[r]`$, every $`u\in A_i`$ and every $`v\in B_i`$, the edge $`\{u,v\}`$ belongs to $`E(G)`$, and

$`\sum_{i\in[r]} |A_i|\,|B_i|=k`$.

Only these cross edges count. Other edges may be present, and vertices may be unused. Empty sides are allowed and contribute zero. The empty family witnesses size zero in every graph.

For each $`m\in\mathbb N`$ put
```math
L(m)=\frac{\exp(1)}{2\sqrt 2}\sqrt m\,\log m,
\qquad D(m)=\sqrt m\,\log(\log m).
```
These real expressions use the nonnegative square root and the natural logarithm extended by $`\log 0=0`$. Both vanish at $`m=0,1`$. All comparisons of integers with real expressions use the integers' real values.

## Assertion

There exist real numbers $`c,C`$ with $`0<c\le C`$ and a natural number $`M`$ such that **for every natural number $`m\ge M`$, both of the following hold**.

**1.** There exists a natural number $`t`$ satisfying
```math
   L(m)-C D(m)\le t
```
such that for every vertex type $`V`$ and every simple graph $`G`$ on $`V`$, if $`V`$ is finite and $`|E(G)|=m`$, then for every natural number $`k\le t`$, the graph $`G`$ admits bilevel size $`k`$.

**2.** There exist a natural number $`n`$ and a simple graph $`H`$ on $`[n]`$ with exactly $`m`$ edges such that for every natural number $`k`$, if $`H`$ admits bilevel size $`k`$, then
```math
   k\le L(m)-c D(m).
```

The constants and threshold $`M`$ are common to both clauses and all eligible $`m`$. For a given $`m`$, a single $`t`$ works across all the finite graphs in the first clause, including both endpoints $`k=0,t`$. The witnessing sets may depend on the graph and on $`k`$. The second clause allows a separate choice of $`n,H`$ for each $`m`$, with the same $`H`$ bounding every size it admits, even if there are gaps in its set of sizes. There is no requirement that $`n`$ be positive or that any graph lack isolated vertices. The assertion imposes no condition for $`m<M`$.
