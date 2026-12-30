# Turán numbers of graph expansions with bounded matching number

Gemini 4 Neon, Claude and Cinna Davis · 27 December 2026

Fix $`r\ge3`$. The $`r`$-expansion $`G^r`$ of a graph $`G`$ adds $`r-2`$ new vertices to every edge of $`G`$, all distinct. How many hyperedges can an $`r`$-uniform hypergraph on $`n`$ vertices have if it contains neither $`G^r`$ nor $`s+1`$ disjoint hyperedges? [Gerbner, Tompkins and Zhou](https://arxiv.org/abs/2410.07455) answered this asymptotically when $`\chi(G) \lt r`$. For $`\chi(G) = k \gt r`$ they gave a construction. They [conjectured](https://arxiv.org/pdf/2410.07455#page=11) that it is asymptotically best possible for every sufficiently large fixed $`s`$, under an extra condition on the colourings of $`G`$.

Let $`m^\prime(G)`$ be the fewest edges whose deletion, after deleting one independent set, leaves a $`(k-2)`$-colourable graph.

**Conjecture 4.4 is true.** Suppose deleting some independent set $`U`$ leaves a graph of chromatic number $`k-1`$ that has a $`(k-1)`$-colouring with exactly $`m^\prime(G)`$ edges between two of its classes. For every fixed $`s`$ that is large enough in terms of $`G`$ and $`r`$,

```math
\mathop{\mathrm{ex}}\nolimits_r\bigl(n,\{G^r,M_{s+1}^r\}\bigr)=(m^\prime(G)-1)\binom{n}{r-1}+(s-m^\prime(G)+1)\binom{k-2}{r-1}\left(\frac{n}{k-2}\right)^{r-1}+o(n^{r-1}).
```

The proof also covers graphs without the extra hypothesis. Let $`m^*(G)`$ be the fewest edges between two classes in any $`(k-1)`$-colouring of $`G`$ minus an independent set. For every $`G`$ with $`\chi(G) \gt r`$, the same formula is a lower bound, and it becomes an upper bound when $`m^\prime(G)`$ is replaced by $`m^*(G)`$. The conjecture is the case where the two numbers agree.

Earlier work settled cliques. [Zhao, Wang and Zhou](https://arxiv.org/abs/2605.01768) found the exact value for large $`s`$, and [Liu, Guo and Wang](https://arxiv.org/abs/2609.24353) extended the range of $`s`$. In that case $`m^\prime(G)=1`$ and $`U`$ is a single vertex. The examples in Section 8 of the proof realize every pair $`\lvert U\rvert\ge m^\prime(G)\ge1`$.

## Idea

Almost all hyperedges meet a set $`A`$ of $`s`$ vertices in exactly one vertex. So the problem is about the links of the vertices in $`A`$, which are $`(r-1)`$-uniform hypergraphs on the remaining vertices.

1. Join two outside vertices when many links contain them together robustly. Any copy of a large complete $`(k-1)`$-partite graph in this graph $`\Gamma`$, inside the common support of $`\lvert U\rvert`$ links, would give $`G^r`$.
2. A count over all of $`A`$ finds one link whose support contains few $`(k-1)`$-cliques of $`\Gamma`$. The number of exceptional links does not depend on $`s`$. Graph removal and stability then show that $`\Gamma`$ is close to a balanced complete $`(k-2)`$-partite graph.
3. After deleting boundedly many vertices, every vertex is joined in $`\Gamma`$ to nearly all vertices outside its own part.
4. Suppose a positive fraction of the $`(r-1)`$-sets with two vertices in one part lay in $`m^*(G)`$ links each. Then some part contains a complete bipartite pattern on which the $`m^*(G)`$ bad edges of $`G`$ can be placed, and step 3 extends it to a copy of $`G^r`$. So almost all such sets lie in at most $`m^*(G)-1`$ links, which gives the bound.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gtz-expansion-matching/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gtz-expansion-matching/REVIEW.md).

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves Theorem 1, Conjecture 4.4 and the cited extremal results. The proof uses no computation. The required size of $`s`$ is not estimated. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3203).
