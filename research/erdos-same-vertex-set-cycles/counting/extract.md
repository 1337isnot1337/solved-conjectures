# Growing girth at almost the Erdős–Sauer threshold

This extends the [fixed-girth extraction](../README.md) for [Erdős 585](https://www.erdosproblems.com/585). Throughout, $`\ell(x)=\log\log(x+\mathrm e^{\mathrm e})`$ and $`\log^* x`$ counts the number of natural logarithms needed to reach at most one.

**Theorem.** Fix integers $`r\ge3`$, $`A\ge1`$, and $`m_0\ge1`$. For a suitable constant $`C`$, every simple graph on $`n`$ vertices with average degree at least

```math
 C^{1+\log^* n}\ell(n)
```

contains a bipartite $`r`$-regular subgraph of some order $`m\ge m_0`$ and girth greater than $`\ell(m)^A`$.

**Application.** For any fixed $`a>0`$ we may obtain, under a bound of the same form, two edge-disjoint spanning linear forests on one common support of size $`m\ge m_0`$, each with at most

```math
 m\exp(-\ell(m)^a)
```

paths. Indeed fix $`r=4d`$ for one fixed $`d\ge10^{50}`$ and use the [path-cover theorem](README.md) with $`A>a`$, increasing $`m_0`$ first. If $`a>1`$, this simultaneously beats any fixed inverse power of $`\log m`$ as a fraction of the support. We can make the same deduction for any fixed number of forests by taking more factors.

There are two losses relative to the same-vertex-set cycles problem. The factor depending on the iterated logarithm in the degree bound is unbounded. More importantly the forests can still have unboundedly many paths, and may have unrelated endpoints. No lower bound on $`m`$ as a fixed fraction of $`n`$ is asserted.

## Proof

We use [Chakraborti, Janzer, Methuku and Montgomery, Theorems 1.4 and 1.13](https://arxiv.org/pdf/2411.11785v2#page=2). The first gives a nonempty $`D`$-regular subgraph at average degree $`C_0 D^2\log\log n`$, for integers $`n,D\ge3`$. The second says that at average degree $`u`$ and maximum degree at most $`\lambda u`$ one may take any positive integral regular degree up to $`c(\lambda)u`$. The rapid size decrease in the proof is inspired by [Draganić, Lemma 3.1](https://arxiv.org/pdf/2610.16572#page=5).

Choose an integer $`r'\ge\max(r,m_0)`$. Fix a large integer $`b\ge100`$ with $`c(12)b/3\ge r'`$ and then a small $`\epsilon>0`$ with $`2b\sqrt{\epsilon}\le1/4`$. Consider a bipartite $`D`$-regular graph $`H`$ on $`M`$ vertices, with $`D\ge b`$. Put $`h=\lceil\ell(M)^A\rceil`$. There are two possibilities.

### A sparse random sample suffices

Keep every edge independently with probability $`p=b/D`$. We show that the expected number of retained cycles of lengths three through $`h`$ is at most $`M`$ under either of the following conditions.

1. $`D\ge b^{2(h+1)}`$.
2. Every set of at most $`(2D)^{h+2}`$ vertices induces a graph of average degree at most $`\epsilon D`$.

For the first, at length $`j`$ use the upper bound $`MD^{j-1}`$ on the number of cycles, by choosing a start and all but the last step. The sum of the expectations is at most $`M\sum_{j=3}^h b^j/D\le M`$.

For the second, every ball of radius $`h`$ has at most $`(2D)^{h+2}`$ vertices. Every nonempty induced subgraph of that ball has minimum degree at most $`\epsilon D`$. Order by successive minimum-degree deletion. The strictly upper triangular part of its adjacency matrix has row sums at most $`\epsilon D`$ and column sums at most $`D`$. As in the [local norm estimate](README.md#local-norm-estimate), the norm of the full matrix is at most $`2\sqrt{\epsilon}D`$. At each starting vertex, count the original simple cycles of length $`j\le h`$ by the closed walks in its ball, at most $`(2\sqrt{\epsilon}D)^j`$ by the diagonal entry of the matrix power. Each **simple cycle** survives with probability $`p^j`$, so the expectation summed over lengths is at most $`M\sum_{j=3}^h(2b\sqrt{\epsilon})^j\le M`$.

Delete one edge per surviving short cycle that is still present. Also discard all edges incident with any vertex of sampled degree above $`4b`$. For such a sampled-degree variable $`X`$, the expected loss charged to that vertex is at most

```math
 \mathbb E[X\,\mathbf 1_{\{X>4b\}}]\le\mathbb E[X^2]/(4b)\le (b+1)/4.
```

The expected number of remaining edges is at least $`M(b/2-1-(b+1)/4)\ge Mb/6`$. Some outcome has average degree at least $`b/3`$ and maximum degree at most $`4b`$. Theorem 1.13 supplies an $`r'`$-regular subgraph. Thin it to regular degree $`r`$ on the same vertices by retaining $`r`$ perfect matchings from a factorization. Its order $`m`$ is at least $`r'+1`$ and its girth exceeds $`h\ge\ell(m)^A`$.

### Otherwise pass to a much smaller regular graph

If both conditions fail there is a set of at most

```math
 (2D)^{h+2}\le f(M)=\exp\left(B\,\ell(M)^{2A}\right)
```

vertices of induced average degree above $`\epsilon D`$, where $`B`$ depends only on $`b,A`$. Its maximum degree is at most $`D`$. Thus for a fixed $`0<\eta\le1/2`$, say $`\eta=\min(1/2,c(1/\epsilon)\epsilon)`$, Theorem 1.13 supplies a regular subgraph of degree $`\lfloor\eta D\rfloor`$ whenever that is positive. Start again on that graph.

Choose a fixed $`M_*`$ so large that $`f(x)\le x/2`$ and $`f(f(x))\le\log x`$ for all $`x\ge M_*`$. The latter holds because $`\log f(f(x))=O_{A,B}((\log\ell(x))^{2A})=o(\ell(x))`$. As long as the orders are at least $`M_*`$, there can be at most $`2\log^* n+1`$ successive decreases of this kind. Each costs at most a factor of $`2/\eta`$ in degree while $`D\ge 2/\eta`$.

To start, keep a bipartite subgraph with at least half the host edges, and apply Theorem 1.4 with

```math
 D=\left\lceil\max(M_*,b,2/\eta)
               (2/\eta)^{2\log^*n+2}\right\rceil .
```

This is possible by the degree assumption for sufficiently large $`C`$. Throughout the allowed decreases the degree stays above $`M_*`$ and $`b`$, so simplicity prevents reaching an order below $`M_*`$. The sampling case must therefore occur. This proves the theorem.
