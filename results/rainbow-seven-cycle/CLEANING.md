# Passing from walks to simple cycles without graph regularity

This supplies the cleaning step for the [density theorem](WALKS.md) and [threshold theorem](PROOF.md). It addresses Question 5 of [Plasma AI, *The seven-cycle case of the maximal anti-Ramsey conjecture*, Section 8](https://github.com/plasma-ai/erdos-809/blob/eb385a88c1c98f88cafcc7d833abfb86d63b8bfc/paper/c7_threshold.pdf#page=12). The conclusion of Lemma 4.1 of that paper is a known result. Here the proof of the path replacement step uses the spectral theorem and compactness of measures. It gives no numerical bound on the deletion rate.

## 1. Disjoint walks with few alternative routes

Fix an integer $`r\ge3`$. For graphs of order $`n`$ call a walk $`x_0,\ldots,x_r`$ scarce if the number of walks of length $`r`$ in the graph from $`x_0`$ to $`x_r`$ is at most $`\eta_n n^{r-1}`$, where $`\eta_n\to0`$.

**Lemma.** Every collection of pairwise edge-disjoint scarce walks has size $`o(n^2)`$. Repetitions within an individual walk are allowed.

**Proof.** Suppose along a sequence tending to infinity there are at least $`c n^2`$ such walks for some fixed $`c>0`$. We use two measures. One describes a uniformly sampled vertex. The other describes a uniformly sampled walk in this collection. Consecutive coordinates of the latter have bounded density relative to the measure of edges. No independence is required between the endpoints.

### Spectral coordinates

Give the vertices uniform probability measure. Let $`A`$ be the adjacency matrix and order the eigenvalues $`\lambda_j`$ of $`A/n`$ by decreasing absolute value. Take real eigenvectors $`\phi_j`$ orthonormal for the uniform probability measure. Pad with zeros past the dimension and map each vertex $`v`$ to the sequence

```math
z(v)=(\lambda_j\phi_j(v))_{j\ge1}.
```

By the spectral theorem,

```math
\sum_j\lambda_j^2=2e/n^2\le1,\qquad
\sum_j z_j(v)^2=d(v)/n\le1 .
```

The second identity follows from the diagonal of $`(A/n)^2`$. Use the compact metric space $`S=\{z:\sum_j z_j^2\le1\}`$ in the topology of coordinatewise convergence. This is a closed subspace of the countable product of $`[-1,1]`$.

Pass to a subsequence along which each eigenvalue converges to $`\ell_j`$, the law of $`z(v)`$ converges weakly to a probability measure $`\mu`$ on $`S`$, and the law of the tuple of coordinates of a uniformly sampled scarce walk converges weakly to $`\nu`$ on $`S^{r+1}`$. These subsequences exist by compactness. For $`\ell_j\ne0`$ define $`\psi_j(z)=z_j/\ell_j`$. These functions are orthonormal in $`L^2(\mu)`$ by coordinatewise second moments. Also $`\sum_j\ell_j^2\le1`$. Define in $`L^2(\mu\times\mu)`$

```math
W(x,y)=\sum_{j:\ell_j\ne0}\ell_j\psi_j(x)\psi_j(y).
```

The measure assigning mass $`1/n^2`$ to each ordered edge in spectral coordinates converges weakly to $`W\,d(\mu\times\mu)`$. To see this, test against a product of continuous functions $`a(x)b(y)`$. Before taking limits the integral is the matrix coefficient of $`A/n`$ between $`a(z(v))`$ and $`b(z(v))`$ in the normalized inner product. Removing eigenvalues past position $`J`$ costs at most $`\|a\|_\infty\|b\|_\infty/\sqrt{J+1}`$ by the operator norm bound. For the retained eigenvalues with nonzero limit, the corresponding terms converge by the formula for $`\psi_j`$. Those with zero limit contribute zero in the limit by orthonormality. Now let $`J`$ tend to infinity and approximate general continuous tests by finite sums of products. This proves the measure convergence. The edge measures are bounded above by the product vertex measures, so we may choose a symmetric measurable version with $`0\le W\le1`$.

For each position $`i`$ the distribution of the ordered edge at that position in a uniformly sampled scarce walk is bounded by $`1/c`$ times the ordered edge measure. Indeed no two walks in the collection use that edge. Testing against nonnegative continuous functions and taking limits proves

```math
\nu_{i,i+1}\ \le\ c^{-1}W\,d(\mu\times\mu).
```

In particular every individual marginal is absolutely continuous with respect to $`\mu`$.

### What the endpoints see

For vertices $`v,w`$ the number of walks of length $`r`$ from $`v`$ to $`w`$, divided by $`n^{r-1}`$, is

```math
\sum_j\lambda_j^{r-2}z_j(v)z_j(w).
```

For arbitrary $`x,y\in S`$ the tail of the same expression is bounded by $`(J+1)^{-(r-2)/2}`$ after $`J`$ terms, by Cauchy–Schwarz. Since $`r\ge3`$, these kernels converge uniformly on $`S\times S`$ to the continuous kernel

```math
L_r(x,y)=\sum_j\ell_j^{r-2} x_j y_j .
```

Consequently $`L_r(x_0,x_r)=0`$ for $`\nu`$-almost every tuple. For example the expectation of its absolute value tends to zero by scarcity and uniform convergence.

We need a path-integral formula for this kernel even if the joint law of the two endpoints is singular. For every $`x`$ outside a single $`\mu`$-null set, the row $`W(x,\cdot)`$ has $`L^2(\mu)`$ expansion $`\sum_{j:\ell_j\ne0}x_j\psi_j`$. Indeed the series converges in row norm since $`\sum_j x_j^2\le1`$, and the rows so obtained represent the defining product-space series for $`W`$. The integral operator with kernel $`W`$ has $`\psi_j`$ as eigenvectors with eigenvalues $`\ell_j`$. Pairing two such rows through the operator raised to the power $`r-2`$ shows, for **every pair** of endpoints outside that null set, that

```math
L_r(x,y)=\int W(x,t_1)W(t_1,t_2)\cdots W(t_{r-1},y)
\,d\mu(t_1)\cdots d\mu(t_{r-1}).
```

This applies to $`\nu`$-almost every tuple by the marginal bounds.

### Positivity along a typical tuple

Let $`E=\{(x,y):W(x,y)>0\}`$. Choose nested finite measurable partitions of $`S`$ generating its Borel sets, for instance by successive dyadic subdivision of finitely many coordinates. For $`\mu\times\mu`$-almost every point of $`E`$, the proportion of $`E`$ in the product of the two containing cells tends to one. The same holds when fixing one coordinate and averaging only over the cell of the other. These statements follow by conditional expectation of $`\mathbf1_E`$ on the increasing product or one-sided sigma algebras, using the martingale convergence theorem.

For $`\nu`$-almost every tuple, all consecutive pairs belong to $`E`$ and have these properties, by the consecutive marginal bounds. Choose a fine enough common level of the partitions for this tuple. Keep its endpoints fixed and independently sample each internal coordinate from $`\mu`$ conditioned on its containing cell of positive measure. For each of the $`r`$ pairs the probability of lying outside $`E`$ is below $`1/(2r)`$. For the first and last pairs use the one-sided statement. By the union bound the entire product in the path integral is positive on a set of positive measure. Hence $`L_r(x_0,x_r)>0`$, a contradiction. This proves the lemma.

## 2. Cleaning

Use $`\eta_n=n^{-1/2}`$. For each $`r=3,4,5`$ take a maximal edge-disjoint collection of scarce walks of that length in the original graph. Delete the union of the edges in these three collections. The lemma bounds the cost by $`o(n^2)`$. Denote the remaining graph by $`H`$.

Every walk in $`H`$ of one of those lengths has more than $`n^{r-1}/\sqrt n`$ alternatives with the same endpoints and length in the original graph, by maximality. For distinct endpoints the number of choices with a repeated vertex or an internal vertex in any prescribed set of at most three other vertices is $`O_r(n^{r-2})`$ by fixing a coincidence. Thus we may replace the walk by a simple path in the original graph avoiding that set.

For completeness, here is the final walk-to-cycle step of [Plasma AI, Lemma 4.1](https://github.com/plasma-ai/erdos-809/blob/eb385a88c1c98f88cafcc7d833abfb86d63b8bfc/paper/c7_threshold.pdf#page=7). Mark one occurrence each of two distinct edges of a closed seven-walk of $`H`$.

- For disjoint marks oriented $`ab,cd`$, let the gaps go from $`b`$ to $`c`$ and $`d`$ to $`a`$, the first no longer than the second. If the lengths are one and four, retain $`a,b,c,d`$ and replace the other gap by a path avoiding $`b,c`$. For lengths two and three, write the first gap as $`b,x,c`$. If $`x`$ is fresh retain $`a,b,x,c,d`$ and replace the other gap avoiding $`b,x,c`$. If $`x=a`$, retain $`b,a,c,d`$ and replace the four-walk from $`d`$ through the second gap and then to $`b`$. If $`x=d`$, retain $`a,b,d,c`$ and replace the four-walk from $`c`$ through $`d`$ and the second gap to $`a`$. In both cases avoid the two retained internal vertices.
- For adjacent marks $`ba,ac`$, orient the first from $`b`$ to $`a`$. If the second goes from $`a`$ to $`c`$, the gaps are an $`a`$-return and a $`c`$-to-$`b`$ walk. If the latter has odd length, use it. Otherwise its length is at least two, so the return has odd length at most three and the two marked edges extend it to an odd $`b`$-to-$`c`$ walk of length at most five. If the second mark goes from $`c`$ to $`a`$, the gaps start at $`a`$ and end at $`c,b`$. Both have positive length. Prepend the appropriate marked edge to the even gap to get an odd walk between $`b,c`$ of length at most five. In each case add backtracks if necessary to reach length five and replace by a simple path avoiding $`a`$.

The replacements give a simple seven-cycle in the original graph containing both marks. This proves the cleaning assertion used in both arguments.
