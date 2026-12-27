# D1. Bilevel sizes and two real functions

All three definitions belong to `Prove2MeErdosMoserBilevelSubgraphs`. Natural numbers include zero.

## `HasBilevelSize`

Let $`V`$ be any vertex type, possibly empty or infinite. Let $`G`$ be any simple undirected graph on $`V`$, and let $`k`$ be any natural number. Write $`u\sim_G v`$ for adjacency.

The assertion $`\mathrm{HasBilevelSize}(G,k)`$ means that there exist a natural number $`r`$ and a family of finite subsets $`P_{i,b}\subseteq V`$, indexed by every pair $`(i,b)\in\{0,\ldots,r-1\}\times\{0,1\}`$, satisfying all three conditions below. The labels $`0,1`$ stand for false and true, respectively.

**1.** For every two distinct index pairs $`(i,b)\ne(j,c)`$, one has $`P_{i,b}\cap P_{j,c}=\varnothing`$. This includes the two sides of a single index and every choice of sides at different indices.

**2.** For every $`i<r`$, every $`u\in P_{i,0}`$ and every $`v\in P_{i,1}`$, one has $`u\sim_G v`$.

**3.** The exact equality
```math
   \sum_{i=0}^{r-1}|P_{i,0}|\,|P_{i,1}|=k
```
holds in the natural numbers.

Thus $`k`$ counts the selected cross edges within the pairs of sides. Edges within a side, between different indices, or involving unused vertices are unrestricted and do not enter the sum. The family need not cover $`V`$. Either or both sides at any index may be empty, in which case its adjacency requirement is vacuous and its contribution is zero. When $`r=0`$ the index set is empty, both universal conditions are vacuous and the sum is zero. In particular every graph admits size zero. There is no finiteness requirement on the entire edge set.

## `leadingTerm` and `deficitScale`

For every natural number $`m`$, viewed as a real number inside the formulas, define
```math
\begin{aligned}
\mathrm{leadingTerm}(m)&=\frac{\exp(1)}{2\sqrt{2}}\,\sqrt m\,\log m,
\\ \mathrm{deficitScale}(m)&=\sqrt m\,\log(\log m).
\end{aligned}
```
Both functions take real values. Square roots are nonnegative and the logarithm is the real natural logarithm with the convention $`\log 0=0`$. In particular both functions are defined and equal to zero at $`m=0`$ and at $`m=1`$. No positivity condition is imposed on either value.
