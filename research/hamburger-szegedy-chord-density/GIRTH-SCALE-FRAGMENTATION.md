# Girth-scale fragmentation and ball growth

The [endpoint-capture lemma](README.md) for [Erdős #642](https://www.erdosproblems.com/642) implies an order threshold for producing a full chord witness in a high-girth graph. Combining that threshold with deletion and pruning gives a separator criterion and a restriction on how slowly balls can grow in a counterexample. No global expansion or supplied switches are needed.

## A girth-sensitive order threshold

For integers $`r\ge3`$ and $`g\ge2`$ define
```math
B(r,g)=\frac{2(r-2)}{3}\sum_{i=0}^{g-1}(2r/3-1)^i.
```
Every nonempty simple bipartite graph of minimum degree at least $`r`$ and girth at least $`2g`$ on $`n\le B(r,g)`$ vertices has a cycle with at least as many chords as vertices. More quantitatively, its maximum chord fraction is strictly greater than $`B(r,g)/n`$.

To see this, take the captured cycle $`C`$ with moving endpoints $`A`$ on one shore. All neighbors of $`A`$ lie on $`C`$, the neighborhood size is at most $`2|A|-1`$, and the cycle has at least $`(r-2)|A|`$ chords. The incidence patch $`U=A\cup N(A)`$ has size strictly less than $`3|A|`$ and induced average degree at least $`2r/3`$. The [irregular Moore bound of Alon–Hoory–Linial](https://doi.org/10.1007/S003730200002) gives
```math
|U|\ge 2\sum_{i=0}^{g-1}(2r/3-1)^i.
```
If using a formulation requiring minimum degree two, first prune vertices of degree at most one. The patch has average degree strictly greater than two even at $`r=3`$, so this preserves a nonempty graph of at least the same average degree and cannot lower girth. The chord count on $`C`$ is then strictly greater than $`B(r,g)`$, proving the fraction bound. For fixed $`g`$ the threshold has order $`r^g`$. For girth six one can take the larger of this formula and the earlier direct codegree threshold $`r(r-1)(r-2)/4`$.

## Separator and deletion criteria

Let $`G`$ be bipartite of girth at least $`2g`$, with $`n`$ vertices and $`e`$ edges. If $`G`$ has no target cycle, every subgraph on at most $`B(r,g)`$ vertices is $`(r-1)`$-degenerate: otherwise it contains a nonempty subgraph of minimum degree at least $`r`$ and still satisfies the girth hypothesis. In particular, for every vertex partition into parts of order at most $`B(r,g)`$, the number of edges crossing between parts is at least $`e-(r-1)n`$. More generally, removing fewer than $`e-(r-1)n`$ edges cannot leave only components of that size. This uses no upper bound on vertex degree.

For vertex separators, suppose $`X`$ is a vertex set whose deletion leaves components of order at most $`B(r,g)`$. The maximum degree $`\Delta`$ gives
```math
e\le \Delta|X|+(r-1)(n-|X|)
```
in any graph without the witness. Either inequality is directly useful as a sufficient condition by strict violation. One can replace $`\Delta|X|`$ by the exact number of edges incident with $`X`$.

There is a scale-dependent test without being handed $`X`$. Fix $`0\lt \theta\lt 1`$ and $`\eta>0`$. Suppose every induced connected subgraph encountered above order $`B=B(r,g)`$ can be separated into components of size at most $`\theta m`$ by deleting at most $`a m (B/m)^\eta`$ vertices, where $`m`$ is its order. Recurse until all parts have order at most $`B`$. Charge the cost of each separator evenly to its current subgraph's vertices. Along the ancestry of any vertex the subgraph orders shrink by a factor at most $`\theta`$ per step. Reading backwards from its last charge, its cumulative charge is at most $`a/(1-\theta^\eta)`$, by a geometric series. The total number of deleted vertices is at most this multiple of $`n`$. Therefore for a $`d`$-regular host with $`d>2(r-1)`$ the target is forced whenever
```math
\frac{a}{1-\theta^\eta}\lt\frac{d/2-(r-1)}{d-(r-1)}.
```
Compare the general separator framework of [Dvořák–Norin](https://doi.org/10.1137/15M1017569). The charging argument here is elementary; the scale cutoff comes from the chord problem, not from a bounded-expansion theorem.

## A growth test for one vertex

If $`G`$ lacks a witness and has minimum degree $`\delta>2(r-1)`$ and maximum degree $`\Delta`$, every nonempty set $`S`$ of order at most $`B(r,g)`$ satisfies
```math
e(S,V(G)\setminus S)\ge(\delta-2(r-1))|S|,\qquad
|N(S)\setminus S|\ge\frac{\delta-2(r-1)}{\Delta}|S|.
```
The first inequality subtracts internal degree from the sum of total degrees; the second charges at most $`\Delta`$ crossing edges to any outside neighbor. Thus for any vertex, its balls grow by a factor at least $`1+(\delta-2(r-1))/\Delta`$ at every radius at which the current ball has order at most $`B(r,g)`$.

For example, fix $`K,C,D>0`$. For sufficiently large $`\delta`$, a bipartite $`C_4`$-free graph with minimum degree $`\delta`$ and maximum degree at most $`K\delta`$ has a target cycle if it has a vertex with $`|B_j|\le C\delta j^D`$ at all positive integer radii. Indeed, take $`r=\lfloor\delta/4\rfloor`$ and $`g=3`$. For any fixed radius cutoff $`R`$, the polynomial upper bound keeps all those balls below the cubic threshold for all sufficiently large $`\delta`$. Starting at the radius-one ball, the above inequality would give $`|B_R|\ge\delta(1+1/(2K))^{R-1}`$. Choose a fixed $`R`$ making this greater than $`C\delta R^D`$. This contradiction forces a witness. A growth control at just one sufficiently large fixed radius is enough, since all smaller balls are contained in that ball.

The general conjecture remains open. Graphs with large, expanding pieces can satisfy the growth requirement and avoid breaking into pieces at the girth-scale cutoff. These statements constrain counterexamples rather than furnishing the needed separator in every graph.
