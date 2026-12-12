# Proof of the near-complete estimate

Use the [notation and statement](README.md). All logarithms are natural. We may add isolated vertices to any pattern to bring it to n vertices.

## Upper bound

Let a fixed pattern have h edges. In a uniformly chosen host with $`N-m`$ edges the probability that some permutation places every pattern edge in the host is at most
```math
 n!\frac{\binom{N-h}m}{\binom Nm}
 \le \exp(n\log n-mh/N).
```
An unavoidable pattern has probability one of occurring. Combining with $`h\le N`$ proves the upper bound. At $`m=0`$ there is equality with N.

## At most $`n^{5/4}`$ deletions

Put $`c_r=\binom r2`$ and
```math
 M=\max\{c_r m,\lceil2n\log n\rceil\}.
```
For n large, $`n\log n\lt M\lt n^{3/2-1/8}`$. By [Bucić, Draganić and Sudakov, Theorem 1.1](https://arxiv.org/pdf/1912.04889#page=2) there is a fixed graph F with $`\gg n^3\log n/M`$ edges that occurs in every n-vertex graph missing at most M pairs. Indeed, for fewer missing pairs one may trim the host to the specified edge count.

Make an r-graph H from **all** r-sets containing at least one pair of F. For any r-graph host with m missing edges, mark every pair lying in one of these missing edges. At most $`c_r m`$ pairs are marked, so some permutation takes F to unmarked pairs. Under this same permutation every edge of H belongs to the host. Counting pair extensions gives
```math
 |E(H)|\ge
 \frac{|E(F)|}{c_r}\binom{n-2}{r-2}
 \gg_r \min\left\{n^r,\frac{n^{r+1}\log n}{m}\right\}.
```

## More than $`n^{5/4}`$ deletions

Here $`p=m/N`$ and $`0\lt p\le1-\delta`$. We use complete partite copies as in [Bucić et al., Appendix A](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=29), keeping track of relative density up to the complete host.

### Choosing one class

In a partite system with a first class of size a let D be the fraction of possible crossing edges present. Suppose $`s\le aD/2`$ is a positive integer. Some s-set in the first class has common link of relative density at least $`D^{2s}`$ in the remaining classes.

In fact, the mean relative density of such a link is the average of $`\binom ds/\binom as`$ over the tuples in the other classes, where d is the number of first-class extensions. Its mean degree is $`aD`$. Convexity of the binomial polynomial on $`[s-1,\infty)`$, extended by zero below $`s-1`$, gives a lower bound
```math
 \prod_{i=0}^{s-1}\frac{aD-i}{a-i}\ge D^{2s}.
```
For convexity, on that interval the polynomial is a product of nonnegative increasing linear factors divided by a constant. Each ratio is at least $`D^2`$ since $`i\le aD/(1+D)`$.

### Parameters and iteration

Set
```math
 \gamma=\frac1{32r},\qquad
 s=\left\lfloor\left(\frac{\delta\gamma\log n}{2^r p}\right)^{1/(r-1)}\right\rfloor,\qquad
 t=\lfloor n^{1-2\gamma}\rfloor,\qquad
 a=\left\lfloor\frac n{2r}\right\rfloor .
```
Uniformly here $`s\to\infty`$ and $`s\le n^{1-3\gamma}`$ for large n. Indeed $`p\ge n^{5/4-r}`$, giving
```math
 s\ll_r n^{1-1/(4(r-1))}(\log n)^{1/(r-1)}.
```

After removing at most $`\delta n/(2r)`$ vertices we retain at least $`(1-\delta/2)N`$ possible r-sets. This follows by charging each removed vertex at most $`rN/n`$ sets. At most m of the retained sets are missing. Thus the density is at least
```math
 D_0=1-\frac{p}{1-\delta/2},\qquad
 -\log D_0\le\frac{p}{1-\delta/2-p}\le\frac{2p}{\delta}.
```
Randomly choosing r disjoint a-sets in the remaining vertices shows that some such classes have crossing density at least $`D_0`$.

Choose an s-set in each of the first $`r-1`$ classes by the common-link estimate, passing to its common link after each choice. Every density lower bound through the last step is at least
```math
 D_0^{(2s)^{r-1}}\ge
 \exp\left(-2^r p s^{r-1}/\delta\right)\ge n^{-\gamma}.
```
This proves inductively that the required $`s\le aD/2`$ always holds, since $`s\le n^{1-3\gamma}`$. The last class still has at least $`a n^{-\gamma}\ge t`$ allowable vertices. We have found a complete partite r-graph with class sizes $`s,\ldots,s,t`$.

### Packing copies

Each copy uses at most $`rt`$ vertices. Greedily find and remove
```math
 \left\lfloor\frac{\delta n}{2r^2t}\right\rfloor
```
copies. The preceding argument remains valid before each step. Their disjoint union is a fixed pattern, independent of the host. It has
```math
 \gg_{r,\delta} n s^{r-1}
 \gg_{r,\delta} n\log n/p
 \gg_{r,\delta} n^{r+1}\log n/m
```
edges. This completes the proof of the order asked for in Question 6.5.

## The complementary estimate

The minimum number U of edges in an n-vertex r-graph containing every m-edge r-graph on n vertices is exactly $`N-\mathrm{un}_r(n,N-m)`$. Complementation reverses inclusion under each permutation.

Assume $`1\le m\le n\log n`$. First let $`c_r m\le n\log n`$. By [the graph universality theorem, Theorem 1.2](https://arxiv.org/pdf/1912.04889#page=2) there is a universal graph on n vertices for $`c_r m`$ pairs with
```math
 O_r\left((m/\log(2m))^2\right)
```
edges. For bounded m one may equally use a clique on a bounded number of vertices. Every m-edge r-graph has at most $`c_r m`$ pairs in its shadow, hence its edges embed into the r-cliques of this universal graph.

A graph with L edges has $`O_r(L^{r/2})`$ such cliques. Order the vertices by repeatedly deleting a minimum-degree vertex. Each vertex has at most $`\sqrt{2L}`$ later neighbours since minimum degree d requires at least $`d(d+1)/2`$ edges. Count each clique by its first two vertices and choose the rest among later neighbours of the first one. This proves the desired upper bound for U. When $`n\log n\lt c_r m`$, even the complete host suffices since $`m/\log(2m)\gg_r n`$.

For the lower bound we include the counting argument to keep the vertex restriction explicit. For m large put
```math
 k=\lfloor m/(4\log(2m))\rfloor\le n .
```
Use k labelled vertices. Fix a family of at most k edges covering them and add $`\lfloor m/2\rfloor`$ independent uniform r-sets on those k vertices, allowing repetitions. Every resulting simple pattern must occur, since it has at most m edges and can be extended to m on n vertices. All its vertices must map into the at most $`rU`$ nonisolated vertices of a universal host. Thus
```math
 1\le(rU)^k\left(U/\binom kr\right)^{\lfloor m/2\rfloor}.
```
If $`U\le\binom kr`$, then $`k\log(rU)=O_r(m)`$, so this forces $`U\gg_r k^r`$. The other case is immediate, and bounded positive m only needs $`U\ge1`$. This proves the complementary estimate.
