# Spanning path covers with exponentially few pieces in the girth

**Partial progress on [Erdős 585](https://www.erdosproblems.com/585), [issue 1110](https://github.com/1337isnot1337/solved-conjectures/issues/1110).** All constants below are absolute. A path cover here partitions the vertices into simple paths. We allow a path with just one vertex. In an oriented graph we require all paths to be directed. Girth always refers to the underlying undirected graph.

**Theorem.** Let $`D`$ be an oriented graph on $`n`$ vertices with indegree and outdegree both $`d`$ at every vertex, where $`d\ge10^{50}`$. Suppose the girth is at least $`g`$. Then there is a spanning path cover with at most

```math
 Cn d^{-g/6400}
```

paths. The large lower bound on $`d`$ simplifies the estimates.

**Consequence for the [regular core](../README.md).** In a bipartite $`4d`$-regular graph of girth at least $`g`$, split a decomposition into perfect matchings into two groups of $`2d`$. Orient each group's edges along Euler tours of its components. The theorem gives two edge-disjoint spanning linear forests on the same vertex set, each with the displayed bound on the number of paths. The same argument works on any even regular graph of degree $`4d`$ by first orienting and then splitting the bipartite graph of tails and heads. Neither expansion nor connectivity is required.

In particular one can make the endpoint deficit exponentially small in $`g`$. For the original problem, [the extraction](../README.md) at order $`N\log\log N`$ allows **fixed** $`d,g`$. Even then the number of paths can grow with the size of the extracted graph. We still need to join the paths in both forests on an identical, possibly smaller, support. The result here does not do this.

A [growing-girth extraction](extract.md) obtains two forests with at most $`m\exp(-(\log\log m)^2)`$ paths each on a common support of size $`m`$, at average degree $`C^{1+\log^* N}\log\log N`$ in a sufficiently large host of order $`N`$.

See [sources and checks](audit.md) for the comparison with known path partitions and cycle factors.

## 1. Outline and parameters

We extend the vertex set by a small fraction of extra vertices. We then sample a permutation supported on the extended directed graph. Removing the extra vertices breaks all cycles through them into paths. Long remaining cycles are cheap to cut. We bound the number of short remaining cycles by comparing two counts of switches that break such a cycle.

A switch uses a simple cycle in a matrix obtained by permuting columns. Requiring that it use an extra row or column limits the weight of every reverse switch with a specified edge. To find enough forward switches we erase loops from walks. One determinant in the permutation weight makes this comparison reversible even when we do several switches at once.

Let $`K`$ be a sufficiently large integer, uniformly in $`d`$. Put

```math
 L=\left\lceil100\frac{\log K}{\log d}\right\rceil,\qquad
 \rho=d^{-1/5},\qquad T=K^2,\qquad z=1-1/T.
```

Assume $`g\ge32L`$. We will obtain at most $`5n/K`$ paths. Taking $`K=\lfloor d^{\lfloor g/32\rfloor/100}\rfloor`$ gives the theorem for $`g\ge32`$ and sufficiently large $`K`$, since $`\lfloor g/32\rfloor\ge g/64`$ there. For smaller $`g`$ we explain the bound at the end.

### Local norm estimate

Let $`A`$ be the adjacency matrix of $`D`$ divided by $`d`$, with tails indexing rows. Every submatrix supported on rows and columns whose union has size at most $`8K d^{L+1}`$ has Euclidean operator norm at most $`\rho`$.

Indeed, the underlying graph induced on that union is $`\lceil\sqrt d\rceil`$-degenerate. Any subgraph of minimum degree at least $`\lceil\sqrt d\rceil`$ has a tree of breadth-first search out to depth $`8L`$ by girth. This requires at least $`(\sqrt d-1)^{8L}>8K d^{L+1}`$ vertices, since $`K\le d^{L/100}`$. Applying the same tree bound to the whole graph gives $`n\ge K^{100}`$ for a nonempty graph. The empty graph is immediate.

Split the entries according to whether the row or the column comes first in a degeneracy ordering. Each part has row and column sums at most one, with one of these two bounds improved to $`\lceil\sqrt d\rceil/d`$. The norm is at most the square root of the product of these two bounds by Cauchy–Schwarz. Thus twice the latter square root bounds the sum and is at most $`\rho`$.

In particular, from a vector with support at most $`K`$, we may apply up to $`L`$ steps of $`A`$ or its transpose, each time restricting coordinates or permuting them arbitrarily. Each step contracts the Euclidean norm by at least the factor specified above, meaning the new norm is at most $`\rho`$ times the old one. The support grows by at most $`d`$ per step. Hence the required submatrices fit in the stated size bound. Coordinate permutations and restrictions alone do not increase the norm.

## 2. Extra vertices and marked walks

Add $`b=\lceil n/K\rceil`$ extra vertices to obtain a set $`V`$ of size $`N=n+b`$. Define a doubly stochastic matrix $`B`$ on $`V`$ by

```math
 B_{uv}=\begin{cases}
 (n/N) A_{uv}&u,v\text{ original},
 \\ 1/N&\text{otherwise}.
 \end{cases}
```

Fix any permutation $`\pi`$ of $`V`$ with $`B_{u,\pi(u)}>0`$ for every $`u`$. Such permutations exist by Hall's theorem. Set

```math
 P_{uv}=B_{u,\pi(v)} .
```

A transition $`u\to v`$ is **marked** if $`u`$ is extra or $`\pi(v)`$ is extra. A walk is marked if it has at least one marked transition. A walk's weight for now is the product of its transition probabilities.

Write $`M_t(u,v)`$ for the weight of all marked walks of length $`t`$ from $`u`$ to $`v`$. Two bounds will be useful.

```math
 \begin{aligned}
 M_t(u,v)&\le 2/N &&(t\ge1),
 \\ M_t(u,v)&\ge 1/(2N) &&(t\ge T,\ v\notin E_\pi),
 \qquad |E_\pi|\le 2N e^{-K/2}.
 \end{aligned}
 \tag{1}
```

For the first bound, at the first departure from an extra row the next state is uniform and stays uniform under the doubly stochastic matrix. Thus departures of this kind contribute at most $`1/N`$ in total for a specified final state. Apply the same argument backwards to the transpose for transitions through an extra column.

For the second bound let $`Q_0`$ be $`P`$ with columns $`v`$ for which $`\pi(v)`$ is extra zeroed. Its row sums are $`1-b/N`$. In

```math
 P^t-Q_0^t=\sum_{j=0}^{t-1}Q_0^j(P-Q_0)P^{t-1-j}
```

all rows of the right side are identical because the rows of $`P-Q_0`$ are identical. The column sums of $`Q_0^t`$ are nonincreasing in $`t`$ by substochasticity. At time $`T`$ their sum is $`N(1-b/N)^T\le Ne^{-K/2}`$. Take $`E_\pi`$ to be the columns whose sum then exceeds $`1/2`$. This proves (1) since $`P^t-Q_0^t`$ counts a subset of the marked walks.

Let $`Q`$ be $`P`$ with all marked transitions deleted. For any set $`S`$ of at most $`K`$ vertices, put $`s=|S|`$ and let $`\mathbf 1_S`$ be its indicator. For either $`R=P`$ or $`R=P^\top`$,

```math
 \|R^j\mathbf 1_S\|_2
 \le \rho^{\min(j,L)}\sqrt s+2s/\sqrt N .
 \tag{2}
```

For positive $`j`$ the marked walks contribute at most the second term by (1). The unmarked steps use $`Q`$ or its transpose. These are contractions, and the local norm estimate applies for the first $`L`$ steps, with zero coordinates allowed for extra vertices.

Since $`\rho\le10^{-10}`$, $`\rho^L\le K^{-20}`$ and $`n\ge K^{100}`$, summing (2) gives

```math
 \begin{aligned}
 \left\|\sum_{j=1}^{2T}\left(P^j+(P^\top)^j\right)\mathbf 1_S\right\|_2
 &\le 10^{-8}\sqrt s,
 \\ \sum_{j=1}^{2T}(j+1)(P^j)_{xx}&\le 10^{-8}\qquad(x\in V).
 \end{aligned}
 \tag{3}
```

For the latter apply (2) to a singleton. The tail beyond $`L`$ costs at most $`O(T^2)(K^{-20}+2/\sqrt N)`$.

## 3. Counting switches by erasing loops

Now weight a walk of length $`t`$ by the extra factor $`z^t`$ as well. For $`U\subseteq V`$ write

```math
 H_\pi(U)=\det(I-zP[U,U]),\qquad
 w(\pi)=H_\pi(V)\prod_{u\in V} B_{u,\pi(u)} .
```

All the determinants are positive. The matrices $`P[U,U]`$ are substochastic, so the determinants never vanish as the parameter increases from zero to $`z\lt1`$. Use $`H_\pi(\varnothing)=1`$.

Given a collection of vertex-disjoint simple directed cycles of $`P`$ (loops permitted), let $`W`$ be the union of their vertices. Let $`\tau`$ be their product as a permutation, fixing the other vertices. Switch $`\pi`$ to $`\pi'=\pi\circ\tau`$. Assign this switch weight

```math
 R_\pi(\tau)=\frac{H_\pi(V\setminus W)}{H_\pi(V)}
             \prod_{v\in W} zP_{v,\tau(v)} .
 \tag{4}
```

The chosen cycles are part of the switch data, even for loops. The complementary matrix is unchanged. Multiplying out gives

```math
 w(\pi)R_\pi(\tau)=w(\pi')R_{\pi'}(\tau^{-1}).
 \tag{5}
```

A cycle is marked precisely when its rows or their matched columns include an extra vertex. This property is unchanged by reversing a switch, since the set of matched columns on each cycle is unchanged.

Here are the walk interpretations we need for (4). Root each switch cycle at a specified vertex $`x`$. For a positive-length closed walk from $`x`$, **keep the first step** $`x\to y`$ and chronologically erase loops in the remaining walk from $`y`$ to $`x`$. This gives a simple cycle through $`x`$. If $`y=x`$, the result is the single loop.

* For one prescribed cycle, its weight in (4) is the sum of the weights of all such closed walks giving that cycle.
* For several prescribed disjoint cycles the weight is at least the weight sum of all tuples of **pairwise vertex-disjoint walks** giving them, and at most the product of the separate single-cycle weight sums.

To see this, work first on a domain $`U`$. For a given loop-erased path $`y=y_0,\ldots,y_h=x`$ in the tail, the walk consists of a closed excursion at each $`y_i`$ followed, except at the end, by its specified next edge. The excursion at $`y_i`$ avoids $`y_0,\ldots,y_{i-1}`$. This is a bijection by taking successive last visits. On the remaining domain $`U_i`$ the sum of excursion weights, including the empty one, is

```math
 [(I-zP[U_i,U_i])^{-1}]_{y_i y_i}
 =H_\pi(U_i\setminus\{y_i\})/H_\pi(U_i)
```

by the geometric series and the cofactor formula. The product telescopes and the first step supplies the last required edge weight. This is the usual [loop-erasure product formula](https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=207). For several cycles use this identity in any fixed order, deleting the vertices of each **erased cycle** before starting the next walk. The determinants again telescope. These restrictions include all tuples of disjoint walks and form a subset of the unrestricted tuples.

In particular, for a single marked cycle with prescribed first step $`x\to y`$ that is itself unmarked, the weight sum over all such cycles is at most

```math
 zP_{xy}\sum_{j\ge1}z^j M_j(y,x)\le \frac{2T}{N}P_{xy}.
 \tag{6}
```

Indeed the tail of each contributing walk must contain a mark. For disjoint cycles with such specified steps we may multiply the bounds.

## 4. Many forward switches

Let $`S`$ be the vertices of a cycle of $`\pi`$ entirely on original vertices, of length $`s\le K`$. By girth, $`s\ge g\ge32L`$. Suppose

```math
 |S\cap E_\pi|\le s/16 .
```

For each $`x\in S\setminus E_\pi`$ independently choose a marked closed walk from $`x`$ of length between $`T`$ and $`2T`$, with probability proportional to its weight including $`z^t`$. The total available weight at each such vertex is at least $`T/(32N)`$ by (1) and $`z^{2T}\ge1/16`$.

We bound three kinds of losses. Conditional on any chosen length $`t`$, the normalizing mass without the common factor $`z^t`$ is at least $`1/(2N)`$.

**Loss of all marks.** If the cycle left after erasure is unmarked, the walk has a positive-length closed subwalk containing a mark, strictly shorter than the whole walk. Indeed the first edge survives and the erased excursions are in the tail. For a subwalk of length $`t-j`$ there are $`j+1`$ possible placements. Its marked return mass at any vertex is at most $`2/N`$ by (1). After deleting it, the remaining walk has mass sum $`(P^j)_{xx}`$. Thus the probability of loss is at most

```math
 4\sum_{j=1}^{2T}(j+1)(P^j)_{xx}\le4\cdot10^{-8}.
```

**Visits to other roots.** At an internal time $`i`$ a visit to $`u`$ has conditional probability at most

```math
 4\big((P^i)_{xu}+(P^{t-i})_{ux}\big).
```

Indeed either the prefix or suffix is marked. Use (1) on that part, then remove the conditioning on length by using the bound summed over times up to $`2T`$. Consequently the sum over roots of probabilities of visiting $`u`$ internally is bounded by the $`u`$ coordinate of

```math
 h=4\sum_{j=1}^{2T}\big(P^j+(P^\top)^j\big)\mathbf 1_S .
```

By (3), $`\|h\|_2\le4\cdot10^{-8}\sqrt s`$. The expected number of walks visiting another vertex of $`S`$ is at most $`\sum_{u\in S}h_u\le4\cdot10^{-8}s`$.

**Intersections away from the roots.** By independence the expected number of pairs of walks meeting outside $`S`$ is at most $`\frac12\sum_u h_u^2`$.

Exclude the exceptional roots, walks losing all marks, walks visiting another vertex of $`S`$, and both walks of every pair meeting outside $`S`$. The expected number of exclusions is below $`s/8`$. In one fixed interval of $`L`$ consecutive vertices around the cycle the expected number is therefore at most $`L/8`$, by averaging over its starting position. With probability at least one half, at least $`m=\lceil L/2\rceil`$ vertices there survive.

Take that interval starting at $`a`$, with positions numbered from zero. Sum (4) over choices of $`m`$ positions in it and disjoint marked switch cycles based at the corresponding roots, each meeting $`S`$ only at its own root. This sum is at least

```math
 \frac12\left(\frac{T}{32N}\right)^m .
 \tag{7}
```

For clarity, take a union bound on the successful event over choices of $`m`$ surviving positions, ignoring all walks outside each chosen set. The probabilities of the corresponding good tuples on these positions sum to at least one half. Multiply by the lower bound on each walk's normalization and use the disjoint-walk lower bound of Section 3. This gives (7).

## 5. The reverse count

Fix $`s`$. For every $`\pi`$ and every entirely original cycle of length $`s`$ with at most $`s/16`$ exceptional vertices, choose one starting position as in (7). Count all its switches there with mass $`w(\pi)R_\pi(\tau)`$.

Fix now the resulting permutation $`\pi'`$, the start $`a`$, and the set $`J\subseteq\{0,\ldots,L-1\}`$ of chosen positions. On the old cycle write $`x_i=\pi^i(a)`$. The $`s-L`$ steps from $`x_L`$ to $`a`$ have not been changed, because the switches avoid all other vertices of the cycle. In particular

```math
 x_L=(\pi')^{-(s-L)}(a).
```

For $`i\notin J`$ in the interval we have $`x_{i+1}=\pi'(x_i)`$. At each $`i\in J`$ the reverse switch at $`x_i`$ must start with the step to $`(\pi')^{-1}(x_{i+1})`$. Its matrix entry is $`B_{x_i,x_{i+1}}`$. Both these indices of $`B`$ are original, so the prescribed step is unmarked, even if the destination in the permuted matrix is extra.

By (5) and (6), for a fixed proposed sequence $`x_0,\ldots,x_L`$ the total mass is at most

```math
 w(\pi')\left(\frac{2T}{N}\right)^m
 \prod_{i\in J} B_{x_i,x_{i+1}} .
```

There is no multiplicity from the old permutation or cycle. The reverse switches give back the permutation, and the old cycle through $`a`$ is determined.

Sum the product over possible original sequences between the two fixed endpoints. Dropping distinctness for this bound gives a matrix product entry with $`m`$ steps of $`(n/N)A`$ and the other steps given by the permutation $`\pi'`$ restricted to original vertices. Its value is at most $`\rho^m`$ by the local norm estimate, starting at a singleton. This use of a short interval limits the support size even when $`s`$ is much larger than $`L`$.

Sample $`\pi`$ with probability proportional to $`w(\pi)`$. Comparing to (7), summing over $`n`$ starts, at most $`2^L`$ choices of $`J`$, and all $`\pi'`$, the expected number of cycles being counted at length $`s`$ is at most

```math
 2n\,2^L (64\rho)^m
 \le 2n(16d^{-1/10})^L
 \le 2n d^{-3L/50}\le 2nK^{-6}.
```

Here $`d\ge10^{50}`$. The bound includes every entirely original short cycle meeting the exceptional-set condition.

## 6. Completing the cover

The sum of these expectations over $`s\le K`$ is at most $`2nK^{-5}`$. The remaining entirely original short cycles contain an exceptional vertex and so number at most $`2Ne^{-K/2}`$ for every permutation. There are at most $`n/K`$ entirely original cycles longer than $`K`$. Delete the extra vertices and cut each entirely original cycle at one edge. The cycles that met extra vertices give at most $`b`$ paths in total. Thus the expected number of paths is at most

```math
 \lceil n/K\rceil+2nK^{-5}+2Ne^{-K/2}+n/K\le 5n/K
```

for all sufficiently large $`K`$. Some cover satisfies this bound.

For $`g\ge32`$ the choice in Section 1 proves the theorem, increasing the absolute constant if $`K`$ is below the fixed threshold since then $`d^{g/6400}`$ is bounded. For $`g\lt32`$, [Christoph et al., Theorem 1.1](https://arxiv.org/pdf/2507.19417v3) give a directed cycle factor with at most $`O(n\log d/d)`$ cycles. Cutting each once suffices. This completes the proof.
