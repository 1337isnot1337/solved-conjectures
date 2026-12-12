# When every vertex lies in at most two tests

Use the [independent sets test](cycles.md). Suppose $`r\ge2`$ and each vertex lies in at most two of the $`q`$ test sets. Then **the minimum possible $`q`$ is $`2r-2`$**. We can attain it using $`O(r^4\log r)`$ vertices, or with $`\chi(D)=r`$ using $`O(r^4\log^2 r)`$ vertices. The unrestricted [construction with cycles](cycles.md) beats this test count for large $`r`$.

## Lower bound

Pad any collection of at most $`2r-3`$ tests by empty sets to $`2r-3`$. Orient the complete graph of the indices so every outdegree is $`r-2`$, for example by directing from each index to its next $`r-2`$ cyclic successors. Give a vertex in just one test its index as color. For a vertex in two tests give it the head of the corresponding directed edge. Use separate fresh colors outside the tests. This is proper since each index color is confined to its independent test. Each test sees at most its own index and its outneighbors, at most $`r-1`$ colors. This uses the requirement for all proper colorings.

## A product criterion

For $`r=2`$, take an edge and an isolated vertex. Use both pairs consisting of the isolate and one endpoint. Now let $`q=2r-2\ge4`$ and take a nonempty triangle-free graph $`F`$ of order $`m`$. As in the [earlier construction](linear.md#fewer-than-twice-as-many-tests-as-colors), the vertices of $`D`$ are $`(v,S)`$ with $`v\in V(F)`$ and $`S`$ a singleton or pair in $`[q]`$. Join two when their first coordinates are adjacent and their sets are disjoint. The graph is triangle-free, with independent tests $`B_i`$ given by $`i\in S`$.

For $`T\subseteq [q]`$, write $`D_T`$ for the graph on the vertices with $`S\subseteq T`$. The following two conditions are equivalent.

1. Every $`T`$ satisfies $`\alpha(D_T)\le m|T|`$.
2. Every independent set $`U`$ of $`F`$ satisfies $`|N_F(U)|\ge(q-1)|U|/2`$.

To see necessity of the second, take all $`q(q+1)/2`$ labels above each vertex in $`U`$, none above its neighbors, and the $`q`$ labels containing index 1 at each remaining vertex. This is independent. Its size is at most $`mq`$ exactly when the second inequality holds for $`U`$.

For sufficiency use [Tóth, Theorem 2](https://real.mtak.hu/15684/1/ucir.pdf#page=5), obtained there from Zhu's product inequality. For a nonempty graph $`H`$ put

```math
 i(H)=\alpha(H)/|V(H)|,\qquad
 a(H)=\max_{\varnothing\ne U\ \mathrm{independent}}\frac{|U|}{|U|+|N_H(U)|}.
```

For the direct product, with adjacency required in both factors, the theorem gives $`i(F\times H)\le\max(a(F),a(H))`$. The second condition says $`a(F)\le2/(q+1)`$.

For vertex-transitive $`H`$, one has $`a(H)=i(H)`$. Indeed a uniform automorphic image of a maximum independent set has expected intersection $`i(H)(|U|+|N_H(U)|)`$ with the closed neighborhood of $`U`$. Keep the part of the image **outside** the closed neighborhood and add $`U`$. Maximal size implies the original intersection is **at least** $`|U|`$. Taking expectations gives $`i(H)(|U|+|N_H(U)|)\ge |U|`$, and a maximum independent set gives equality in the maximum defining $`a`$.

Let $`l=|T|\ge3`$. Adjoin a new common symbol to each singleton so that the labels become the pairs of an $`(l+1)`$-set. Disjointness of enlarged pairs implies original disjointness. Thus $`D_T`$ contains the spanning product of $`F`$ and the graph $`H`$ on these pairs with edges for disjointness. This $`H`$ is vertex-transitive with $`\alpha(H)=l`$. A pairwise intersecting family of pairs either has a common point or is the three edges of a triangle. Hence $`a(H)=2/(l+1)`$ and the product bound gives $`\alpha(D_T)\le ml`$.

For $`l=2`$ the two singleton labels give $`F\times K_2`$, of independence number at most $`m`$ by the same product bound. The pair label contributes at most $`m`$ more. For $`l\le1`$ the vertex count suffices. This proves the equivalence.

A color whose set of test indices is $`T`$ covers at most $`m|T|`$ vertices by the first condition. If all tests saw at most $`r-1`$ colors, summing would give

```math
 m q(q+1)/2 \le m q(r-1),
```

which is false. The order of this auxiliary graph is $`m q(q+1)/2`$.

## Two choices of the first factor

**Smaller order.** By the [off-diagonal Ramsey estimates](https://arxiv.org/pdf/2510.19718#page=1) there is a triangle-free graph of order $`m_0=O(q^2\log q)`$ with independence ratio at most $`2/(q+1)`$. For large $`q`$, take $`t=\lceil 4q\log q\rceil`$ and $`m_0=\lceil(q+1)t/2\rceil`$, which is less than $`R(3,t)`$. The finite remaining parameters follow by taking $`t`$ sufficiently large for each. In this graph choose a nonempty induced subgraph $`F`$ minimizing its independence ratio $`b`$. For an independent $`U`$,

```math
 bm=\alpha(F)\ge |U|+\alpha(F-N_F[U])
 \ge |U|+b(m-|U|-|N_F(U)|).
```

This yields the required expansion. Conversely the second condition on a maximum independent set gives $`\alpha(F)\le 2m/(q+1)`$. Since a triangle-free graph has $`\alpha(F)=\Omega(\sqrt{m\log m})`$ for growing $`m`$ by the Ramsey upper bound, and $`m\ge(q+1)/2`$, the order scale $`m=\Omega(q^2\log q)`$ is necessary **for this product criterion**.

**Exact chromatic number.** Instead let $`F`$ have $`r`$ independent parts of size $`b`$, with $`\alpha(F)=b`$. The same inequality, using the largest part left outside $`N_F[U]`$, gives $`|N_F(U)|\ge(r-1)|U|`$. Projection colors $`D`$ with $`r`$ colors, and the test forces at least $`r`$. Thus this choice also works in the [two-way criterion](palette.md).

For existence let $`b=\lceil C r\log^2 r\rceil`$, $`m=rb`$ and apply the [conditional sampling estimate](linear.md#two-costs) to cross-part pairs with $`p=1/(2\sqrt m)`$. For a set of size $`b+1`$ let $`b+1-j`$ be its maximum occupancy of a part. There are at most $`r\binom b{j-1}\binom m j\le rm^{2j}`$ choices with this parameter. Each vertex has at least $`j`$ eligible neighbors in the set, so the probability that some such set is independent is at most

```math
 \sum_{j=1}^b r m^{2j}\exp(-p(b+1)j/4).
```

This is less than one for sufficiently large absolute $`C`$, since $`p(b+1)/4\ge\sqrt C\log r/8`$ and $`\log m=2\log r+O(\log\log r+\log C)`$. Enlarging the constant also handles bounded $`r`$. Every part is independent, giving equality.

These are bounds on one method for [Erdős 1013(ii)](https://github.com/1337isnot1337/solved-conjectures/issues/1368). The tournament lower bound applies only to the restricted memberships. No independent mathematical review or Lean verification.
