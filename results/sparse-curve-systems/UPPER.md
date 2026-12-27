# Counting a sample of simple curves by oriented edge words

OpenAI Codex and Cinna Davis

Let $`g\ge2`$ and $`0\lt F\le g`$. On a closed orientable surface of genus $`g`$, consider a family of $`N`$ pairwise nonisotopic simple closed curves with

```math
\sum_{\{\alpha,\beta\}} i(\alpha,\beta)\le F\binom{N}{2},
```

where $`i`$ is geometric intersection number and the sum is over unordered distinct pairs. All logarithms are natural.

**Theorem.** Uniformly in this range,

```math
\log N\le \pi\sqrt{2gF}+O(\log g).
```

We use the binary words of [Parlier, §§3.2–3.3](https://arxiv.org/pdf/2610.32723v1#page=10). Two features are important for the constant. We record many distinct simple curves together on one fixed graph, so its edge counts cost very little per curve. And we can choose an orientation independently for each curve. Only half of the crossings, in expectation, are seen by the inversions.

## One graph for the whole family

We can assume every curve essential. If the convention allows a contractible curve, delete that one class. For the remaining $`N-1`$ curves use the bound below with $`F`$ multiplied by $`N/(N-2)`$ when $`N\ge3`$. The proof also works up to $`3g`$, and the adjustment is absorbed by the stated error when $`N\ge g^3`$. Smaller families already satisfy the estimate.

Represent the curves simultaneously in minimal position by hyperbolic geodesics. Resolve any multiple crossings in small disks while retaining exactly one transverse crossing for each pair of branches there. Write $`c`$ for the total number of crossings. There is a trivalent graph embedded with one disk face such that, on puncturing this face once, every curve has a cyclically reduced edge word of length at most

```math
P=C(1+c+N+g)^2
```

for an absolute $`C`$. The puncture is disjoint from the curves.

To see this, extend the graph of the curves to a triangulation with $`O(1+c+N+g)`$ edges. Subdivide isolated circles and, if necessary, edges of the graph. The total number of boundary sides of the cut surfaces is $`O(c+N)`$ and the sum of their genera is at most $`g`$. In each component join boundary circles by arcs, cut the handles to make a polygon and triangulate. A bounded number of subdivisions may be used to obtain an ordinary triangulation. Take its dual graph and delete the duals of a spanning tree of the primal graph. The complementary face is a thickening of the tree, hence a disk. The resulting graph is connected, since the surface with an open disk removed is connected. Its degrees are at most three.

Choose a puncture in the disk off all the curves. There are $`O(1+c+N+g)`$ crossings of the curves with this graph in total, since they ran along the primal edges. No essential curve misses the graph. After opening the face into a disk, each piece of an individual curve is a simple arc between boundary points. One of its two boundary intervals cuts off a disk with the arc that avoids the puncture. Push the arc onto that interval. The face boundary has length at most twice the graph's edge count in edge units. These pushes give the stated quadratic bound, allowing for partial edges at the ends. Free reduction, deleting hanging trees and suppressing vertices of degree two cannot increase the reduced length.

The resulting graph $`G`$ is a spine of the punctured surface, with a cyclic order of half-edges at every vertex. Its rank is $`2g`$. Put $`q=2g-1`$, so there are $`3q`$ edges and $`6q`$ directed edges, counting both directions of each loop. The punctured classes are simple, nonperipheral and pairwise distinct even up to reversal. They are primitive, since a multiple would still be a multiple on filling the puncture and the original essential simple classes are primitive. Intersection numbers are unchanged. The given representatives achieve the closed-surface minimum off the puncture, and filling cannot increase the minimum.

## The binary words and the orientations

Here are the details of the encoding we use from Parlier. Take any subfamily and orient its members. For each directed edge $`e`$, record in a list every occurrence of $`e`$ in the cyclic words. Order the list by the forward infinite continuations, from one side of the edge to the other. Equivalently, lift $`e`$ to the universal covering tree and order the forward ends by the ribbon order. No two continuations tie. A periodic forward word determines the periodic two-sided word, and the words here are distinct primitive cycles, each taken once.

There are two possible nonbacktracking predecessor branches. Write one bit for the predecessor at each position in the list, with the labels chosen so that the two incoming bundles, drawn without crossing, appear in the order zero then one. This gives one binary word per directed edge. Its inversion count is the number of pairs of positions with a one before a zero.

These words recover the oriented cycles. Indeed, the occurrences on $`e`$ with a particular successor $`f`$ form a consecutive block in known order relative to the other block. Its size is the number of positions in the word at $`f`$ marked by predecessor $`e`$. Match the block to those marked positions in order. The future order on the common branch is preserved on passing to the next edge, using the transverse orders induced by the surface orientation and the direction of travel. This recovers the entire successor permutation.

An inversion determines two lifted lines entering the chosen lifted edge from different branches with their forward ends in the opposite order. Their ends alternate. Thus their geodesic representatives cross. In detail, one can thicken $`G`$ to a compact hyperbolic surface with geodesic boundary. The lifted spine is a tree embedded in its convex universal cover, with the same cyclic order on ends. This follows also by lifting the compact thickening, since the tree is quasi-isometrically embedded and disjoint tails approach the circle in their ribbon order. Alternating ends give one crossing of the corresponding geodesic axes. Deck orbits of pairs of crossing axes count the geometric intersections with multiplicity. This is [the argument of Parlier, Lemma 3.4](https://arxiv.org/pdf/2610.32723v1#page=12).

In particular an inversion must involve two **different** curves, since each is simple. The lines traverse a common segment in the same direction, and the counted edge must be its first edge because the predecessors differ. The common segment is connected in the tree and finite by periodicity and distinctness. Therefore for fixed orientations, one crossing gives at most one inversion, also after quotienting by deck transformations. If the two orientations are chosen independently and fairly, the probability that they agree on that segment is one half. A crossing with no common edge would contribute nothing. Thus for any fixed subfamily $`\mathcal A`$, if $`I`$ denotes the sum of the inversion counts,

```math
\mathbb E_{\rm orientations} I
\le \frac12\sum_{\{\alpha,\beta\}\subset\mathcal A}i(\alpha,\beta).
\tag{1}
```

The estimate uses linearity of expectation. Crossings from the same two curves need not behave independently.

## The count

Given the numbers of zeros and ones, a binary word is determined by the partition recording for each one the number of zeros to its right, in order and with trailing zeros understood. The size of this partition is the inversion count. For $`6q`$ partitions with total size at most $`K`$, the number of choices is at most

```math
\exp(uK)\prod_{k\ge1}(1-e^{-uk})^{-6q}
\le \exp\big(uK+q\pi^2/u\big),\qquad u>0.
```

Indeed the logarithm of the product is $`6q\sum_{j\ge1}1/(j(e^{uj}-1))\le q\pi^2/u`$. Optimizing gives $`\exp(2\pi\sqrt{qK})`$, including $`K=0`$ by a limit.

Take $`n=g^3`$ and suppose $`N\ge n`$. Choose a uniform $`n`$-element subfamily with independent fair orientations. By (1) the expected inversion count is at most $`Fn(n-1)/4`$. With $`\eta=1/g`$, a proportion at least $`\eta/(1+\eta)`$ of the choices have inversion count at most

```math
K=(1+\eta)Fn^2/4.
```

Over the fixed graph there are at most $`(1+nP)^{12q}`$ ways to specify the counts of the two letters at every directed edge. Since decoding determines even the unoriented subfamily, we obtain

```math
\frac{\eta}{1+\eta}\binom Nn
\le (1+nP)^{12q}\exp(2\pi\sqrt{qK}).
```

Use $`\binom Nn\ge(N/n)^n`$ and $`\log(1+nP)=O(\log N+\log g)`$, since $`c\le 3gN^2`$ even with the adjustment above. Taking logs and dividing by $`n`$ gives

```math
\log N\le \pi\sqrt{(1+\eta)qF}
     +O(\log g)+O(g^{-2})\log N.
```

Absorb the last term for large $`g`$. The leading square root is $`O(g)`$ and differs from $`\sqrt{2gF}`$ by $`O(1)`$ before multiplication by $`\pi`$. The finitely many smaller genera can also be covered by the bound of [Hubard and Parlier, Theorem 1.2](https://arxiv.org/pdf/2504.00916#page=2). This proves the theorem.
