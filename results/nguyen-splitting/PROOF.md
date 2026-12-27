# Nguyen's splitting question for induced paths

OpenAI Codex and Cinna Davis · 26 December 2026

The last two vertices of an induced four-vertex path are adjacent and both miss the first vertex. We construct graphs in which every induced subgraph has a cut that prevents these two vertices from lying on the required side. The graphs have no large pure pair. This gives a negative answer to the question before Lemma 3.6 in Tung H. Nguyen's *Erdős–Hajnal for excluding paths*, <https://arxiv.org/pdf/2610.24887v2#page=16>.

We also determine which fixed rooted patterns satisfy the exact alternative. For paths of arbitrary length, permitting a small proportion of missing edges at each vertex of a dense pair gives a positive theorem.

## The two outcomes

Graphs are finite and simple. Copies are induced. Write $`|F|`$ for the number of vertices of a graph $`F`$. For a graph $`H`$ with a specified root $`z`$, call $`F`$ *splittable for* $`(H,z,x)`$ if every partition $`X,Y`$ of $`V(F)`$ satisfying

```math
|X|\ge x|F|,\qquad Y\ne\varnothing
```

admits a copy of $`H`$ with $`z`$ in $`Y`$ and all other vertices in $`X`$. The copy may depend on the partition. For the path on $`r`$ vertices rooted at an endpoint this is Nguyen's $`(r,x)`$-splittability.

A blockade of length $`k`$ and width at least $`w`$ is a list of $`k`$ pairwise disjoint nonempty vertex sets, each of size at least $`w`$. It is pure if each pair is complete or anticomplete. The choice can vary with the pair.

Take real parameters and an integer order satisfying

```math
0\lt x\le y\le 2^{-8},\qquad n>x^{-4}.
```

Nguyen's Lemma 3.5, <https://arxiv.org/pdf/2610.24887v2#page=15>, gives one of the following in every graph on $`n`$ vertices.

1. A pure blockade of width at least $`n/k^8`$ for some integer length $`y^{-1/2}\le k\le 1/x`$.
2. A single induced subgraph $`F`$ of order at least $`y^2n`$ that is $`(3,x)`$-splittable.

The question is whether one can replace $`3`$ by $`4`$.

## A cut excluding every long path in the required position

**Theorem 1.** For every $`0\lt\alpha\lt 1/2`$ there are arbitrarily large graphs $`K`$ of order $`n`$ with the following properties.

- No pure pair has both sides of size at least $`\alpha n`$.
- Every induced $`F`$ of order at least two has a partition with $`|X|\ge |F|/2`$ and $`Y\ne\varnothing`$ such that, for each $`v\in Y`$, the nonneighbors of $`v`$ in $`X`$ form a stable set.

In particular no such $`F`$ is $`(r,x)`$-splittable for any $`r\ge 4`$ and $`0\lt x\le 1/2`$.

**Proof.** We build the complement $`G`$ of $`K`$. Fix positive integers $`t,D`$ with

```math
2^{-t}\lt\alpha/2,\qquad D\alpha^2>\log 3,
```

where the logarithm is natural. Let $`n`$ be a sufficiently large multiple of $`2^t`$.

First choose a graph $`G_0`$ of maximum degree at most $`2D`$ in which every two disjoint sets of size at least $`\alpha n`$ have an edge between them. To do so, choose $`D`$ independent uniform permutations of the vertices. Join every vertex to each of its images, discarding loops and duplicate edges. Each permutation contributes at most two neighbors per vertex. For fixed disjoint sets $`U,V`$ of the indicated sizes, sampling without replacement gives

```math
\Pr\bigl(\pi(U)\cap V=\varnothing\bigr)
=\prod_{i=0}^{|U|-1}\left(1-\frac{|V|}{n-i}\right)
\le \exp(-|U||V|/n).
```

If there is no edge between $`U`$ and $`V`$, every permutation has this avoidance property. There are at most $`3^n`$ ordered disjoint pairs, so the probability of any failure is at most $`3^n\exp(-D\alpha^2n)\lt 1`$.

Recursively bisect the vertex set into equal parts for $`t`$ levels. Process the levels from the root down. At a split into $`A,B`$, join every pair in $`A`$ with a common neighbor in $`B`$, and every pair in $`B`$ with a common neighbor in $`A`$. This uses the current graph, including edges added at earlier levels. The operation leaves the edges from $`A`$ to $`B`$ unchanged, as do all later operations. Thus every vertex on either side has a clique of neighbors on the other side.

If the maximum degree before one level is $`d`$, each new neighbor of a vertex is reached by a two-edge walk through the opposite child. The new maximum degree is at most $`d+d^2`$. After $`t`$ levels it is bounded by a constant depending only on $`D,t`$. Complete each terminal part to a clique. This preserves all earlier clique conditions and adds at most $`2^{-t}n-1`$ neighbors per vertex. The resulting graph $`G`$ has maximum degree below $`\alpha n`$ for large $`n`$. Hence it has no complete pair of the specified size. It still contains $`G_0`$, so it has no anticomplete pair of that size either. Complementation gives the first assertion for $`K`$.

Now fix an induced $`F`$ in $`K`$ with at least two vertices. If all its vertices belong to one terminal part, $`F`$ is edgeless and we can take $`Y`$ to be a singleton. Otherwise stop at the first split separating vertices of $`F`$. Let $`X`$ be the larger intersection of $`V(F)`$ with a child, breaking ties arbitrarily, and let $`Y`$ be the other intersection. Every vertex in $`Y`$ has a clique of neighbors in $`X`$ in $`G`$. In $`K`$ these vertices form a stable set of nonneighbors. An induced path $`v,a,b,c`$ with $`v\in Y`$ and $`a,b,c\in X`$ would have $`b,c`$ adjacent in this stable set. This rules out the first four vertices of every path in the stated range. $`\square`$

**Corollary 2.** For every fixed $`0\lt x\le y\le 2^{-8}`$, the proposed four-vertex extension fails for arbitrarily large $`n>x^{-4}`$.

**Proof.** Take $`\alpha=x^8`$ in Theorem 1 and choose $`n>\max\{x^{-4},2/y^2\}`$. Every allowed $`k`$ is at least two, and $`n/k^8\ge\alpha n`$. Any two blocks would contradict the first assertion. The second assertion excludes a splittable induced subgraph on $`y^2n`$ or more vertices. $`\square`$

The same reasoning works for any fixed positive lower bound on the width as a fraction of $`n`$, however small. The construction does allow nearly complete pairs. Between distinct terminal parts in $`K`$, each vertex misses only a bounded number of vertices for fixed $`\alpha`$.

## The exact rooted classification

**Theorem 3.** Replace the second outcome of Lemma 3.5 by splittability for $`(H,z,x)`$ on at least $`y^2n`$ vertices. Keep the other requirements unchanged. The resulting assertion holds exactly when the root has at most one neighbor and at most one nonneighbor among the other vertices of $`H`$.

For each excluded rooted graph and every $`0\lt\alpha\lt 1/2`$ there are arbitrarily large graphs with no pure pair of width $`\alpha n`$ and no induced subgraph of order at least two splittable for that rooted graph at any $`0\lt x\le 1/2`$.

**Proof.** The condition on the root leaves five rooted isomorphism types. A singleton works by taking any point of $`Y`$. Lemma 3.5 gives the path on three vertices rooted at an endpoint. Restricting such a copy to the first edge gives the rooted edge. Complementing both the host and the pattern preserves the assertion, giving the other two types. On three vertices the complement has an edge containing the root and an isolated vertex.

For necessity, a successful copy on a cut restricts to a successful copy of any rooted induced subgraph containing the root. If the root has two nonneighbors, complement both graphs. It therefore suffices to treat two neighbors of the root.

If those neighbors are nonadjacent, use the graph $`G`$ in the proof of Theorem 1. On the cut supplied there, every vertex of $`Y`$ has a clique of neighbors in $`X`$ in $`G`$. This prohibits the rooted triple, also when the entire induced subgraph is inside a terminal clique.

If the two neighbors are adjacent, the triple is a triangle. We recall the sparse random graph argument for avoiding a cycle while excluding large pure pairs, as in the discussion preceding Theorem 1.2 of Chudnovsky, Scott, Seymour and Spirkl, <https://arxiv.org/pdf/1809.00919v3#page=3>. Choose $`C`$ with $`C\alpha^2/4>\log 3`$. On $`N>C`$ vertices include each edge independently with probability $`C/N`$. The probabilities of having an anticomplete pair or a complete pair with both sides of size at least $`\alpha N/2`$ are bounded respectively by

```math
3^N\exp(-C\alpha^2N/4)
\quad\text{and}\quad
3^N(C/N)^{\alpha^2N^2/4}.
```

Both tend to zero. The expected number of triangles is at most $`C^3/6`$, so the probability of at least $`N/2`$ triangles also tends to zero. Choose a graph with neither pair and fewer than $`N/2`$ triangles. Delete a vertex from each surviving triangle. The remaining graph has $`n>N/2`$ vertices, contains no triangle and has no pure pair of width $`\alpha n`$. In every nontrivial induced subgraph we may take a singleton $`Y`$. The required triangle is impossible. This proves the stronger failures, which imply failure with the original parameters as in Corollary 2. $`\square`$

## A semidense alternative for all paths

Call a blockade *$`(1-x)`$-semidense* if each pair is either anticomplete or satisfies the following degree bound. Every vertex in either block misses fewer than an $`x`$ fraction of the vertices of the other block. This is the terminology of Nguyen, <https://arxiv.org/pdf/2610.24887v2#page=5>.

**Theorem 4.** Set $`d_2=8`$ and $`d_r=20(d_{r-1}+3)`$ for $`r\ge 3`$. For each integer $`r\ge 2`$, each $`0\lt x\le y\le 2^{-8}`$ and every graph $`G`$ of order $`n>x^{-d_r}`$, at least one of the following holds.

1. There is a $`(1-x)`$-semidense blockade of width at least $`n/k^{d_r}`$ for some integer length $`y^{-1/2}\le k\le 1/x`$.
2. Some induced subgraph of order at least $`y^2n`$ is $`(r,x)`$-splittable.

In particular the second outcome still requires every eligible cut of one induced subgraph. The host may contain induced paths of any length.

**Proof.** We induct on $`r`$. At $`r=2`$ any connected component of order at least $`y^2n`$ gives the second outcome. Otherwise put $`k=\lceil y^{-1/2}\rceil\le 1/x`$. Group whole components, ending each group when it first reaches size $`n/(2k)`$. Each finished group has size below $`n/(2k)+y^2n\le n/k`$ since $`2ky^2\le 4y^{3/2}\lt 1`$. Thus there are enough vertices to form $`k`$ groups. The groups are pairwise anticomplete.

Suppose $`r\ge 3`$, put $`b=d_{r-1}`$, $`d=d_r`$, $`\eta=x^{10}`$, and assume both outcomes fail. We will use failure of the second outcome to produce a sequence of disjoint sets. Keeping a few vertices from each set available for later steps will force a relation among triples of sets.

### Choosing sets and retaining vertices

Call $`X\subseteq W`$ *closed in* $`W`$ if there is no induced path on $`r`$ vertices starting in $`W\setminus X`$ with all remaining vertices in $`X`$. Closedness is transitive along inclusions. For $`U\subseteq X\subseteq W`$ a path violating closedness of $`U`$ in $`W`$ would start either in $`W\setminus X`$ or in $`X\setminus U`$.

Begin with $`W_1=V(G)`$. While $`|W_i|>n/2`$, descend from $`W_i`$ through proper closed subsets until the size first drops below $`y^2n`$. At each step failure of the second outcome supplies such a subset of size at least $`x`$ times the current size. The resulting $`X_i`$ is closed in $`W_i`$ and satisfies

```math
xy^2\le s_i:=|X_i|/n\lt y^2.
```

Remove all previously retained sets $`P_j`$ from $`X_i`$ to form $`Z_i`$. The count below gives $`|Z_i|\ge s_i n/2`$. Apply the induction hypothesis to $`G[Z_i]`$ with parameters $`\eta,s_i`$. Indeed $`\eta\le x^3\le s_i\le 2^{-8}`$ and $`|Z_i|\ge x^3 n/2>\eta^{-b}`$ by the choice of $`d`$.

A blockade returned by induction would have length $`s_i^{-1/2}\le \ell\le x^{-10}`$ and width at least

```math
\frac{s_i n}{2\ell^b}\ge\frac{n}{\ell^{b+3}},
```

since $`s_i\ge\ell^{-2}`$ and $`\ell\ge 2`$. We have $`\ell\ge y^{-1/2}`$. If $`\ell\le 1/x`$, keep it all. Otherwise keep $`q=\lfloor 1/x\rfloor`$ blocks. We have $`q\ge x^{-1/2}\ge y^{-1/2}`$ and $`\ell\le q^{20}`$, so their width is at least $`n/q^d`$. Either choice gives the first outcome, since $`\eta\le x`$.

Consequently $`Z_i`$ contains a set $`S_i`$ inducing an $`(r-1,\eta)`$-splittable graph, with

```math
|S_i|\ge s_i^2 |Z_i|\ge s_i^3 n/2.
```

Choose any $`P_i\subseteq S_i`$ of size $`\lceil 3\eta|S_i|\rceil`$. Continue with

```math
W_{i+1}= W_i\setminus\left(X_i\setminus\bigcup_{j=1}^i P_j\right).
```

For the size count put $`M=\lceil x^{-3}\rceil`$. Any initial segment of at most $`M`$ steps retains at most

```math
M(3\eta n+1)\le 8x^7n\lt x^3n/2
```

vertices, since $`1/n\lt x^d\le x^{10}`$. At each such step this bound for earlier sets justifies the claimed size of $`Z_i`$. Including $`P_i`$ in the bound shows that at least $`x^3n/2`$ vertices leave $`W_i`$ at this step. Hence the process stops by step $`M`$, and $`\sum_i s_i\ge 1/2`$ by the total removed.

For $`i\lt j`$, every vertex of $`X_i`$ still present at step $`j`$ belongs to a previously retained set. Thus $`S_j\subseteq W_i\setminus X_i`$, whereas $`P_i\subseteq W_j\setminus S_j`$. In particular the $`S_i`$ are disjoint.

### Finding enough large sets

Some integer $`y^{-1/2}\le k\le 1/x`$ has at least $`k^2`$ indices with $`s_i\ge k^{-6}`$. To see this, sort the $`s_i`$ in decreasing order and put $`a=\lceil y^{-1/2}\rceil`$, $`q=\lfloor 1/x\rfloor`$. If no such $`k`$ exists, there are fewer than $`q^2`$ terms since every $`s_i\ge x^3\ge q^{-6}`$. The first $`a^2-1`$ positions contribute at most $`a^2y^2\le 4y`$. For each $`a\le k\lt q`$, positions $`k^2`$ through $`(k+1)^2-1`$ contribute at most $`(2k+1)k^{-6}`$. As $`a\ge 16`$, this gives

```math
\sum_i s_i\le 4y+3\sum_{k=a}^\infty k^{-5}
\le 4y+\frac{3}{4(a-1)^4}\lt\frac12,
```

a contradiction. Choose $`k^2`$ of these indices in their original order. For each of them $`|S_i|\ge n/(2k^{18})`$.

### A constraint on three indices

For a vertex $`v\in W_i\setminus X_i`$, call $`v`$ *active at* $`i`$ if it has a neighbor in $`S_i`$. An active vertex misses fewer than $`\eta |S_i|`$ vertices in $`S_i`$. Otherwise split $`S_i`$ into the nonneighbors and neighbors of $`v`$. Splittability gives a path on $`r-1`$ vertices starting among the neighbors and continuing among the nonneighbors. Prefixing $`v`$ contradicts closedness of $`X_i`$.

For $`i\lt j`$, draw an arrow $`i\to j`$ when at least $`|S_j|/(4k)`$ vertices of $`S_j`$ are active at $`i`$ and at least that many are inactive at $`i`$.

**Claim.** If $`i\to j`$ and $`l>j`$, every vertex of $`S_l`$ active at $`i`$ is active at $`j`$.

Take such a vertex $`v`$ and choose $`w\in S_j`$ active at $`i`$. Together they miss fewer than $`2\eta |S_i|`$ vertices of $`S_i`$, so they have a common neighbor $`p\in P_i`$. This vertex lies in $`W_j\setminus S_j`$. It sees $`w`$ and misses every vertex of $`S_j`$ inactive at $`i`$, a fraction at least $`1/(4k)>\eta`$. By the preceding active-vertex bound, $`p`$ must belong to $`X_j`$.

Suppose $`v`$ misses all of $`S_j`$. For $`r=3`$ take $`v,p,w`$. For $`r\ge 4`$, partition $`S_j`$ into nonneighbors and neighbors of $`p`$. This is an eligible cut. Take the first $`r-2`$ vertices of the induced path on $`r-1`$ vertices supplied by splittability and put $`v,p`$ in front. Only the first selected vertex of $`S_j`$ sees $`p`$, and none sees $`v`$. In both cases we get an induced path on $`r`$ vertices starting in $`W_j\setminus X_j`$ and continuing in $`X_j`$. This contradicts closedness and proves the claim.

### Extracting the blocks

The order argument is related to the monotone paths of Shenwei Huang, Yidong Zhou and Yuwen Zhou, Lemma 5.13 and Claim 5.14.1 of *The Erdős–Hajnal property for paths*, <https://arxiv.org/pdf/2611.01963v1#page=20> and <https://arxiv.org/pdf/2611.01963v1#page=21>. Here the retained vertices give the claim for every later index after one arrow.

If some index $`i`$ has at least $`k`$ outgoing arrows, select $`k`$ of their targets. In each target set keep the vertices active at $`i`$, a fraction at least $`1/(4k)`$. By the claim every retained vertex of a later target is active at each earlier target.

Otherwise choose the least remaining index and discard it and all its remaining arrow targets, then repeat. Each choice costs at most $`k`$ indices. This gives $`k`$ indices with no arrows between them. In each chosen $`S_j`$, for every earlier chosen $`i`$, delete the smaller of the two groups defined by activity at $`i`$, measured in the original $`S_j`$. The union costs less than a quarter of $`S_j`$. All remaining vertices in a later set have the same activity at each earlier chosen index.

In either case the resulting $`k`$ blocks have size at least $`n/(8k^{19})`$. Each pair is anticomplete or every vertex of the later block misses fewer than a $`4k\eta`$ fraction of the earlier block. For each pair of the latter kind, mark in each block the vertices missing at least an $`x/2`$ fraction of the opposite block. The nonedge density is at most $`4k\eta`$, so the total marked fraction in any block is at most

```math
8k^2\eta/x\le 8x^7\lt 1/2.
```

Delete all marked vertices simultaneously. Each opposite block retains more than half its size. Every surviving vertex in a dense pair therefore misses strictly less than an $`x`$ fraction of the opposite block. Anticomplete pairs stay anticomplete. The width is at least $`n/(16k^{19})\ge n/k^d`$. This gives the first outcome, the final contradiction. $`\square`$
