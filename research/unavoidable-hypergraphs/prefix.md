# Simultaneous prefix bounds on an unavoidable pattern

This lemma turns a finite list of test hosts into inequalities on **one** list of rates. It works for every fixed uniformity r. For the application see [the middle eight-uniform interval](eight-upper.md).

Let $`e\le n^{r-1}`$, $`\lambda=\log_n(n^r/e)`$, $`H=1/\lambda`$ and $`N=n^\lambda`$. Write $`[r]=\{1,\ldots,r\}`$. A test partitions r coordinates into blocks. A block of size m has a list
```math
 H\ge g_1\ge\cdots\ge g_m\ge0.
```
We require the sum of all entries over the blocks of each test to be at least $`rH-1`$. The entries can depend on n and e.

**Lemma.** Fix a bounded number of tests. Suppose an unavoidable pattern has h edges all containing the same a vertices, where $`0\le a\lt r`$. There are nonnegative numbers $`b_1,\ldots,b_r`$, the first a zero, such that
```math
 h\ll N^{b_1+\cdots+b_r},\qquad
 b_{j+1}+\cdots+b_r\le\max\{0,H-1/(r-j)\}\quad(1\le j\lt r).
 \tag{1}
```
For each test the r coordinates can be assigned bijectively to the r positions so that every block, occupying $`j_1\lt\cdots\lt j_m`$, satisfies
```math
 b_{j_k+1}+\cdots+b_{j_m}\le g_{k+1}
 \quad (0\le k\lt m),\qquad j_0=0.
 \tag{2}
```
Only the assignments can vary with the test. The implied constant depends on r and the number of tests.

## Constructing the hosts

Choose a fixed prime $`q\ge r`$ and take $`M=\lfloor\log_q(n/r)\rfloor`$. Use r disjoint classes with $`q^M`$ vertices each, adding isolated vertices if necessary. In each block set
```math
 l_j=\min\{M,\lceil g_j\log_q N\rceil+L\}
```
with L a large positive integer depending only on r. For each digit $`i=1,\ldots,M`$ use a polynomial over the q-element field of degree below $`|\{j:l_j\ge i\}|`$, taking the zero polynomial when this dimension is zero. Evaluate it at m distinct points to give digit i of the m vertex labels. Use all independent choices for all digits and blocks. The resulting crossing edges are distinct by interpolation.

The number of edges is q raised to the sum of all $`l_j`$. If every length equals M then this is $`\gg_r n^r\ge e`$ with the final comparison valid for large n since $`e\le n^{r-1}`$. Otherwise at least one entry gains L over $`g_j\log_q N`$ and each other entry loses at most $`1+\log_q r`$. Choose $`L\ge r(1+\log_q r)`$. The test budget now gives at least $`N^{rH-1}=e`$ edges. After fixing k vertices of a block, every digit above $`l_{k+1}`$ of any remaining vertex there is known by interpolation. Thus it has $`O_r(N^{g_{k+1}})`$ possibilities.

## Taking a common part and adding the bounds

Use the [order with boundedly many earlier neighbours](interval-upper.md), moving the a common vertices to the front. Each vertex at a specified position in the increasing list of an edge leaves boundedly many choices for the earlier part of that list. Also each fixed j-set belongs to $`O_r(N^{\max\{0,H-1/(r-j)\}})`$ edges. Indeed the [polynomial host](first.md) with dimension j gives this bound for every $`1\le j\lt r`$. Equivalently use a single block with j entries H and the remaining entries $`\max\{0,H-1/(r-j)\}`$ in the construction above. Given the j-set there are boundedly many class assignments, and the last vertex determines the edge up to bounded choice.

Take one embedding in the host of each test. Partition the pattern edges by the entire list of permutations assigning ordered positions to classes in these embeddings. Keep a largest part, losing a bounded factor. Now all the assignments in (2) are fixed at once.

Make a directed graph on $`0,\ldots,r`$. An arc $`u\to v`$ of length c means that for each fixed first u vertices in the part there are $`O_r(N^c)`$ possible first v vertices. Include the following arcs.

* Each $`i\to i-1`$ has length zero, as does $`0\to a`$.
* Each $`j\to r`$ for $`1\le j\lt r`$ has the length on the right of (1). Also take $`0\to r`$ of length H by the last-vertex bound.
* Each $`j_k\to j_m`$ in (2) has length $`g_{k+1}`$ by the block construction and the bounded number of possible predecessors.

The bounds multiply along a path, including paths with backward steps. Let $`d_i`$ be the shortest distance from 0 to i. These distances are nondecreasing by the backward arcs. A shortest path can be taken simple, so its implicit constant stays bounded. Take $`b_i=d_i-d_{i-1}`$. The triangle inequalities give all the required bounds, and the path to r bounds the size of the part. This proves the lemma without any loss from grouping degrees into scales.
