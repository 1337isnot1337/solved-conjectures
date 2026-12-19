# Weighted load for multiscale BEC placement lists

**Status:** Exact-threshold structural partial. Direct written audit only. No independent review, formal verification, priority claim, or unrestricted resolution.

Blue has $L$ columns of $s\ge2$ vertices. Red has blocks of sizes $k_iL$ with sum of $k_i$ equal to $s$ and $1\le k_i\le K$. Every block has an equitable proper $L$-coloring. Partition the columns separately for each red block, allowing arbitrary part sizes at least two. Assign as many colors to each part as there are columns in that part. The allowed column set of a red vertex $v$ is its color's part, denoted $S_v$, with size $p_v$. This generalizes the [equal-size support model](https://github.com/1337isnot1337/solved-conjectures/blob/08b861d967aeae000d7b0256903c04f0ddf5f9db/research/bec-overlapping-supports-and-dispersion.md).

For a red vertex $u$ and a blue vertex $x$ in a column eligible for $u$, define the load $Q(u,x)$ as follows. Sum $1/p_v$ over ordered choices of a red neighbor $v$ of $u$ and a blue neighbor $y$ of $x$ such that the column of $y$ belongs to $S_v$. For terms in which $x$ and $y$ are in the same column, count only $v$ outside the red block of $u$. Let $Q$ be the maximum of these loads over eligible pairs. There is a support-respecting packing whenever
``math
32(K+1)Q\le s .
```

## Probability-mass proof

Fix red row ranks and use independent uniform bijections of each part's colors to its columns and each blue column's vertices to the rows, as in the equal-size theorem. For every consistent oriented edge pair use the canonical collision event. If the first red and blue vertices are $u,x$ and the second are $v,y$, the event probability is at most $2/(p_u p_v s^2)$. Indeed if the red prescriptions share a factor they come from distinct colors of one block and use different columns, so the blue prescriptions do not share a factor. A repeated factor has size at least two and multiplies the probability by at most two. No same-block red edge can collide with an internal blue edge. Terms in the load can include other incompatible choices, which only increases it.

Sum event probabilities at each type of factor endpoint, orienting events so that the specified endpoint appears first. Using the respective upper bounds below is legitimate even if the orientation makes some canonical events appear more than once in the count. After fixing $u,x$, summing over compatible $v,y$ costs at most $2Q/(p_u s^2)$.

- At a red domain endpoint the fixed color has $k_i$ first vertices; each first vertex can use $p_u$ columns and $s$ blue vertices per column. The sum of $1/p_u$ over these first pairs is $k_i s$.
- At a red range endpoint the first column in that factor is fixed. It has $p$ possible first colors of that factor, each with $k_i$ first vertices, weight $1/p$, and $s$ possible blue partners. The sum is again $k_i s$.
- At a blue domain endpoint the first blue vertex and its column are fixed. In every red block $i$, its part containing that column has, say, $p$ colors of weight $1/p$, each with $k_i$ possible red vertices. The sum across the blocks is $s$.
- At a blue range endpoint the first row and column are fixed. Only the block owning that row matters. Its part containing the column has $p$ candidate colors with one red vertex per color eligible at that row, and every such candidate of weight $1/p$ has at most $s$ first blue vertices. The sum is $s$.

Thus the probability masses are at most $2KQ/s$ at red endpoints and $2Q/s$ at blue endpoints. In the [Lu–Székely canonical product dependency graph](https://people.math.sc.edu/lu/papers/randinj.pdf) put weight twice the probability on each event. Each weight is at most one quarter since $p_u,p_v,s\ge2$. By the four endpoint bounds and the at-most-four endpoints per side, the sum of adjacent weights is at most $16(K+1)Q/s\le1/2$. The lopsided local lemma applies.

For equal supports of size $P$ this recovers a gate in terms of the smaller, not the sum, of the prior two load estimates: $Q\le\min(\Delta d_0+br,d\rho+br)/P$. The equality of the row-side and column-side collision counts before taking maxima matters. A large blue degree into an individual part need not be diluted independently if the red neighbor mass for its columns is small.

## Automatic weights without dividing the number of columns

Let $n=Ls$, $L=s+2$, and both actual maximum degrees be at most $s$. Let $R$ bound red degree outside a vertex's red block and $d$ bound blue degree outside a vertex's blue column. Assume $d,R\le\varepsilon s$ and $0<\varepsilon\le1/[192(K+1)]$. In each block take **any** partition of the columns into sets of sizes at least $P$, where $P\ge6K\log(n+1)/\varepsilon$. The partitions are fixed but their color labels are free. Then suitable color labels and a support-respecting packing exist. There is no blue interface multiplicity bound and no divisor hypothesis. When $L\ge P$, one can partition into parts of sizes between $P$ and $2P-1$ by distributing the remainder, so logarithmic lists are available for all sufficiently large $s$ at fixed $K,\varepsilon$. Both degrees equal to $s$ give exact BEC equality.

Independently by block, assign colors to the parts uniformly with the prescribed counts. Fix a red vertex $u$ and target column $t$. Within each block, the part containing $t$ selects a uniform subset of, say, $p$ colors from the $L$ colors. Give each selected color weight equal to the number of neighbors of $u$ in that color divided by $p$. Each point weight is bounded by $K/P$, and the expected total over all blocks is $\deg(u)/L$ since the inclusion probability is $p/L$. The same calculation for outside-block neighbors has expectation at most $R/L$.

For either sum $X$, the weighted sampling calculation in the [equal-size argument](https://github.com/1337isnot1337/solved-conjectures/blob/08b861d967aeae000d7b0256903c04f0ddf5f9db/research/bec-overlapping-supports-and-dispersion.md#automatic-dispersion-for-freely-chosen-short-lists) applies with $M=K/P$. For a fixed block its joint-inclusion bound uses that block's own $p/L$. Multiplying over independent blocks gives $\mathbb E\exp(X/M)\le\exp((e-1)\mathbb E X/M)$, so $X>2\mathbb E X+6M\log(n+1)$ has probability at most $(n+1)^{-6}$. A union bound over $2nL$ choices gives a labeling with all neighbor weights at most $2+\varepsilon$ per column and outside-block neighbor weights at most $3\varepsilon$ per column. This holds even for columns not eligible for $u$, so no conditioning on $u$'s own label is needed. Summing over blue neighbors shows $Q\le d(2+\varepsilon)+3\varepsilon s\le6\varepsilon s$, as required.

## Scope checks

This result still assumes bounded red class size and the specified red block decomposition for the automatic-labeling corollary. It does not prove that arbitrary red graphs admit such a decomposition. Its hard list constraints are placement restrictions, not a claim about sum-of-edges list-packing thresholds in [Győri–Kostochka–McConvey–Yager](https://arxiv.org/abs/1501.02488). The full BEC scope is unchanged from [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1), [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) and the [Kun announcement qualification](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044).
