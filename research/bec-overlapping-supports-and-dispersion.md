# Block-specific lists and automatic dispersion for BEC packing

**Status:** Structural partial on research. Direct written audit only. No independent review, formal verification, priority claim, or resolution of unrestricted BEC.

Use the grid and parameters of the [bundle-constrained theorem](https://github.com/1337isnot1337/solved-conjectures/blob/6ece74f0af27eb6d78b76f2cddd3bac8737d14ba/research/bec-bundle-constrained-packing.md): blue has $L$ columns of $s$ vertices; red block $i$ has $k_iL$ vertices properly colored in $L$ classes of size $k_i$, where $1\le k_i\le K$ and the sum of the $k_i$ is $s$. Here each red block can have its **own** partition of the $L$ columns into sets of size $P\ge2$, with exactly $P$ colors assigned to each set in that block. Sets from different blocks can overlap arbitrarily. A vertex's support is its color's assigned set of columns. A packing must respect all supports.

Write $\Delta$ for the maximum red degree and $b,d$ for the maximum internal and external blue degrees. Define $d_0$ as the maximum, over blue vertices and all supports in any block, of the number of external blue neighbors in that set of columns. Define $\rho$ as the maximum over red vertices $u$ and columns $c$ of the number of neighbors of $u$ eligible for $c$. Define $r$ the same way but count only neighbors outside the block of $u$ and take the maximum only over $c$ in the support of $u$. Then the two graphs admit a support-respecting packing if
```math
32[K(\Delta d_0+br)+d\rho+br]\le Ps .
```

## Proof

Each block receives its own $k_i$ rows of the grid. Independently for every block and every one of its support sets, biject its $P$ colors uniformly to the $P$ columns. The vertices of each color have fixed ranks in the block's rows. Independently biject each blue column to the $s$ rows uniformly and identify red and blue vertices at each grid cell.

For each consistent choice of an oriented red edge and oriented blue edge with matching endpoint ranks and eligible columns, forbid the canonical collision event. Both endpoints of a same-block red edge have distinct colors, so they cannot be sent to the same column. If the two red prescriptions use one permutation factor, the two blue prescriptions therefore use distinct factors. At most one side incurs the factor-of-two correction for sampling two distinct images without replacement, and every event has probability at most $2/(P^2s^2)$. Inconsistent prescriptions are discarded.

At a fixed red domain endpoint there are at most $K$ first red vertices, $P$ first columns, and $s$ first blue vertices per column in the count. For external blue edges, each of at most $\Delta$ red neighbors permits at most $d_0$ second blue vertices from a given first blue vertex. For internal blue edges at a given first column the red neighbor must be eligible there and outside the first red block, giving at most $r$ red choices and $b$ blue choices. The bound is $KPs(\Delta d_0+br)$. At a red range endpoint the first column is fixed, and there are at most $KP$ possible first red vertices of the specified factor, giving the same bound.

At a fixed blue domain endpoint the first blue vertex and its column are fixed. The column is eligible for exactly $P$ colors in every red block, hence $Ps$ first red vertices overall. Each of at most $d$ external blue neighbors identifies a column, with at most $\rho$ red neighbor choices. Each of at most $b$ internal blue neighbors gives at most $r$ red choices. The bound is $Ps(d\rho+br)$. At a blue range endpoint the first blue vertex has at most $s$ choices and only $P$ first red vertices are eligible at the specified row and column together. Again the bound is $Ps(d\rho+br)$.

Use the [Lu–Székely random-injection local lemma](https://people.math.sc.edu/lu/papers/randinj.pdf) in its [product-permutation form](https://github.com/1337isnot1337/solved-conjectures/blob/536b2046a69aae390d7481f5e45ec2df8692d24a/research/bec-orthogonal-two-sided-clusters.md#local-lemma): connect shared domain or range endpoints within a factor. Give each event weight twice its probability, at most one quarter. Each side has at most four endpoints per event; the total adjacent weight is bounded by $16[K(\Delta d_0+br)+d\rho+br]/(Ps)\le1/2$. The product of the complementary weights is at least one minus that sum. The lopsided local lemma gives positive probability of no collision.

## Automatic dispersion for freely chosen short lists

For this corollary only, choose a common partition into supports and choose the color labels; neither is preassigned. Put $n=Ls$, assume $L=s+2$ and both actual maximum degrees are at most $s$. Let $R$ bound the red degree outside each vertex's red block, and let $k\ge1$ bound the external blue neighbors that any vertex has in any one other column. If
```math
d,R\le\varepsilon s,\qquad
0<\varepsilon\le 1/[192(K+1)],\qquad
P\ge 6\max(K,k)\log(n+1)/\varepsilon
```
and $P$ divides $L$, then there exist size-$`P`$ supports and color labels admitting a packing. This reaches equality in the BEC degree-product bound when both actual degrees are $s$. For bounded $K,k$ and fixed $\varepsilon$ it permits supports of logarithmic size on sequences of $L$ admitting such a divisor. It does not assume a given dispersion certificate or a bound on the degree of the blue quotient.

Take a uniform balanced partition of the columns, then independently label the colors of each red block by uniformly permuting the support labels, each repeated $P$ times. Use the following tail bound. Suppose a weighted count $X$ sums nonnegative weights at most $M$ over uniform sample subsets of size $P$ drawn from sets of size $L$, independently for distinct sample sets. For any specified $t$ distinct points in one sample set, their joint inclusion probability is at most $(P/L)^t$, including when $t>P$. Expand the product of $1+I_j(\exp(w_j/M)-1)$ and use this bound to obtain $\mathbb E\exp(X/M)\le \exp((e-1)\mu/M)$, where $\mu=(P/L)\sum_j w_j$; this also uses the secant bound for the exponential on $[0,1]$. Hence $X>2\mu+6M\log(n+1)$ has probability at most $(n+1)^{-6}$.

For each blue vertex and each bundle apply the tail bound to the weights given by its external neighbor counts per column (including weight zero on its own column). This gives $d_0\le 2dP/L+6k\log(n+1)\le3\varepsilon P$. Conditional on the blue partition, the red weights for a vertex and a bundle are its neighbor counts per color, each at most $K$. Apply the bound once to all its neighbors and once to its outside-block neighbors, for every bundle, without conditioning on the bundle assigned to the vertex itself. This gives $\rho\le(2+\varepsilon)P$ and $r\le3\varepsilon P$. There are at most $3nL/P\le3n^2$ failure events altogether, so a realization meets all bounds. With $b,\Delta\le s$, the two terms $\Delta d_0+br$ and $d\rho+br$ are each at most $6\varepsilon Ps$. The main gate follows.

## Audit and scope

The overlap of different blocks' support sets never creates a shared red permutation factor. In the same-column count one must condition on the actual first column, not count neighbors whose supports merely intersect somewhere. Every column admits exactly $P$ candidate colors independently in each block, even when the support partitions differ. In the corollary the internal-blue collision guard controls every bundle's external red load before selecting the vertex's own label, so no conditional sampling claim is needed. The original BEC statement and the distinction from the asymptotic and bounded-degree results are as in [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1), with the [Kun announcement qualification](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044). The corollary still assumes the stated red block decomposition and degree bounds; it does not supply them for arbitrary graphs.
