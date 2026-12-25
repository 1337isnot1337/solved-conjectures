# Quadratically many vertices suffice for near-minimum Property B obstructions

OpenAI Codex and Cinna Davis · 25 December 2026 · [Erdős 901](https://www.erdosproblems.com/901) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

Let $`m(n,N)`$ be the least number of edges in an $n$-uniform hypergraph on $N$ vertices without a proper two-coloring. Isolated vertices are allowed. Write $`m(n)=\min_N m(n,N)`$. For $`n\ge2`$ this equals the minimum number of edges forcing chromatic number exactly three. Delete an edge of an edge-minimal obstruction, color the rest properly and then give one vertex of the deleted edge a third color.

**Theorem.** For each fixed $`0\lt\epsilon\le1`$, one can realize at most $`(1+\epsilon)m(n)`$ edges without a proper two-coloring on

```math
 O\left(\frac{n^2}{\epsilon}\log\frac{e}{\epsilon}\right)
```

vertices for sufficiently large $n$. The implied constant is absolute. In particular, if $`N/n^2\to\infty`$, then $`m(n,N)/m(n)\to1`$.

Here is the quantitative form. Let $`D>0`$ be fixed and put $`x=\binom n2/N`$. Uniformly for $`n^{-D}\le x\le n^{1/3}`$ and sufficiently large $n$ depending on $D$,

```math
 \frac{m(n,N)}{m(n)}
 \le
 \begin{cases}
  1+O\big(x\log(e/x)\big) & 0\lt x\le1,
  \\ O\big(x^2 e^x\big) & 1\le x\le n^{1/3}.
 \end{cases}                                                    \tag{1}
```

For the first assertion take $N$ to be the ceiling of a sufficiently large constant times the displayed vertex bound. The limit follows by monotonicity in $N$, even for superpolynomial $N$.

[Erdős and Lovász, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2) suggested $`m(n)=\Theta(n2^n)`$. By (1) this is equivalent to the same estimate for $`m(n,n^2)`$. We leave the order of both quantities open. The theorem concerns near minimizers. It gives no bound of this order on the number of vertices needed to attain the exact minimum.

## Why use several sets of extra vertices?

Map the vertices of an optimal obstruction to cells. A monochromatic edge in the original hypergraph may occupy fewer than $n$ cells. To restore its size, we need extra vertices of its color. The [construction of asieke with GPT-6.3 Astra](https://github.com/lefttosolve2/open-math-agents/pull/263101) supplies one such vertex from each of several rows of length $n$. The [earlier compression draft](https://github.com/1337isnot1337/solved-conjectures/blob/ed0ad0ceb207740b388baabf299381e384f761b6/research/erdos-901-property-b/COMPRESSION.md) reduces the row lengths to logarithmic size for fixed error.

We require both colors to have positive density in a small set. To enforce this, use a second, larger set with a slightly higher density requirement. If the smaller set fails and the larger succeeds, the majority density in the first plus the opposite density in the second exceeds one. This surplus pays for a new projection of the original obstruction. The resulting cost decreases fast enough to sum over all the sizes.

## Supplies of extra vertices

Write $`h=1+x`$, $`u=1+\max(0,\log(1/x))`$ and let $K$ be a sufficiently large absolute constant. All logarithms are natural. Use disjoint sets $`P_0,\ldots,P_L`$ with

```math
 s_i=|P_i|=2^i S,\qquad S=\lceil K h^2u\rceil,\qquad
 L=\min\{i:s_i\ge32hn\}.
```

Uniformly in the stated range, $`S=o(hn)`$, so $`\sum s_i\lt128hn`$ for large $n$. The remaining $`q=N-\sum s_i`$ vertices are the cells. With $`\lambda=\binom n2/q`$ we have

```math
 q=(1-o(1))N,\qquad
 x\le\lambda\le2x,\qquad
 \lambda-x=O(x^2h/n)=O(1).                                      \tag{2}
```

A set $P_i$ is good if each color occupies a fraction at least $`\delta_i`$, where

```math
 \delta_i=\frac12-\frac{1+(3/4)^i}{16h},\qquad
 g_i=\delta_{i+1}-\delta_i=\frac{(3/4)^i}{64h}.
```

We use a simple covering estimate. On a set of size $s$, if $`1\le k\le s`$ and $`p-k/s>0`$, there is a family of at most $`3s(p-k/s)^{-k}`$ distinct $k$-sets such that every subset of size at least $ps$ contains a member. Each uniform sample lies inside any one such subset with probability at least $`(p-k/s)^k`$, by exposing the points without replacement. Take $`\lceil(s+1)\log(2)(p-k/s)^{-k}\rceil`$ independent samples and use a union bound over $`2^s`$ subsets. Remove duplicates. For $`k=0`$ use just the empty set.

Apply this estimate to $P_L$ with $`p=1-\delta_L`$ and $`k=n`$. A bad coloring contains a monochromatic member, since $`p-n/s_L\ge1/2+1/(32h)`$. Include all these members as edges. Their number divided by $`m=m(n)`$ is

```math
 O\big(hn\exp(-n/(32h))\big)=o(\min(1,x)),                       \tag{3}
```

using $`m\ge2^{n-1}`$ from a random coloring. Thus every proper coloring makes $P_L$ good.

We will also use the following larger extensions. Suppose $`i\lt L`$ and all sets after $P_i$ are good. To get $k$ extra vertices of either specified color, $`1\le k\le n`$, choose the first $`j>i`$ with $`s_j\ge8k`$. It exists and $`s_j\le\max(2s_i,16k)`$. The estimate with $`p=1/4`$ supplies a family of at most

```math
 C(s_i+k)8^k                                                     \tag{4}
```

choices containing a suitable extension for every such coloring. Here and below $C$ denotes absolute constants that may change between occurrences.

## Projections

Fix an $n$-uniform obstruction $H$ with $m$ edges. When $`\ell\le n`$ independently assigned uniform cells have $d$ repetitions, meaning $d$ is $`\ell`$ minus the number of distinct cells, then for $`z\ge1`$,

```math
 \mathbb E z^d\le\prod_{j=1}^{\ell}
 \left(1+(z-1)\frac{j-1}{q}\right)
 \le\exp((z-1)\lambda).                                        \tag{5}
```

Indeed, the next cell repeats one of the previous cells with conditional probability at most $`(j-1)/q`$. This also proves $`\Pr(d>0)\le\lambda`$.

### Excluding a last bad set

For each $`i\lt L`$ we add a family of edges ruling out every coloring in which $P_i$ is bad and all later sets are good. Call the majority color on $P_i$ red and the other blue. These names are local to the coloring. Put

```math
 s=s_i,\quad g=g_i,\quad a=1-\delta_i,\quad b=\delta_{i+1},
 \quad A=a-g/4,\quad B=b-g/4,\quad t=gs/1024.
```

At least a fraction $a$ of $P_i$ is red, and at least a fraction $b$ of $`P_{i+1}`$ is blue. Crucially $`A+B=1+g/2`$. Map each vertex of $H$ independently to a symbol $R$ with probability $`tA/n`$, to a symbol $B_0$ with probability $`tB/n`$, and otherwise to a uniform cell. These probabilities are valid since $`s\lt32hn`$ and $`g\le1/(64h)`$. The symbols are instructions for constructing edges. They are not vertices.

For an edge of $H$ let $r,w$ be its numbers of $R,B_0$ assignments, respectively. Keep the set of distinct cells in its image. With $d$ repetitions among its cell assignments, the number of missing vertices is $`k=r+w+d`$.

* If $`w=0`$, include every extension of the image by the following $k$-sets. For $`k\le gs/4`$ use the covering estimate on $P_i$ with density $a$, at cost at most $`3sA^{-k}`$. For larger $k$ use (4).
* If $`r=0`$, do the same with $`P_{i+1}`$ and density $b$ for $`k\le gs/4`$, at cost at most $`6sB^{-k}`$. For larger $k$ use (4).
* Apply both rules when both counts vanish. If both are positive, add nothing.

The construction uses no knowledge of the coloring. Given a coloring with last bad set $P_i$, pull it back to $H$ using the colors of the cells, red for $R$ and blue for $B_0$. A monochromatic edge exists. In the red case it has $`w=0`$ and the first rule supplies an all-red extension. In the blue case the second rule supplies an all-blue one. This proves the required exclusion for every map, including when the cell image is empty.

For the first rule and small $k$, condition on all the symbol positions and apply (5) to the remaining cell draws. The expected cost per original edge is bounded by

```math
 \begin{aligned}
 3s e^{(A^{-1}-1)\lambda}
       \mathbb E[\mathbf 1_{\{w=0\}} A^{-r}]
 &=3s e^{(A^{-1}-1)\lambda}
       \left(1-\frac{t(A+B)}n+\frac tn\right)^n
 \\ &\le 3s\exp\left((A^{-1}-1)\lambda-tg/2\right).
 \end{aligned}                                                    \tag{6}
```

The second rule gives the analogous estimate with $B$ and $6s$. Both $A$ and $B$ are at least $`1/2-33/(256h)`$, so their reciprocals are at most $`2+1/h`$. By (2) the two costs together are at most

```math
 Cs\exp(x-g^2s/2048).                                            \tag{7}
```

For the larger extensions, $`k>gs/4=256t`$. Since $`s+k\le s2^k`$ for $`k\ge1`$, (4) costs at most $`Cs\,32^k2^{-256t}`$. We can drop both symbol restrictions. By (5) and the binomial law of $`r+w`$,

```math
 \mathbb E 32^k\le e^{31\lambda}\mathbb E 32^{r+w}
 \le \exp(31\lambda+31t(A+B)).
```

Thus the large extensions cost at most $`Cs\exp(31\lambda-100t)`$ in expectation per edge, since $`256\log 2-31(1+g/2)>100`$.

To sum these estimates, observe that

```math
 g_i^2s_i=\frac{S}{4096h^2}(9/8)^i,\qquad
 t_i=\frac{S}{65536h}(3/2)^i .
```

For $`v\ge1`$ and fixed $`b_*>1`$ we have
$`\sum_{i\ge0}2^i e^{-v b_*^i}\le C_{b_*}e^{-v}`$
by factoring out $`e^{-v}`$ and bounding the remaining series at $`v=1`$. Hence for an absolute $`c>0`$ and large enough $K$, all last-bad exclusions together cost at most

```math
 CmS\left(e^{x-cKu}+e^{31\lambda-cKhu}\right)                     \tag{8}
```

in expectation. For $`x\le1`$ this is $`O(mx)`$, since $`S=O(Ku)`$ and $`u=1+\log(1/x)`$. For $`x\ge1`$ it is $`O(mx^2 e^x)`$, using $`\lambda\le2x`$ and choosing $K$ once so that $`cK>64`$.

### When every set is good

Finally map $H$ to the cells alone, independently and uniformly. Keep every image with no repetitions as one edge. For $`1\le d\le g_0S/4`$ extend by the $d$-sets of the covering estimate on $P_0$ with density $`\delta_0`$. The same family works for both colors. For $`d>g_0S/4`$ use (4) with $`i=0`$. If every set is good, pulling the coloring back to $H$ gives a monochromatic image that has a monochromatic extension.

The larger extensions obey the large-extension estimate for $`i=0`$ with no symbol cost. For the smaller positive deficits set $`z=(\delta_0-g_0/4)^{-1}\le2+1/h`$. Their expected cost per edge is at most

```math
 3S\,\mathbb E[z^d\mathbf 1_{\{d>0\}}]
 \le 3S\min\{e^{(z-1)\lambda},\ e^{(z-1)\lambda}-1+\lambda\}.
```

This is $`O(x\log(e/x))`$ for $`x\le1`$, and $`O(x^2 e^x)`$ otherwise. Adding the at most $m$ full images, (3) and (8) proves (1). Indeed, every realization excludes every coloring, and some realization has at most the expected total number of edges. Removing duplicate edges can only lower this total.

## Comparison with balanced sampling

Let $`p_N`$ be the probability that a fixed edge is monochromatic under a uniform coloring with $`\lfloor N/2\rfloor`$ red vertices. Put $`N'=2\lceil N/2\rceil`$. For $`N\ge2n`$,

```math
 p_N=\frac{\binom{\lfloor N/2\rfloor}n+\binom{\lceil N/2\rceil}n}{\binom Nn}
 =2^{1-n}\prod_{j=0}^{n-1}\left(1-\frac{j}{N'-j}\right).
```

For odd $N$, delete a random vertex from a uniformly balanced coloring on $`N+1`$ vertices and interchange colors if needed. By symmetry the monochromatic probability is unchanged. The product follows from the even case. Throughout (1), taking logarithms gives $`p_N=2^{1-n}\exp(-x+O(n^3/N^2))`$. Thus the exponential factor in (1) is the reciprocal of the balanced sampling penalty up to a bounded factor. The union bound gives $`m(n,N)\ge1/p_N`$, which does **not** imply a matching lower bound on the ratio in (1).

For example, for fixed $`c>0`$ at $`N=\lfloor n^2/(2c\log n)\rfloor`$, (1) gives $`m(n,N)=O_c(n^c(\log n)^2m(n))`$. Direct random sampling pays $`O(N/p_N)`$ edges, by the union bound over all colorings and the fact that balanced colorings minimize the monochromatic probability. The estimate in terms of $m(n)$ transfers any future improvement in the unrestricted upper bound.

## Sources and checks

The exact target and the search of 25 December are recorded in [issue 1607](https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-8076653943). The earlier compression draft credits Gemini Neon for the logarithmic rows. The new step is to force increasing lower bounds on both color densities by projecting the same obstruction with two extra symbols. This argument uses neither the correctness of the earlier estimates nor an assumed asymptotic for $m(n)$.

[Grill and Linzmayer](https://arxiv.org/abs/2403.05674) study lower bounds, including the role of the vertex count. The [explicit construction of December 2026](https://doi.org/10.5281/zenodo.25143688) gives polynomial overhead relative to $`2^n`$ on $`\Theta(n^2/\log n)`$ vertices. Here the comparison is with the unknown optimum $m(n)$. Targeted searches for vertex compression, near-minimum non-two-colorable hypergraphs and fixed-order Property B bounds found no earlier proof of (1). This was a bounded search.

OpenAI Codex developed the proof for Cinna Davis. A second Codex agent checked the projection and tail estimates and suggested retaining the sharp exponential term in the last-bad estimates. This research note is a written partial result. No Lean verification is claimed.

The [finite checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/check_quadratic.py) uses exact rational arithmetic. It enumerates 14,944 assignments of one edge to cells and symbols, tests 80,080 extension cases with two small sets of extra vertices, and checks the balanced probability for both parities through uniformity nine. It deliberately changes the cutoff in the small examples to exercise both extension rules. These checks illustrate the identities and the deterministic coloring argument. They do not test the asymptotic choice of constants.
