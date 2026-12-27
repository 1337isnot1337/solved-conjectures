# Why translated matchings of a fixed ratio need many short blocks

OpenAI Codex and Cinna Davis · 27 December 2026

A possible construction for [Erdős 734](https://www.erdosproblems.com/734) takes the edges of a complete graph as points. The stars cover pairs of edges that meet. This leaves the task of covering every pair of disjoint edges exactly once by matchings. On a field of characteristic two the edges of any one nonzero difference already form a matching.

We show that one algebraic way of completing this construction forces **linear** multiplicity at a small size. We first give a bound on families of packings that does not use a field.

## A bound for several packings on the same set

On $`N`$ points let there be $`L`$ packings, called columns. A column consists of blocks of size at least two, with each pair of distinct points covered at most once in that column. Across different columns count blocks with multiplicity. Suppose that

1. each pair is covered in exactly $`L/2`$ columns, and
2. for every two distinct columns $`u,v`$ there is a permutation $`\sigma`$ of the points with no fixed point such that for every $`d`$ exactly one of these two columns covers $`\{d,\sigma(d)\}`$.

**Theorem.** Fix $`0<\delta<2/3`$. If $`L\le (2/3-\delta)N`$ and $`L`$ is sufficiently large in terms of $`\delta`$, some size at most $`C_\delta\sqrt N`$ occurs at least $`c_\delta L`$ times, for positive constants depending only on $`\delta`$.

### Counting points used more than once

Suppose the theorem fails. For arbitrarily large integers $`A`$ take examples with $`L\ge A`$ and with every size up to $`A\sqrt N`$ occurring fewer than $`L/A^3`$ times. Work along this sequence. The total size of all blocks up to this cutoff is $`O(NL/A)`$.

In one column let $`I`$ be the total size of the larger blocks, $`H`$ the size of their union, $`b`$ their number and $`r_d`$ the number through point $`d`$. If $`I>0`$, Cauchy–Schwarz and the intersection bound give
```math
 I^2\le H\sum_d r_d^2\le H(I+b^2)\le HI+I^2/A^2.
```
Indeed $`b\le I/(A\sqrt N)`$ and $`H\le N`$. Thus $`I-H\le N/(A^2-1)`$. Let $`E_u`$ be the total size of **all** blocks in column $`u`$ minus the size of their union. Adding a block increases this excess by at most its size, so
```math
 \sum_u E_u=o(NL). \tag{1}
```

Write $`p_u`$ for the largest block size in column $`u`$ divided by $`N`$, or zero for an empty column. Put
```math
 F_u=N^{-2}\sum_{D\text{ in }u}|D|^2.
```
Since $`k^2\le2k(k-1)`$ for $`k\ge2`$, each $`F_u\le2`$. Counting ordered pairs by condition 1 and using (1) gives
```math
 \frac1L\sum_u F_u=\frac12+o(1). \tag{2}
```

### Large blocks in different columns

Take blocks $`C,D`$ in distinct columns $`u,v`$. At most $`E_u+E_v`$ points of $`C\cap D`$ lie in a second block of either column. For every other point $`d`$ of the intersection, condition 2 sends $`d`$ into the symmetric difference $`C\mathbin{\triangle}D`$. Indeed the block covering the pair in either column would have to be the displayed block there. Injectivity gives
```math
 3|C\cap D|\le |C|+|D|+E_u+E_v. \tag{3}
```

For every fixed $`\eta>0`$, only $`o(L)`$ columns have $`p_u>2/3+\eta`$. Otherwise, by (1), on a subsequence we could take $`T\to\infty`$ such columns with $`E_u=o(N)`$ uniformly, choosing a largest block in each. Write $`p`$ for their mean relative size. By Cauchy–Schwarz on their point multiplicities, the sum of intersection sizes over ordered pairs of these blocks, including the diagonal, is at least $`N T^2 p^2`$. By (3) it is at most
```math
 NT+NT(T-1)\left(\frac{2p}{3}+o(1)\right),
```
impossible for $`p>2/3+\eta`$.

Consequently, after passing to a subsequence we may select one column per example with
```math
 E_u=o(N),\qquad p_u\le2/3+o(1),\qquad F_u\ge1/2-o(1). \tag{4}
```
For each fixed tolerance, the first two requirements discard a vanishing proportion of columns. The last one then follows from (2) and $`F_u\le2`$. Take the tolerances successively to zero. Since $`F_u\le p_u(1+E_u/N)`$, we can take $`p_u\to p\in[1/2,2/3]`$ and $`F_u\to F\ge1/2`$.

### A second bound from one block

In the selected column take a largest block $`C`$, and set $`f_d=\mathbf1_C(d)-p_u`$. Its sum is zero. If $`r(d)`$ counts all blocks at $`d`$ across all columns, condition 1 gives
```math
 \sum_{v}\sum_{D\text{ in }v}\left(\sum_{d\in D}f_d\right)^2
 =\sum_d(r(d)-L/2)f_d^2
 \le \frac L2 Np_u(1-p_u)+\sum_v E_v . \tag{5}
```
The upper bound allows one block per point in each column, then charges extra incidences at cost at most one each.

Keep only column $`u`$ on the left. The term for $`C`$ is $`N^2p_u^2(1-p_u)^2`$. Every other $`D`$ there meets $`C`$ at most once, so its term is at least $`p_u^2|D|^2-2|D|`$. These errors sum to $`O(N)`$ by (4). Divide by $`N^2`$ and use (1) and $`L/(2N)\le a=1/3-\delta/2`$. We get
```math
 p^2(1-p)^2+p^2(F-p^2)\le a p(1-p),
 \qquad F\le 2p-1+a(1/p-1).
```
The right side is convex on $`[1/2,2/3]`$. At the endpoints it equals $`a`$ and $`1/3+a/2`$, both strictly below $`1/2`$. This contradicts (4) and proves the theorem.

## Application to translated matchings

Let $`K`$ be a field of order $`q`$, a power of two. Its unordered pairs are the $`n=q(q-1)/2`$ points of our design. For $`d\ne0`$ the row of difference $`d`$ consists of all $`\{x,x+d\}`$. Write
```math
 U=\{z^2+z:z\in K\},\qquad |U|=q/2.
```
For each $`u\in U`$ choose a root $`z`$ of $`z^2+z=u`$. The other root $`z+1`$ gives the same unordered pairs. For a centre $`t\in K`$ form the set
```math
 \mathcal L(t,u)=\left\{\{t+zd,t+(z+1)d\}:d\in K^\times\right\}. \tag{6}
```
At $`u=0`$ this is the star at $`t`$. For $`u\ne0`$ the two offsets from $`t`$ have common ratio $`z/(z+1)`$ up to inversion as $`d`$ varies.

**Corollary.** Cover all pairs of points in different rows exactly once by blocks of size at least two, each a subset of a set (6). Suppose this block family is invariant under simultaneous translation of all endpoints. Then for large $`q`$ some size $`O(n^{1/4})`$ occurs $`\Omega(n)`$ times. No condition on the handling of pairs in one row is needed.

In particular one can start with the full stars and the full rows as blocks. All remaining blocks must be matchings, since stars have already used the pairs of intersecting edges. Even allowing many matchings at each ratio and centre, the translated construction cannot give the multiplicity in [Erdős's question](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12).

**Proof.** Every block uses distinct differences $`d`$. A translation fixing it fixes every one of its edges setwise, so the translation amount lies in $`\{0,d\}`$ for every difference present. There are at least two, hence each orbit has $`q`$ blocks. Choose a containing set (6) for one representative of each orbit and translate this assignment with the block. There is exactly one block per orbit assigned centre zero.

For each $`u`$ form a column of blocks on the $`N=q-1`$ differences by taking the difference sets of the blocks assigned to $`\mathcal L(0,u)`$. This is a packing, since the carrier has one point per row. Write $`b_u(d,e)`$ for the indicator that the column covers $`\{d,e\}`$.

Fix $`u=z^2+z`$ and take the two points of $`\mathcal L(0,u)`$ in distinct rows $`d,e`$. A carrier $`\mathcal L(t,v)`$ contains both precisely when
```math
 v=(z+t/d)^2+(z+t/d)=(z+t/e)^2+(z+t/e).
```
This requires $`t(1/d+1/e)\in\{0,1\}`$. The two possibilities are
```math
 (t,v)=(0,u)\quad\text{and}\quad
 (t,v)=\left(\frac{de}{d+e},\,u+\frac{de}{(d+e)^2}\right).
```
By exact coverage and the translation of assignments,
```math
 b_u(d,e)+b_{u+de/(d+e)^2}(d,e)=1. \tag{7}
```
The shift of $`u`$ is a nonzero member of the additive group $`U`$, so (7) gives condition 1 with $`L=q/2`$.

For any distinct $`u,v`$ choose $`w`$ with $`w^2+w=u+v`$. Then $`w\notin\{0,1\}`$. Set $`r=w/(w+1)`$. We have $`r\notin\{0,1\}`$ and $`r/(1+r)^2=u+v`$. Thus $`\sigma(d)=rd`$ is a permutation without fixed points giving condition 2 by (7). For large $`q`$ we have $`L/N<2/3-1/10`$. The theorem gives $`\gg q`$ column blocks of one size $`O(\sqrt q)`$. Each represents a different orbit of $`q`$ blocks. This proves the corollary.

The common ratio and translation hypotheses restrict the construction. Neither the general matching approach nor the unrestricted pairwise balanced design problem is settled here.
