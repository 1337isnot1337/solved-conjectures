# Distinct products of even order via rainbow cycles

## Statement

For an integer $`r\ge2`$, let $`G_r(n)`$ denote the maximum size of a subset of the positive integers up to $`n`$ containing no solution

```math
a_1\cdots a_r=b_1\cdots b_r
```

in $`2r`$ **pairwise distinct** elements. This is [Pach's convention](https://www.sciencedirect.com/science/article/pii/S0022314X15002000). Let $`F_{2r}(n)`$ denote the analogous maximum when the product of any $`2r`$ distinct elements must not be a square.

**Theorem.** For every fixed even $`r\ge4`$, as $`n\to\infty`$,

```math
F_{2r}(n)\le G_r(n)\le
\pi(n)+O_r\left(\frac{n^{1/2+2/(3r)}}{(\log n)^{3/2+2/r}}\right).
\tag{1}
```

The first inequality holds because multiplying the two sides of any forbidden equality gives a square. Both functions are at least $`\pi(n)`$ by unique factorization.

[Erdős #425(ii)](https://www.erdosproblems.com/425) assumes different $`r`$-subsets have different products, including subsets with common elements. Its maximum is therefore at most $`G_r(n)`$. At odd order $`r\ge5`$ the same question inherits (1) with $`r-1`$ in place of $`r`$, since a collision of order $`r-1`$ can be padded by a common unused element whenever the family has at least $`2r-1`$ members. This last deduction is specific to the overlapping-subset convention.

The exponent requested by Erdős at even order is $`1/2+1/(2r)`$. The gap in the exponent is $`1/(6r)`$. In particular (1) is a partial result.

## Two graph estimates

Throughout the proof $`r\ge4`$ is even and fixed. We use the following results.

- [Janzer, Theorem 1.4](https://arxiv.org/pdf/2006.01062#page=2). A simple properly edge-colored graph on $`v`$ vertices with no rainbow $`r`$-cycle has $`O_r(v^{1+2/r})`$ edges. Proper means that incident edges have different colors, and a rainbow cycle uses each color at most once. Take $`k=r/2`$ in the cited theorem.
- [Naor and Verstraëte, A Note on Bipartite Graphs Without 2k-Cycles](https://doi.org/10.1017/S0963548305007029). A bipartite graph on parts of sizes $`s\le t`$ with no $`2r`$-cycle has $`O_r(s+t+s^{1/2+1/r}t^{1/2})`$ edges. Here take $`k=r`$ in the even case.

Let $`A`$ be a family counted by $`G_r(n)`$. Remove the four elements of each member of a maximal collection of vertex-disjoint equalities $`ab=cd`$ on four distinct elements. There are fewer than $`r/2`$ such equalities, since multiplying $`r/2`$ of them would violate the hypothesis. Thus the cost is $`O_r(1)`$. In the remaining family there is no four-element equality.

Suppose we represent distinct remaining integers by edges $`uv`$ in a simple bipartite graph, with positive integer weights on both parts and each integer equal to the product of its endpoint weights. All edge labels are different. The weights need not be injective on the vertices. A $`2r`$-cycle is impossible since its alternating edge sets have equal products.

If the two parts have sizes $`s,t`$ in either order, we also have the estimate

```math
e\le t+O_r(s^{1+2/r}).
\tag{2}
```

At each vertex of the second part, pair its incident edges arbitrarily, leaving at most one unpaired. Each pair gives an edge between the two corresponding first-part vertices, colored by the second-part vertex. The coloring is proper. There are no parallel edges since two would give a four-cycle in the original graph and a four-element equality. A rainbow $`r`$-cycle would lift to a $`2r`$-cycle. Janzer's bound counts the pairs, proving (2). The coefficient one on $`t`$ is essential.

## Reduction to linear triples

Put $`\alpha=1/2+1/(2r)`$ and $`\beta=1-\alpha`$. We first account for at most $`\pi(n)+O_r(n^\alpha)`$ elements.

**Large primes.** If $`a`$ has a prime factor $`p>n^\alpha`$, use the edge $`(a/p,p)`$. Apply (2) with $`s\le n^\beta`$ and $`t\le\pi(n)`$. The error exponent is

```math
\beta(1+2/r)=\alpha-1/r^2.
```

**Two small factors.** Of the remaining integers, take all admitting $`a=uv`$ with $`u\le v\le n^\alpha`$, choosing one such split each. Those with $`u\le n^\beta`$ contribute $`O_r(n^\alpha)`$ by (2). For the rest group $`S/2\lt u\le S`$ with $`S=2^{-j}\sqrt n`$, $`j\ge0`$, $`S>n^\beta`$. The second graph estimate, with parts padded to sizes at most $`S`$ and $`2n/S`$ up to rounding, gives

```math
O_r\left(S+n/S+\sqrt n\,S^{1/r}\right)
```

per group. All three terms sum geometrically to $`O_r(n^\alpha)`$.

**Three factors.** Every integer still uncounted is a product of three factors at most $`n^\alpha`$. Indeed, start with its prime factors and merge any two whose product is at most $`n^\alpha`$. One or two final factors would give a split already counted, and four or more would contain two disjoint pairs of product greater than $`n^\alpha`$, impossible since $`2\alpha>1`$.

Choose such a triple $`x\le y\le z`$ with $`z`$ as large as possible. Every pair product exceeds $`n^\alpha`$, since otherwise we have a two-factor split. Consequently

```math
n^{1/r}\lt x\le y\le z\lt n^\beta,\qquad
y>n^{\alpha/2}.
\tag{3}
```

Use separate parts for the three coordinates. To ensure linearity, meaning that two coordinates determine at most one edge, form the bipartite graph of $`z`$ against $`(x,y)`$, weighting the latter by $`xy`$. Restrict to the pair vertices of degree at least two. With $`e`$ incident edges there are at most $`e/2`$ such vertices. Hence (2) gives $`e\le e/2+O_r(n^{\alpha-1/r^2})`$. Delete those edges. Repeat for the two other pairs of coordinates. The surviving triples are linear.

## Crossing the two small coordinates

In any subfamily of the surviving triples let $`P,Q,R`$ be the numbers of possible first, second and third coordinates, and let $`m`$ count its triples. We claim

```math
m\le R+O_r\left(\sqrt R\,(PQ)^{1/2+1/r}\right).
\tag{4}
```

Make two copies of the set of all $`PQ`$ pairs of first and second coordinates. For each **ordered** pair of distinct triples $`(x,y,z),(x',y',z)`$ with the same last entry put an edge

```math
(x,y')_{\rm left}\ \longleftrightarrow\ (x',y)_{\rm right}
\quad\text{of color } z.
```

The endpoints recover both original first–second pairs, so by linearity there are no parallel edges. Given a left endpoint and the color, $`x,z`$ recover $`y`$ and $`y',z`$ recover $`x'`$. The same argument holds on the right. The coloring is proper.

Give a pair $`(u,v)`$ the weight $`u/v`$. Along the edge from left to right the ratio of weights is

```math
\frac{x/y'}{x'/y}=\frac{xyz}{x'y'z}.
```

Use the reciprocal when traversing the edge backwards. Around any rainbow $`r`$-cycle the ratios telescope to one. This gives two equal products of $`r`$ elements each, all $`2r`$ distinct since each step uses two distinct triples and the steps have different third coordinates. Different triples represent different members of the original family. Thus no such cycle exists.

Writing $`d_z`$ for the number of triples over $`z`$, we obtain

```math
m^2/R-m\le\sum_z d_z(d_z-1)
\le O_r\left((PQ)^{1+2/r}\right)
```

by Cauchy–Schwarz and Janzer's theorem, proving (4) for nonempty families. Empty families are immediate. The crossed coordinates give equal part sizes in the auxiliary graph even when $`P`$ and $`Q`$ differ by a large power.

## Prime factors in the main range

Suppose $`z\le n^{2\alpha/3}`$. Then $`z^{3/2}\le n^\alpha`$ and $`y>z^{3/4}`$ by (3). Both $`x`$ and $`y`$ must be prime. Otherwise moving a prime divisor at most $`\sqrt z`$ from a composite one of them to $`z`$ increases the largest factor while keeping all three factors at most $`n^\alpha`$.

Also, every divisor $`d\le\sqrt z`$ of $`z`$ satisfies $`d\le z/y`$, since otherwise transferring it to $`y`$ would again increase the largest factor. It follows that

```math
z=bp,\quad p\text{ prime},\quad b\le z/y.
\tag{5}
```

Indeed, if no prime factor of $`z`$ exceeds $`\sqrt z`$, every prime factor is at most $`z/y`$. Multiply them, counting multiplicities, until their product first exceeds $`z/y`$. This divisor is at most $`(z/y)^2\lt\sqrt z`$, a contradiction. Removing a prime factor larger than $`\sqrt z`$ leaves a divisor at most $`\sqrt z`$, proving (5).

## Summation

Use dyadic boxes with $`X/2\lt x\le X`$, $`Y/2\lt y\le Y`$, $`Z/2\lt z\le Z`$, where $`X\le Y\le Z`$ are powers of two and $`XYZ\le8n`$. Split each box at $`z=n^{2\alpha/3}`$ and apply (4) separately to the two pieces. The linear terms $`R`$ total $`O_r(n^\beta\log^3 n)`$ by (3).

When $`z>n^{2\alpha/3}`$, we have $`XY\le4n^{2/3-1/(3r)}`$. The second term of (4) is bounded by

```math
O_r\left(\sqrt{XYZ}\,(XY)^{1/r}\right)
=O_r\left(n^{1/2+2/(3r)-1/(3r^2)}\right).
```

Even summed over $`O(\log^3 n)`$ boxes this is smaller than the error in (1).

In the other piece, Chebyshev's prime bound and (3) give $`P\ll_r X/\log n`$ and $`Q\ll_r Y/\log n`$. By (5),

```math
R\le \sum_{b\le 2Z/Y}\pi(Z/b)
\ll_r \frac{Z}{\log n}\bigl(1+\log(Z/Y)\bigr),
```

since $`Z/b\ge Y/2`$ and $`Y>n^{\alpha/2}`$. Thus the nonlinear term in (4) is

```math
O_r\left(
\frac{\sqrt{XYZ}\,(XY)^{1/r}\sqrt{1+\log(Z/Y)}}
     {(\log n)^{3/2+2/r}}
\right).
```

Write $`Y/X=2^i`$, $`Z/Y=2^j`$ and $`XYZ=2^l`$. The numerator is at most a constant times

```math
2^{l(1/2+2/(3r))}\,
2^{-(i+2j)/(3r)}\sqrt{1+j}.
```

The triple $`(i,j,l)`$ determines the box uniquely. Summing over $`i,j\ge0`$ costs a constant depending only on $`r`$, and summing over $`2^l\le8n`$ costs $`O_r(n^{1/2+2/(3r)})`$. This proves (1) since $`\alpha\lt 1/2+2/(3r)`$.
