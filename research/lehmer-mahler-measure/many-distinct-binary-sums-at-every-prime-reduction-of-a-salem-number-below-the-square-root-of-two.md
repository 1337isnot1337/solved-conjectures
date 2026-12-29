# Many distinct binary sums at every prime reduction of a Salem number below the square root of two

Let $`1\lt\beta\lt\sqrt2`$ be a fixed Salem number of degree $`d`$, and put $`u=d-2`$. Write $`S_n(t)=\{\sum_{i=0}^{n-1}e_it^i:e_i\in\{0,1\}\}`$. For every prime $`p`$, every root $`x`$ of its minimal polynomial in $`\mathbb F_p`$, and every $`n\ge1`$,

```math
 |S_n(\beta)|\asymp_\beta\beta^n n^u,\qquad
 |S_n(x)|\asymp_\beta\min\{p,\beta^n n^u\}.                         \tag{1}
```

There are also a finite set $`E\subset\mathbb Z[\beta]`$ and a constant $`C_\beta`$ such that, writing $`E(x)`$ for its reduction,

```math
 S_n(x)+E(x)=\mathbb F_p
       \qquad\text{whenever}\qquad \beta^n n^u\ge C_\beta p.             \tag{2}
```

The result uses ordinary binary digits at the specified root and needs no lower bound on its multiplicative order. It extends the earlier product covering below the plastic number. At the larger bases considered here, we allow both choices at an occasional digit whose projection on the current direction is small. Expansion in the real coordinate then forces one of the two paths to make progress in the unit-circle coordinates. [Earlier two-sign construction and prime reduction](how-many-binary-subset-sums-does-a-small-salem-number-have.md#two-choices-of-signs).

## A finite pattern in the compact coordinates

Take one member $`z_\ell`$ of each conjugate pair on the unit circle, put $`s=u/2`$, and use the real Euclidean inner product on $`\mathbb C^s`$. The angles of the $`z_\ell`$ in turns are rationally independent together with one. In any multiplicative relation up to a root of unity, take an automorphism of the normal closure sending $`z_\ell`$ to $`\beta`$. Its reciprocal is the unique conjugate sent to $`\beta^{-1}`$. Taking absolute values gives zero for the exponent of $`z_\ell`$.

Write $`z=(z_\ell)_\ell`$, and use coordinatewise multiplication and powers on $`\mathbb T^s`$. For a real unit vector $`w`$ in $`\mathbb C^s`$ write $`f_w(t)=\langle w,t\rangle`$. For every finite set $`J`$ of nonzero integers there are $`\delta>0`$ and $`H\ge1`$ with the following property. Every string of $`H`$ consecutive points of the rotation $`t\mapsto z^{-2}t`$, from any starting point, contains a point satisfying

```math
 |f_w(t)|\lt\delta/4,\qquad
 |f_w(z^v t)|>\delta\quad(v\in J).                                    \tag{3}
```

First fix $`w`$ and write $`B_v(t)=\sum_\ell\overline{w_\ell}z_\ell^v t_\ell`$. For each $`v\in J`$ the function $`\mathop{\mathrm{Im}}(B_v\overline{B_0})`$ is a nonzero real trigonometric polynomial. With just one active coordinate this follows from $`z_\ell^v\ne\pm1`$. With two distinct active coordinates $`i,h`$, the coefficient at $`t_i/t_h`$ is a nonzero multiple of $`z_i^v-\overline{z_h^v}`$, which is nonzero by angular independence. Take a point where none of these finitely many trigonometric polynomials vanishes. In particular $`B_0\ne0`$. Rotating all coordinates by $`i\overline{B_0}/|B_0|`$ gives $`f_w=0`$ and makes all the translated real projections nonzero. For nearby $`w`$ this rotation varies continuously. Compactness of the sphere therefore supplies a uniform lower bound on the translated absolute values attainable at such a zero. Choose a common $`\delta`$ below half that bound. Continuity gives an open cover of the sphere and a nonempty open torus patch for each member on which (3) holds for all its directions. Take a finite subcover. Every orbit enters each selected patch within bounded time by minimality and compactness of the torus.

## Two real paths force a decrease

Put $`\rho=\beta^2`$. Fix a positive odd $`M`$ with $`A=\beta^M`$ satisfying $`(2-\rho)A\ge1`$, then choose $`k\ge1`$ with $`\rho^k>A`$. Apply (3) with $`J=\{M-2j:0\le j\le k\}`$, whose elements are nonzero. Put $`R=\mathop{\mathrm{diag}}(z_\ell^2)`$ and $`D=(1,\ldots,1)`$. Place signs $`b`$ at exponents $`2i`$ and signs $`a`$ at exponents $`2i+M`$. The sites are disjoint. Reading pairs in descending Horner order gives the updates

```math
   y'=\rho y+b+A a,\qquad Z'=RZ+Db+z^M a.                             \tag{4}
```

For either specified low sign $`b`$ and any $`|y|\le A`$, one of the high signs $`a`$ keeps $`|y'|\le A`$, since $`|\rho y+b|\le2A`$.

Consider a block of $`L`$ steps. Its starting compact state is $`Z`$. Fix $`w=R^LZ/\|Z\|`$ when $`Z\ne0`$ and any unit vector otherwise. The successive contributions to the final projection on $`w`$ are $`b f_w(t)+a f_w(z^M t)`$ at $`t=z^{2(L-1)},z^{2(L-2)},\ldots,1`$. Prescribe the low sign opposite $`f_w(t)`$, fixing either sign at zero. For arbitrary real-admissible high signs the contribution is at most $`g_w(t)=|f_w(z^M t)|-|f_w(t)|`$. This function has torus integral zero by translation invariance. Its rotation averages tend uniformly to zero over both the starting point and $`w`$. For each $`w`$ this follows from uniform equidistribution for continuous functions. Compactness and uniform continuity give the assertion for the whole family.

Divide the block into cells of $`H+k`$ steps. In the first $`H`$ steps of each complete cell select a site from (3). Follow the prescribed signs up to it. Try both choices of its low sign, and on the next $`k`$ steps use the same prescribed low signs on both paths. Choose any high signs on each path that keep its real state in $`[-A,A]`$. If both paths used the maximizing high sign at every one of these $`k+1`$ sites, their high signs would agree throughout since all these high projections have absolute value greater than $`\delta`$. Their final real states would differ by $`2\rho^k>2A`$, which is impossible. Keep a path with a nonmaximizing high sign. It gains at least $`2\delta`$ over the sum of the upper bounds $`g_w`$, at a cost less than $`\delta/2`$ for the possibly changed low sign. Finish the cell with the prescribed lows and any admissible highs.

Choose a fixed multiple $`L`$ of $`H+k`$ so large that the absolute sum of the $`g_w`$ over a block is at most $`L\delta/(2(H+k))`$. The displacement from $`R^LZ`$ has projection at most $`-cL`$, with $`c=\delta/(H+k)`$, and norm at most $`K=2L\sqrt{s}`$. Consequently

```math
   \|Z_{\mathrm{next}}\|^2\le\|Z\|^2-2cL\|Z\|+K^2.                    \tag{5}
```

There is a fixed $`T`$ such that above $`T`$ the norm drops by at least $`cL/2`$. The ball of radius $`T+K`$ is invariant at block boundaries. The signs keep the real state in $`[-A,A]`$ throughout independently of the initial compact state.

## The native box and the finite error set

For large $`n`$ take $`N=L\lfloor(n-M)/(2L)\rfloor`$ pairs. For any real target $`|\theta|\le A\rho^N`$ and compact target $`\|\eta\|\le cN/4`$, start (4) from $`y=-\rho^{-N}\theta`$ and $`Z=-R^{-N}\eta`$. The final signed word approximates those targets with errors at most $`A`$ and $`T+K`$. Replacing each sign by its corresponding bit translates and rescales this set. The occupied sites are below $`n`$ and $`n-2N=O_\beta(1)`$. Thus the projections of the binary words approximate, with bounded error, every point of a translate of an interval of length $`c_\beta\beta^n`$ times a $`u`$-dimensional ball of radius $`c_\beta n`$. Volume comparison gives the native lower bound of (1). All binary words lie in a box with side lengths $`O_\beta(\beta^n)`$ at the expanding place, $`O_\beta(1)`$ at the contracting place, and $`O_\beta(n)`$ at the remaining places. The fixed order lattice in the full embedding space gives the matching upper bound.

If two distinct native sums agree at $`x`$, their nonzero difference has integer norm divisible by $`p`$. Its contracting coordinate is bounded, and the product over its unit-circle coordinates, counting complex places twice, is $`O_\beta(n^u)`$. Thus their expanding real values differ by at least $`c_\beta p/n^u`$. Every modular fiber has size at most $`1+C_\beta\beta^n n^u/p`$. Division gives the second assertion of (1).

For (2), enlarge the native target by a fixed interval at the contracting place and use a product of complex discs inside its compact ball. Scale this translated product to fixed radii. Its product of original radii, counting complex places twice, is $`V\asymp_\beta\beta^n n^u`$. The reduction ideal $`\ker(\mathbb Z[\beta]\to\mathbb F_p)`$ has scaled covolume $`C_\beta p/V`$. Every nonzero ideal element has norm divisible by $`p`$, hence scaled Euclidean length at least $`c_\beta(p/V)^{1/d}`$. Minkowski's second theorem bounds the last successive minimum and thus the covering radius by $`C'_\beta(p/V)^{1/d}`$. For $`V\ge C''_\beta p`$, every coset meets the translated product. Each such representative differs from a binary word by an order element bounded in every embedding. The finitely many such differences supply $`E`$ simultaneously at every reduction. [Scaled ideal covering argument](how-a-periodic-rounding-background-fills-the-prime-field-with-binary-words.md).

At a sufficiently small fixed positive fraction of field coverage, (1) places the first width at $`(\ln p-u\ln\ln p)/\ln\beta+O_\beta(1)`$, with the additive constant also depending on the fraction. A bounded number of consecutive blocks of this width cover the whole field by Cauchy–Davenport, since successive block supports are nonzero dilates of the same set.
