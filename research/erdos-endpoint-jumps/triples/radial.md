# Excluding concentration on a bounded number of vertices

[Three-uniform endpoint](README.md) · [Variable row estimate](links.md#varying-the-number-of-rows) · [Issue 1383](https://github.com/1337isnot1337/solved-conjectures/issues/1383)

**Research theorem, 12 December 2026.** Let $`G`$ be a finite simple 3-graph. Its edge polynomial is $`P`$ and $`L`$ is its maximum at nonnegative weights of sum three. A witness is an induced subgraph with maximum above one. We consider vertex-minimal witnesses and write $`x`$ for any maximizing weighting. All entries of $`x`$ are positive, and all partial derivatives at $`x`$ equal $`L`$ by mass transfer and Euler's identity.

For every fixed $`k`$, along any sequence of vertex-minimal witnesses with orders tending to infinity, the mass **outside** the $`k`$ largest coordinates stays bounded away from zero. More precisely, there are constants $`\delta_k>0`$ and $`N_k`$ such that for any such witness of order at least $`N_k`$, every $`k`$ vertices have total weight at most $`3-\delta_k`$.

We first give a finite criterion. It also gives an explicit bound at the exceptional two-row weighting in the [row analysis](links.md).

## A quadratic criterion

Suppose a nonnegative weighting $`u`$ of total three has support $`S`$ of size $`m`$, and

```math
P(u)=1,\qquad \partial_i P(u)=1\quad\text{for every vertex }i.
```

For $`v`$ outside $`S`$ let $`B_v`$ be the set of pairs in $`S`$ completing an edge with $`v`$. Write $`b`$ for the number of distinct sets $`B_v`$. If $`G`$ is a vertex-minimal witness, then

```math
\lvert V(G)\rvert\le \max\{4,m+2,m+b\}.
```

**Proof.** Along the segment from $`u`$ to $`x`$ write $`h=x-u`$. For a general vector $`z`$ of sum zero let $`Q(z)`$ denote the coefficient of $`t^2`$ in $`P(u+tz)`$. Thus

```math
Q(z)=\sum_{i\lt j}z_i z_j\sum_{k:\{i,j,k\}\in G}u_k .
```

The first derivative at $`t=0`$ vanishes on every such vector. Along $`h`$ the first derivative at $`t=1`$ also vanishes. Therefore

```math
P(u+th)=1+Q(h)t^2+P(h)t^3,\qquad
2Q(h)+3P(h)=0,\qquad Q(h)=3(L-1)>0 .
```

For any direction $`z`$ nonnegative off $`S`$, of sum zero and with $`Q(z)>0`$, sufficiently small positive $`t`$ gives a witness on $`S`$ and the support of $`z`$.

If two outside vertices $`v,w`$ have the same link on $`S`$ and form an edge with $`i\in S`$, then either some $`\{i,j\}`$ belongs to this common link or none does. In the former case $`vwi,vij,wij`$ give three edges on four vertices, already a witness. In the latter case taking $`z_v=z_w=1`$ and $`z_i=-2`$, with all other entries zero, gives $`Q(z)\ge u_i>0`$.

We may now assume that within each link class every pair has zero coefficient in $`Q`$. With the other coordinates fixed, $`Q`$ is affine in those of any one class. Move the entire nonnegative direction mass of this class onto a vertex maximizing its linear coefficient. Do this successively for all classes, starting from $`h`$. The final direction still has sum zero and positive quadratic coefficient and uses at most one vertex outside $`S`$ per class. This proves the bound. $`\square`$

The proof only uses one-sided feasibility at $`u`$. Full support of the maximizing weighting is essential for stationarity at $`x`$. A finite bound independent of $`G`$ follows from $`b\le2^{\binom m2}`$. The possible links are even an antichain, since they all have weighted sum one with strictly positive pair weights on $`S`$.

## Concentration would give such a support

Suppose instead that the mass outside some $`k`$ vertices tends to zero with the orders tending to infinity. Label these vertices first. Pass to a subsequence with the same induced graph on them and with convergent weights there. Let $`u`$ be the limit, zero elsewhere, and let $`S`$ consist of its positive coordinates. The total absolute difference from $`x`$ tends to zero.

The values $`P(u)`$ are identical on this subsequence and at most one, by minimality. On the simplex every partial derivative is bounded by $`9/2`$, so $`P(x)-P(u)`$ tends to zero. As $`L>1`$ we obtain $`P(u)=1`$ and $`L\to1`$. The partial derivatives at $`u`$ converge uniformly over all vertices to one, since those at $`x`$ are $`L`$ and each link polynomial changes by at most three times the total absolute difference. Yet all these derivatives at $`u`$ belong to the same finite set of subset sums of the pair weights on $`S`$. They must eventually equal one simultaneously. The finite criterion now bounds the orders by a constant depending only on $`k`$, a contradiction.

## An explicit exclusion at two rows

On the two rows of $`H_2`$, let $`u`$ give weight $`1/2`$ to each vertex and zero elsewhere. If a vertex-minimal witness contains this induced graph and has more than 42 vertices, then

```math
\lVert x-u\rVert_1>1/6.
```

Indeed $`P(u)=1`$. No derivative at $`u`$ can exceed one, since adding mass to the vertex and shrinking the old weights proportionally would give a witness on at most seven vertices. All derivatives are multiples of $`1/4`$. If the displayed distance were at most $`1/6`$, all would be strictly larger than $`3/4`$ by $`L>1`$ and the bound $`3/2`$ on the change per unit of total absolute difference from [Section 3](README.md#3-proof-of-the-local-theorem). They would then all equal one.

A tight outside link consists of four of the fifteen pairs. Exactly 36 possibilities survive the three forbidden configurations, as checked in [the finite enumeration](check.py). Thus $`m+b\le6+36=42`$, a contradiction. A [sharper matrix argument](two.md) reduces the order threshold from 42 to **eight**, with rational certificates for the possible positive cases.

Finally put $`d=\lVert x-u(s)\rVert_1`$ on any number $`n\ge3`$ of induced rows, and suppose the order is greater than eight and $`d\le1/25000`$. The [variable row estimate](links.md#varying-the-number-of-rows) now gives

```math
\max_i s_i\le 2h,\qquad h=\sqrt{\frac{3d}{2(1-1/\sqrt2)}} .
```

For otherwise two rows differ in mass by at most $`h`$ and the mass parameter outside them is at most $`(1+2c_0)h`$, where $`c_0=1-1/\sqrt2`$. The total absolute difference of the row parameter vector from a half on each of those two rows and zero elsewhere is at most $`2(1+2c_0)h`$. Each parameter occurs three times. Therefore $`x`$ would be within $`d+6(1+2c_0)h`$ of the two-row weighting, less than $`1/6`$ since $`1/4\lt c_0\lt1/3`$ and $`h\lt1/64`$. This is impossible.

Consequently all row parameters must tend to zero if maximizing weights of arbitrarily large minimal witnesses converge in total absolute difference to the family of balanced rows. The result allows genuinely diffuse sequences. The unrestricted jump question at $`2/9`$ remains open. The concentration argument is by hand. The numerical order thresholds use the linked finite checks. No independent review, refereeing or Lean verification is claimed.
