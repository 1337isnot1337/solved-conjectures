# Exact exponential rate for forbidden distances

Fix $`d\ge2`$ and a finite nonempty set $`B`$ of positive distances. Let $`M_k(B)`$ be the greatest ordinary chromatic number obtained by forbidding a union of $`k`$ positive dilates of $`B`$. Let $`I_k(B)`$ be the same maximum with the **dilation factors** algebraically independent over $`\mathbb Q`$. Write $`m=m_d(B)`$ for the supremum of upper densities of measurable sets avoiding $`B`$.

**Theorem.** For every $`k`$,

```math
 m^{-k}\le I_k(B)\le M_k(B),\qquad
 \lim_{k\to\infty}I_k(B)^{1/k}=
 \lim_{k\to\infty}M_k(B)^{1/k}=\frac1m .
```

In particular, taking $`B=\{1\}`$, even restricting to algebraically independent forbidden distances leaves the exponential rate unchanged. This disproves [Bukh’s conjecture, p. 21](https://arxiv.org/pdf/math/0703856#page=21) in every dimension at least two. It sharpens the growth comparison in [Erdős 706](https://www.erdosproblems.com/706) for the plane. The earlier disproof of polynomial growth there is due to others. The formula here identifies the rate in terms of a one-distance extremal density, without asserting a numerical evaluation of that density.

## Lower bound

The number $`m`$ is positive by using small balls on a sufficiently spaced periodic grid. It is at most $`1/2`$ by comparing any avoiding set to its disjoint translate by one forbidden vector. For any nonempty finite set of positive distances the chromatic number is finite. For example tile by sufficiently small cubes and colour the cube indices periodically with a sufficiently large period in each coordinate. A product of such colourings for the $`k`$ dilates bounds both suprema by a finite integer depending only on $`B,d,k`$, so the maxima exist.

By the [transfer theorem](transfer.md), a proper $`q`$-colouring for distances $`D`$ implies $`q\ge 1/m_d(D)`$. Indeed a measurable partition has a class of upper density at least $`1/q`$. By [Bukh, Theorem 1](https://arxiv.org/pdf/math/0703856#page=2),

```math
 m_d(t_1B\cup\cdots\cup t_kB)\longrightarrow m^k
```

as all consecutive ratios $`t_{j+1}/t_j`$ tend to infinity, for fixed $`k`$ (reverse the order in his statement). We can do this through algebraically independent factors. Given any required separation, choose the factors successively in the allowed open rays, each time avoiding the countable algebraic closure of the field of previous choices. Taking the limit proves the lower bound. By compactness each required finite chromatic threshold has a finite point witness.

## Uniform upper bound

Fix $`0<p<m`$. There is a periodic closed set $`A`$ of density greater than $`p`$ avoiding all lengths in an open neighbourhood of $`B`$. To see this, take a measurable avoiding set of upper density greater than $`p`$. In an arbitrarily large cube of side $`L`$ chosen along its defining limsup, keep a compact subset $`C`$ of its intersection with that cube with

```math
 |C|>p(L+2\max B)^d .
```

This is possible by inner regularity and the fixed positive density slack. Repeat $`C`$ periodically in each coordinate with period $`T=L+2\max B`$. Different copies are at least $`2\max B`$ apart. Within one copy the distance set is compact and disjoint from $`B`$. Thus there is $`\delta>0`$ such that the closed $`\delta`$-neighbourhood $`A^+`$ of the periodic set still avoids $`B`$.

Take a finite $`\delta`$-net of size $`s`$ in the flat torus $`H=\mathbb R^d/T\mathbb Z^d`$. View $`A`$ and $`A^+`$ on this torus. The product of $`k`$ such nets has $`s^k`$ points. A uniform random translate of $`A^k`$ in $`H^k`$ covers any one point with probability greater than $`p^k`$. With

```math
 N=\left\lceil p^{-k}(1+k\log s)\right\rceil
```

independent translates, the expected number of missed net points is at most $`s^k\exp(-Np^k)\le e^{-1}`$. Fix translates covering the product net. The corresponding translates of $`(A^+)^k`$ cover the whole product, by approximating each coordinate within $`\delta`$.

For any positive factors $`t_1,\ldots,t_k`$, colour $`x\in\mathbb R^d`$ by the first covering translate containing

```math
 (x/t_1,\ldots,x/t_k)\pmod{T\mathbb Z^d}
```

with reduction in each coordinate. Points of the same colour have their $`j`$-th scaled representatives in a common translate of the periodic lift of $`A^+`$. Consequently their distance cannot be in $`t_j B`$ for any $`j`$. This is a proper colouring, even Borel. Since $`s`$ depends on $`p,B,d`$ alone, taking $`k`$-th roots gives a limsup at most $`1/p`$. Let $`p`$ increase to $`m`$.

## Arbitrary infinite sets

A set $`D\subset(0,\infty)`$ admits a finite proper colouring in dimension $`d\ge2`$ exactly when it lies in some $`[a,b]`$, $`0<a<b<\infty`$. The cube colouring proves sufficiency. Otherwise $`D`$ contains finite sequences of arbitrary length with successive ratios at least four, reversing the order if needed. The [planar bound](planar.md) rules out a finite colouring.

Equivalently, in every finite colouring all sufficiently small positive distances and all sufficiently large real distances occur between same-coloured points. Indeed apply the characterization to the set of distances that do not occur. No measurability is required.
