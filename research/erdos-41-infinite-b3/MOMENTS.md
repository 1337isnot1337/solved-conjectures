# A cubic moment obstruction for infinite triple-sum sets

[Issue #1396](https://github.com/1337isnot1337/solved-conjectures/issues/1396#issuecomment-7650775347) · [Concentration theorem](SCALES.md) · [Source screen](SOURCES.md) · [Exact checks](check-moments.py)

**Research result, 12 December 2026.** Assume an infinite $`B_3`$ set grows at least at the cube-root rate. For most dyadic scales one can group almost all of the prefix into boundedly many intervals. The Fourier energies of these groups, sampled at one common random angle, are pairwise uncorrelated. Nevertheless, in the limit the centered third moment of their sum must be negative by an arbitrarily large multiple of the number of groups. This rules out even models in which arbitrarily large collections of the energies break up into independent groups of uniformly bounded size.

This is a necessary condition. The compensating positive contribution in the finite identity can escape on a very short arc. I do not know how to preclude the resulting dependence in general. [Erdős 41](https://www.erdosproblems.com/41) stays open.

## Finite identity and loss on an arc

In a $`B_3`$ set every sum of three elements determines the multiset of terms. Take disjoint nonempty finite subsets $`U_1,\ldots,U_k`$ of one such set of integers. Put $`m_i=|U_i|`$, $`M=\sum_i m_i`$, and for uniform $`\theta\in\mathbb R/\mathbb Z`$ let

```math
 Y_i=\frac1{m_i}\left|\sum_{a\in U_i} e^{2\pi i a\theta}\right|^2,\qquad
 S=\sum_i Y_i,\qquad Z=S-k.
```

Then

```math
 \mathbb E Y_i=1,\qquad
 \mathbb E (Y_i-1)(Y_j-1)=
 \mathbf{1}_{i=j}(1-1/m_i)
 \qquad
 \mathbb E Z^3=2\sum_i(1-1/m_i)(1-2/m_i). \tag{1}
```

Indeed $`Y_i-1`$ is the normalized sum over nonloop directed edges within $`U_i`$ with frequencies the endpoint differences. A product of two or three such edges integrates to zero unless the heads and tails form the same multiset, by uniqueness of triple sums, padding a shorter equality if necessary. For two edges this requires a reversed pair. For three it requires a directed triangle, with all vertices in one group. On three given vertices there are two orientations and six orderings, giving $`2m_i(m_i-1)(m_i-2)`$ contributing triples in group $`i`$.

Suppose all groups have diameter at most a real $`H\ge1`$ and $`M\ge4k`$. On the arc $`J=\{\|\theta\|_{\mathbb R/\mathbb Z}\le1/(6H)\}`$, each phase sum has modulus at least $`(\sqrt{3}/2)m_i`$. Rotate its arc of angular width at most $`\pi/3`$ to be centered at angle zero and take real parts. Consequently $`S\ge3M/4`$ and $`Z\ge M/2`$ on $`J`$. Using its length $`1/(3H)`$ gives

```math
 \int_{J^c}(-Z)^3\,d\theta\ge\frac{M^3}{24H}-2k. \tag{2}
```

For every $`B\gt0`$ this implies the bounded continuous test

```math
 \mathbb E\max\{(k-S)^3,-B\}\ge
 \frac{M^3}{24H}-2k-\frac{B}{3H}. \tag{3}
```

The sign is important. Without deleting the arc or bounding the negative tail, the expectation of $`(k-S)^3`$ is nonpositive by (1).

## A necessary condition at most exponents

Suppose $`A\subseteq\mathbb N`$ is a $`B_3`$ set with $`A(N)=|A\cap[1,N]|\ge cN^{1/3}`$ eventually for some $`c\gt0`$. Fix $`R\ge1`$ and $`0\lt\eta\lt1`$. There exist integers $`K,L_0`$ and a fixed $`\gamma\gt0`$ such that in every sufficiently late block of $`L\ge L_0`$ consecutive exponents $`j`$, all but at most $`\eta L`$ exponents have the following property.

Write $`N=2^j`$. There are $`k\le K`$ disjoint intervals of length at most $`\gamma N`$ whose nonempty intersections $`U_i`$ with $`A\cap[1,N]`$ cover all but $`\eta A(N)`$ elements, with

```math
 \mathbb E\max\{(k-S)^3,-B\}\ge (R+1)k-\frac{B}{3\gamma N}
 \qquad(B\gt0). \tag{4}
```

In particular one can fix $`B`$ arbitrarily large in advance and use $`Rk`$ as a lower bound on sufficiently late blocks.

To prove this take

```math
 0\lt\epsilon\lt\min\left\{1,\eta,\eta c,c/2,\frac{c^3}{384(R+3)}\right\}.
```

The [finite concentration theorem](SCALES.md) gives a cover by at most $`K_0`$ intervals of total length below $`\epsilon N`$, missing at most $`\epsilon N^{1/3}`$ points, at the required exponents. Merge overlapping intervals. Subdivide at length $`H=\gamma N`$ with $`\gamma=\epsilon/K_0`$, assigning a common endpoint to just one piece, and remove empty pieces. This gives $`k\le K=2K_0`$. Indeed each old interval requires at most one plus its length divided by $`H`$ pieces. The retained size satisfies $`M\ge cN^{1/3}/2`$. Thus $`M\ge4k`$ eventually, and

```math
 \frac{M^3}{24H}\ge\frac{c^3K_0}{192\epsilon}\ge(R+3)k.
```

Substitute in (3). Both the concentration step and this step work uniformly for finite sets on blocks with the same lower bound.

## The limit retains pairwise orthogonality

Take such exponents tending to infinity. Pass to a subsequence with $`k`$ fixed and with a joint weak limit $`(V_1,\ldots,V_k)`$ of the $`Y_i`$. Tightness follows from nonnegativity and mean one. From (1) each third moment is at most six, so all first and second products are uniformly integrable. Therefore the $`V_i`$ have mean one, variance at most one and pairwise zero covariance. Their third moments are finite by truncation. Applying (4) for every fixed $`B`$ and then letting $`B`$ tend to infinity yields

```math
 \mathbb E\left(\sum_{i=1}^k (V_i-1)\right)^3\le -(R+1)k. \tag{5}
```

Here the bounded tests have a common upper bound $`k^3`$ and decrease as $`B`$ increases. Taking the limit of the unbounded cubic moments directly would have given the wrong sign.

If the coordinates could be divided into independent groups of size at most $`R`$, put $`W_G=\sum_{i\in G}(V_i-1)`$. Then $`W_G\ge-|G|`$ and $`\mathbb E W_G^2\le|G|`$. Hence $`\mathbb E W_G^3\ge-|G|^2`$. Independence and centering would give a lower bound $`-\sum_G |G|^2\ge -Rk`$ for the left side of (5), a contradiction. The same proof only needs joint independence for any three or fewer groups.

In fact if $`k\ge3`$ and three different indices retain masses $`m_i\ge c_iN^{1/3}`$ with fixed $`c_i\gt0`$, they exhibit explicit third-order dependence. For those three indices the finite expectation of $`\prod_i Y_i`$ is one by (1) and the triangle argument. On $`J`$ its integral is at least $`9\prod_i c_i/(64\gamma)`$. For a fixed upper truncation of the product, its integral on $`J`$ tends to zero, while its integral off $`J`$ is at most one minus that lower bound. Pass to the limit and then remove the truncation. Using the first and second moments,

```math
 \mathbb E\prod_i(V_i-1)\le-\frac{9}{64\gamma}\prod_i c_i.
```

This argument uses the exact integer moment identities together with the earlier concentration result. The [continuous example](CONTINUUM.md) tests the earlier scaling estimates. It provides no law for these random Fourier energies, and the present obstruction does not on its own exclude that spatial profile. The calculations here were checked by the author with the linked finite tests. No independent review or Lean verification.
