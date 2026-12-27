# A sixth-root bound for products of Euclidean nets

Research for https://github.com/1337isnot1337/solved-conjectures/issues/3040.
This is a **partial result** for the Euclidean problem at https://arxiv.org/pdf/2112.11523v5#page=11.

**Theorem.** For positive integers $`d_1,\ldots,d_m`$ let $`K_i\subseteq\mathbb R^{d_i}`$ be closed convex and $`A_i\subseteq K_i`$ nonempty and $`r_i`$-separated, with $`r_i>0`$. Assume every point of $`K_i`$ lies within $`\Lambda r_i`$ of $`A_i`$, where $`\Lambda\ge1`$. Use the Euclidean product metric, and put

```math
 A=\prod_i A_i,\qquad d=\sum_i d_i,\qquad k=\max_i d_i.
```

For every Banach space $`Y`$ there is a linear extension operator for Lipschitz maps $`A\to Y`$ to all of $`\mathbb R^d`$ with loss at most

```math
 C\Lambda (kd)^{1/6}. \qquad (1)
```

The constant $`C`$ is absolute. The ratios between the $`r_i`$ are unrestricted.

For example, consider a rectangular grid with a different spacing in every coordinate. The bound is $`C d^{1/6}`$, independently of the spacings, even for a mixture of finite, one-sided and two-sided grids. One can also vary the gaps within a coordinate by any fixed factor. The class includes $`\mathbb Z^d`$, whose sixth-root order was already obtained by Braverman and Naor as reported at https://arxiv.org/pdf/2112.11523v5#page=141. Thus (1) has the correct exponent in the worst case for fixed $`k`$ and $`\Lambda`$. We give the argument here without relying on the forthcoming manuscript for the upper bound.

For one factor, (1) gives a third root, and the fourth-root bound of Y. Ma, https://doi.org/10.5281/zenodo.24771428, is better. The use of (1) is for products. With very different spacings the whole product need not be a net with a bounded ratio of covering distance to separation.

## Rounding in one factor

Suppress the index and use $`n`$ for the factor dimension and $`r`$ for its separation. Let $`P`$ be metric projection onto $`K`$, let $`q`$ choose a nearest point in the factor set and let $`V`$ be uniform on the ball of radius $`r/8`$ about zero. The separated set is closed and countable, so an enumeration suffices to make $`q`$ Borel. For an input $`z`$ use the law of

```math
 R(z)=q(P(z+V)).
```

For every anchor $`a`$ in this factor one has, pointwise in the random displacement,

```math
 |R(z)-a|\le C\Lambda |z-a|. \qquad (2)
```

Indeed $`|z-a|\le r/4`$ forces $`|P(z+V)-a|\le3r/8`$, so the output equals $`a`$. Outside that range use $`|R(z)-a|\le\Lambda r+r/8+|z-a|`$.

For $`z,z'`$ there is a coupling of the two output laws with

```math
 \mathbb E|R(z)-R(z')|^2\le
 C\Lambda^2\left(|z-z'|^2+\sqrt n\,r|z-z'|\right). \qquad (3)
```

To see this, couple the two uniform balls by matching their common volume identically and pairing the remaining masses arbitrarily. The probability of different inputs to $`P`$ is at most $`C\sqrt n |z-z'|/r`$. In fact, by slicing parallel to the translation, the volume lost is bounded by $`|z-z'|`$ times the largest perpendicular section. The section-to-volume ratio is at most $`C\sqrt n/r`$, as is seen by integrating over the central slab of half-width $`r/(16\sqrt n)`$ where the section has at least a constant fraction of its maximum area. The interval case is immediate. On a mismatch, nonexpansiveness of $`P`$ and the covering assumption give an output distance at most $`|z-z'|+r/4+2\Lambda r`$. Square this bound and apply the mismatch probability to the term of order $`\Lambda^2 r^2`$. This proves (3).

## Which coordinates can move

For each factor choose a smooth map $`b_i`$ equal to $`a`$ on every ball of radius $`r_i/8`$ about an anchor $`a`$, and equal to the identity outside the balls of radius $`r_i/4`$. Inside the latter balls use

```math
 b_i(x_i)=a+\chi(|x_i-a|/r_i)(x_i-a),
```

where a fixed smooth function $`\chi`$ vanishes up to $`1/8`$, is one from $`1/4`$ onward and lies in $`[0,1]`$. The balls are disjoint, so these maps have uniformly bounded derivative. Put $`b=(b_i)_i`$. This map fixes $`A`$ and has an absolute Lipschitz bound.

For a given $`x`$ write $`\delta_i`$ for the distance of $`x_i`$ to $`A_i`$ and $`\delta=\mathop{\mathrm{dist}}(x,A)=(\sum_i\delta_i^2)^{1/2}`$. Every vector in the range of $`Db(x)`$ is supported in

```math
 I=I(x)=\{i:\delta_i\ge r_i/8\},\qquad
 \left(\sum_{i\in I}d_i r_i^2\right)^{1/2}\le 8\sqrt k\,\delta . \qquad (4)
```

This is the only place where a bound on the number or size of the moving factors is needed.

## Smoothing and the trace

Take 1-Lipschitz data $`f:A\to Y`$. With independent rounding in each factor define

```math
 g(z)=\mathbb E f((R_i(z_i))_i),\qquad
 F_s(x)=\mathbb E g(b(x)+sG),
```

where $`G`$ is a standard Gaussian in $`\mathbb R^d`$. The functions in the averages have separable range and at most linear growth by (2). If $`a`$ is a nearest anchor to $`x`$, (2) and the Lipschitz bound on $`b`$ show

```math
 \|F_s(x)-f(a)\|\le C\Lambda(\delta+s\sqrt d). \qquad (5)
```

When $`z-z'`$ is supported in $`I(x)`$, use independent couplings from (3), identical samples outside $`I(x)`$, and Cauchy–Schwarz with (4). This gives the bound

```math
 \|g(z)-g(z')\|^2
 \le C\Lambda^2\left(|z-z'|^2+\sqrt k\,\delta |z-z'|\right). \qquad (6)
```

The points $`z,z'`$ need not be close to $`x`$. Only the support of their difference matters.

Let $`v`$ be a unit vector and $`w=Db(x)v`$. The derivative in this direction vanishes when $`w=0`$. Otherwise put $`e=w/|w|`$ and $`T=\langle e,G\rangle`$. Differentiation of the Gaussian kernel and reflection give

```math
 D_v F_s(x)=\frac{|w|}{2s}\mathbb E\big[T\big(
       g(b(x)+sG)-g(b(x)+sG-2sTe)\big)\big].
```

Linear growth justifies the differentiation. Apply (6) since $`e`$ is supported in $`I(x)`$. Using the second and absolute three-halves moments of the standard normal and the absolute derivative bound on $`b`$ gives

```math
 \|D_v F_s(x)\|\le
 C\Lambda\left(1+k^{1/4}\sqrt{\delta/s}\right). \qquad (7)
```

For $`x\notin A`$ let $`u`$ be a power of two with $`u\le\delta\le2u`$. Put

```math
 L=(kd)^{1/6},\qquad s=Lu/\sqrt d,\qquad \theta=\delta/u-1,
 \qquad F(x)=(1-\theta)F_s(x)+\theta F_{2s}(x).
```

Set $`F=f`$ on $`A`$. The two layer definitions agree at a dyadic endpoint. On the layer the right side of (7) is $`O(\Lambda L)`$ at both scales, since $`k^{1/4}d^{1/4}/\sqrt L=L`$. The difference between the fixed-scale maps at the same point is at most $`C\Lambda Lu`$ by (5). The coefficient $`\theta`$ has Lipschitz constant at most $`1/u`$ on the layer.

These bounds give local Lipschitz constant $`C\Lambda L`$ off $`A`$. More explicitly, take a small ball on which the distance to $`A`$ varies by a factor less than two. For two points of a common layer the derivative estimate still holds along the chord, up to an absolute factor since $`\delta\le 4u`$ there. For points on opposite sides of a dyadic endpoint split their chord at any contact with that distance level. Estimate (5) gives continuity at $`A`$. A compact segment disjoint from $`A`$ inherits the local bound, and a segment meeting $`A`$ can be split at the first and last contacts using the trace between them. This proves (1). All choices and kernels are independent of $`f`$.

OpenAI Codex developed this argument for Cinna Davis. On 27 December 2026 a separate Codex session checked the written proof of (1)–(7), the interpolation and the scope at SHA256 `e85e241efaf8d570c2776afc798770152c8246769d4f86e285f726cbd288b0b6`. The statement now specifies positive factor dimensions explicitly. The review did not check novelty or reprove the cited lower bound. There is no formal verification.
