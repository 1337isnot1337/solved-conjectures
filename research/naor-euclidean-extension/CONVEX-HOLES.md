# Gaussian proximity and Lipschitz extension across convex holes

Research for https://github.com/1337isnot1337/solved-conjectures/issues/3040.
The target is the Euclidean part of Question 16 at https://arxiv.org/pdf/2112.11523v5#page=11.
This is a **partial upper bound**. The unrestricted problem remains open.

Let $`K\subseteq\mathbb R^d`$ be closed and convex, with $`d\ge1`$, and let

```math
 B=K\setminus\bigcup_i U_i,
```

where the $`U_i`$ are pairwise disjoint convex sets contained in $`K`$ and open in the ambient Euclidean space. Assume $`B`$ is nonempty. There are no restrictions on the number, sizes or aspect ratios of the holes.

**Theorem.** Every 1-Lipschitz map from $`B`$ to any Banach space extends to all of $`\mathbb R^d`$ with Lipschitz constant at most $`C d^{1/4}`$. The same bound holds on every $`r`$-net in $`B`$, meaning an $`r`$-separated subset that covers $`B`$ to distance $`r`$. More generally if the covering distance is $`h`$ and the separation is $`r\gt 0`$, the bound is $`C d^{1/4}\sqrt{\max(1,h/r)}`$. All extension operators here can be taken linear in the data, and $`C`$ is universal.

Examples include the boundary of a convex body, the union of the walls of a convex tiling and nets in either of these sets. For the assertion including nets, the exponent is sharp in the worst case already with $`K=\mathbb R^d`$ and no holes, by the net lower bound reported at https://arxiv.org/pdf/2112.11523v5#page=141.

We use Gaussian smoothing and a separated-point correction as in Y. Ma, Theorems 1 and 2 at https://doi.org/10.5281/zenodo.24771428. The changes are a mean-square distance bound at the anchors, interpolation across smoothing scales and a conditional one-dimensional estimate for the holes. In particular, a uniform bound on the distance of all points of $`K`$ to the data need not hold.

## A criterion for general closed sets

For this section allow any nonempty closed $`B\subseteq K`$. Write $`P`$ for nearest-point projection onto $`K`$, which is 1-Lipschitz, and $`G`$ for a standard Gaussian vector in $`\mathbb R^d`$. Take either $`A=B`$ with $`r=h=0`$, or a nonempty $`r`$-separated subset $`A\subseteq B`$ with $`r\gt 0`$ and $`\sup_{b\in B}\mathop{\mathrm{dist}}(b,A)\le h`$. Set

```math
 \alpha=\sup_{a\in A,\ s>0}
 \frac{\big(\mathbb E\mathop{\mathrm{dist}}(P(a+sG),B)^2\big)^{1/2}}{s},
 \qquad
 m=\begin{cases}
 1 & r=0,
 \\ \max(1,h/r) & r>0,
 \end{cases}
 \qquad L=d^{1/4}\sqrt m.
```

The extension bound for $`A`$ is

```math
 C(L+\alpha). \qquad (1)
```

Always $`\alpha\le\sqrt d`$ by using $`a`$ as competitor. To prove (1), fix a Borel nearest-point selection $`q`$ onto $`A`$. Such a selection exists since $`A`$ is closed in Euclidean space. For example, take the first closed unit grid cube meeting the compact set of minimizers in a fixed enumeration, then the first dyadic child meeting it, and continue. Each test is Borel by comparison of distances to $`A`$ and to its intersection with the closed cube. Use the limit of the cube centers.

For 1-Lipschitz $`f:A\to Y`$ with $`Y`$ a Banach space put

```math
 g=f\circ q\circ P,\qquad
 F_s(x)=\mathbb E g(x+sG),\qquad
 \delta(x)=\mathop{\mathrm{dist}}(x,A).
```

The range of $`g`$ is separable and its growth is at most linear, so the Bochner integrals and differentiation of the Gaussian kernel are justified. For $`a\in A`$ nearest to $`x`$,

```math
 \|F_s(x)-f(a)\|\le 2\delta(x)+2s\sqrt d. \qquad (2)
```

Indeed $`|q(Pz)-a|\le 2|Pz-a|\le 2|z-a|`$. We also have

```math
 \big(\mathbb E\mathop{\mathrm{dist}}(P(x+sG),A)^2\big)^{1/2}
 \le\delta(x)+\alpha s+h \qquad (3)
```

by comparison to $`P(a+sG)`$ and the covering assumption.

For a unit vector $`v`$ put $`T=\langle v,G\rangle`$ and $`G'=G-2Tv`$. Differentiation and reflection give

```math
 D_v F_s(x)=\frac1{2s}\mathbb E\big[T(g(x+sG)-g(x+sG'))\big].
```

The norm of the difference in parentheses is at most $`2s|T|`$ plus the distances of the two projected points to $`A`$. By Cauchy–Schwarz, (3) and $`\mathbb E T^2=1`$,

```math
 \|D_v F_s(x)\|\le 1+\alpha+\frac{\delta(x)+h}{s}. \qquad (4)
```

### Interpolating the scales

Write $`\rho(x)=\max(r,\delta(x))`$. Where $`\rho(x)>0`$, choose a dyadic $`u=2^j`$ with $`u\le\rho(x)\le 2u`$, and set

```math
 s=\frac{Lu}{\sqrt d},\qquad
 \theta=\frac{\rho(x)-u}{u},\qquad
 F(x)=(1-\theta)F_s(x)+\theta F_{2s}(x).
```

The formulas agree at shared endpoints. At $`\rho=0`$ set $`F=f`$. On each layer (4) bounds both fixed-scale derivatives by $`1+\alpha+4L`$ since $`\delta(x)+h\le 4mu`$ and $`L^2=m\sqrt d`$. Also (2) gives

```math
 \|F_s(x)-F_{2s}(x)\|\le 4\delta(x)+6s\sqrt d\le 14Lu.
```

As $`\theta`$ has Lipschitz constant at most $`1/u`$ on this layer, the local Lipschitz bound is $`C(L+\alpha)`$. To see this also at layer boundaries, take a small ball on which $`\rho`$ varies by a factor less than two, so at most two adjacent layers occur. For two points in the same layer the fixed-scale derivative bound along their chord holds with $`4L`$ replaced by $`8L`$, since $`\rho\le 4u`$ throughout the ball. For different layers split the chord at any point where $`\rho`$ is the common dyadic endpoint and apply the two same-layer estimates.

For $`r=0`$, (2) shows continuity up to $`A`$ with the prescribed trace. On every segment avoiding $`A`$ the local bound gives the same global bound by compactness. When a segment meets $`A`$, use the first and last points of contact, continuity and the 1-Lipschitz trace between the contacts. This proves (1) in the exact case.

For $`r>0`$ the local bound holds everywhere, and $`\|F(a)-f(a)\|\le4Lr`$ at every $`a\in A`$ by (2). Add to $`F`$ the function

```math
 \sum_{a\in A}\left(1-\frac{2|x-a|}{r}\right)_+
                  (f(a)-F(a)).
```

There is at most one nonzero summand at each point. Each has Lipschitz constant at most $`8L`$. For points in distinct supporting open balls the distances to the respective complements sum to at most the distance between the points, giving the same bound for the sum. This proves (1). None of the geometric choices depends on $`f`$.

## The holes

For the set in the theorem we claim the stronger estimate

```math
 \Pr\big(\mathop{\mathrm{dist}}(P(a+sG),B)>st\big)
 \le \Pr(|Z|>t),\qquad t\ge 0,\ a\in B,\ s>0, \qquad (5)
```

where $`Z`$ is a standard real normal variable. In particular $`\alpha\le 1`$.

Points outside $`K`$ project to its boundary, which is contained in $`B`$. The remaining positive distances come from the disjoint holes. There are at most countably many nonempty ones. For a single such hole $`U`$ choose a separating unit vector $`e`$ so that $`\langle z-a,e\rangle>0`$ on $`U`$. Write $`G=W+Te`$, with $`T`$ standard normal independent of $`W\in e^\perp`$. For fixed $`W`$, the values of $`T`$ placing $`a+sG`$ in $`U`$ form an empty set or an open interval $`(\ell,b)`$ with $`0\le\ell\lt b\le\infty`$. Its lower endpoint gives a point of $`B`$, since $`K`$ is closed and no other open hole can contain a boundary point of $`U`$. The distance to $`B`$ inside this slice is therefore at most $`s(T-\ell)`$.

Conditional on $`\ell\lt T\lt b`$ the density of $`T-\ell`$ on the positive half-line is proportional to

```math
 e^{-y^2/2}e^{-\ell y}\mathbf 1_{\{y\lt b-\ell\}}.
```

This is a half-normal density reweighted by a decreasing function, so the conditional upper tail is bounded by the half-normal tail. Indeed the covariance of a decreasing weight and an increasing tail indicator is nonpositive, by using two independent copies. Integrate over $`W`$ to obtain the tail bound multiplied by the probability of landing in $`U`$. Sum over the disjoint holes to get (5). Applying (1) proves the theorem.

## Other consequences

For a product of $`k`$ closed sets of the type in the theorem in orthogonal factors, take $`K`$ to be the product of their convex ambient sets. Projection acts coordinatewise and squared distances add, so $`\alpha\le\sqrt{k}`$. For a closed union of affine subspaces of codimension at most $`k`$ in $`\mathbb R^d`$, use $`K=\mathbb R^d`$ and compare with a subspace containing the anchor to get the same bound. Both classes and their nets thus admit the fourth-root bound when $`k\le\sqrt d`$.

The criterion alone gives no uniform improvement for arbitrary closed sets. For example, for a finite $`B`$ with $`K=\mathbb R^d`$, letting $`s`$ tend to infinity gives $`\alpha=\sqrt d`$. The hypotheses of the theorem concern the geometry of the set supporting the data or of a set that the data cover.

OpenAI Codex developed this argument for Cinna Davis. On 27 December 2026 an independent Codex session checked (1)–(5), the examples and the stated scope at SHA256 `eec1c72486884d5665def63aa051b941f69711da1c6ca5ca99f1711f9492176a`. The only subsequent clarification to the argument specifies ambient openness. The review covered the written upper bound. It did not check priority or reprove the cited net lower bound. There is no formal verification.
