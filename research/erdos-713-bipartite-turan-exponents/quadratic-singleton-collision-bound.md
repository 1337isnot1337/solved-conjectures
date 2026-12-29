# Quadratic singleton neighborhoods and lost cross edges

**Partial result toward Erdős #713.** For the [mixed quadrilateral chain](mixed-side-counterexample.md), a quadratic rule for singleton edges forces a quantitative cross-edge loss. In particular the sharp leading coefficient for symmetric rules of degree at most two in each variable is $L=0.5180287852\ldots$ when at most $1/200$ of the available physical cross edges are missing. The general loss inequality also applies at larger deletion densities.

The later [common-neighbor count](quadratic-common-neighbor-supports.md) and [reverse collision and center-availability bounds](constant-quadratic-singleton-rule.md) extend the sharp result for symmetric degree-two rules to arbitrary point sets and deletion densities.

## The quadratic rule

Work over prime fields $\mathbb F_Q$. Write a singleton line as $(m,c)$, corresponding to the equation $y=mx+c$. Take any dense subset $B$ of the nonvertical lines. On the paired side select all points with first coordinate in a set $S\subseteq\mathbb F_Q$ and double each. Let $a=\lim |S|/Q$, $b=\lim |B|/Q^2$, and assume $a,b>0$. Keep any subset of the physical cross incidences. Let $d$ be their limiting deletion fraction.

Suppose each singleton neighborhood, apart from the neighborhoods of $o(Q^2)$ exceptional centers, is contained in a graph of a quadratic function of its neighbor slope, with nonzero quadratic coefficient. Thus for each such center $b_0$, its singleton neighbors have equations $y=mx+f_{b_0}(m)$ over a slope set $T_{b_0}$, with $f_{b_0}(m)=A_{b_0}m^2+B_{b_0}m+C_{b_0}$ and $A_{b_0}\ne0$. We require the [paired condition](paired-vertices.md). The exceptional centers can be made isolated within the singleton graph at cost $o(Q^3)$, by Cauchy–Schwarz and the singleton degree second moment. This leaves the quadratic support condition on the other centers intact.

This covers the non-affine case of a symmetric rule $c+c'=P(m,m')$ with $P$ of degree at most two in each variable, even when edges allowed by the rule are omitted. If the quadratic coefficient in $m'$ is nonzero as a polynomial in $m$, it has at most two roots. The corresponding $O(Q)$ exceptional singleton centers can be treated as above. If the coefficient is identically zero, each neighborhood lies in a pencil, and the [pencil result](singleton-pencil-bound.md) already gives the sharp coefficient with arbitrary cross deletions.

## The collision bound

Define $U$ as the degree within the singleton graph in units of $Q$, sampled at a uniform vertex of $B$, and $Y$ as the fraction of its available physical cross incidences retained. Take a subsequential limiting distribution, which exists since $0\le U,Y\le1$ after the exceptional edges are removed. Put $u=\mathbb E U$ and $\beta=(1-a)/2$. The convex function $g_a$ is zero on $[0,\beta]$, equals $(w-\beta)^2$ on $[\beta,\beta+a]$, and equals $a(2w-1)$ on $[\beta+a,1]$. Then

```math
 g_a(u)\le\mathbb E g_a(U)\le 2a\mathbb E[U(1-Y)].
```

To prove this, fix a quadratic singleton center $b_0$. Two neighbors of distinct slopes $m,m'$ intersect on the vertical fiber at $x$ precisely when

```math
 x+B_{b_0}+A_{b_0}(m+m')=0.
```

Let $w=|T_{b_0}|/Q$ for this finite graph. The selected values of $x$ correspond bijectively to an affine image $S'$ of $S$ in the sum coordinate. For a slope set $T$ and integer $j\le |T|$, Pollard's truncated-representation theorem gives

```math
 \sum_{z\in\mathbb F_Q}\min(j,r_{T+T}(z))\ge j\min(Q,2|T|-j),
```

where representations are ordered and can include equal summands. After removing the terms from outside $S'$, the right side decreases by at most $j(Q-|S'|)$. For $w$ between $\beta$ and $\beta+a$, take $j=Q(w-\beta)+O(1)$. For $w\ge\beta+a$, take $j=Q(2w-1)+O(1)$. These choices lie between zero and $|T|$, after rounding down. In the first interval the resulting lower bound is $Q^2(w-\beta)^2+O(Q)$, with $a$ here taken as the finite ratio $|S|/Q$. In the second interval it is $Q^2a(2w-1)+O(Q)$. Subtract at most $Q$ equal-summand representations and divide by two. Thus the number of unordered pairs of singleton neighbors intersecting over $S$ is at least $Q^2g_a(w)/2-O(Q)$. [Pollard](https://doi.org/10.1112/jlms/s2-8.3.460)

For each such pair, its intersection belongs to $X$. For each copy of that paired point, at least one of its two physical incidences to the pair must be missing. Otherwise it and the starting singleton center form a forbidden quadrilateral with the two lines. Charge these two omissions to the collision. A missing physical incidence from a point to a line $\ell$ can be charged at most $d_B(\ell)$ times: every charge determines a singleton center adjacent to $\ell$, and for each such center and point there is at most one partner slope by the displayed quadratic equation. Summing this charge bound gives $\sum_{\ell\in B}(2|S|-d_A(\ell))d_B(\ell)$ as an upper bound for twice the number of collisions. Divide by $bQ^4$ and pass to the limit. This gives the second inequality, and convexity gives the first.

In particular $g_a(u)\le2ad$ since $U\le1$. The weighted inequality can be combined with the [masked moment bounds](masked-affine-cross-moments.md#an-upper-optimization). For example, if $M^2=b(1-a(1-2d+d\xi))$ is the singleton second-moment cap and $\eta=\mathbb E(1-Y)^2/d$ for $d>0$, then

```math
 g_a(u)\le2a\left(ud+\sqrt{(M^2-u^2)d(\eta-d)}\right)
```

by Cauchy–Schwarz on the covariance. This tracks both the deletion rate and its concentration on high-degree singleton vertices.

The convexity loss in $g_a$ also pays for some of that covariance. For any $w_0$ strictly inside $[\beta,\beta+a]$, put

```math
 \kappa=1-\frac{\beta^2}{\min(w_0,1-w_0)^2}>0.
```

Throughout $0\le w\le1$ one has

```math
 g_a(w)\ge g_a(w_0)+2(w_0-\beta)(w-w_0)+\kappa(w-w_0)^2.
```

On the quadratic interval the remainder from the tangent is $(w-w_0)^2$. Below that interval the remainder is reduced by $(w-\beta)^2$, whose ratio to $(w-w_0)^2$ is at most $(\beta/w_0)^2$. Above the interval it is reduced by $(w-\beta-a)^2$, with ratio at most $(\beta/(1-w_0))^2$. Averaging gives an additional term $\kappa\mathop{\rm Var}U$. Use it against the covariance term in the collision bound, via $2a\sqrt{\mathop{\rm Var}U \mathop{\rm Var}(1-Y)}-\kappa\mathop{\rm Var}U\le a^2\mathop{\rm Var}(1-Y)/\kappa$. Thus every $w_0$ as above gives the necessary inequality

```math
 g_a(w_0)+2(w_0-\beta)(u-w_0)+\kappa(u-w_0)^2
 \le 2aud+\frac{a^2d(\eta-d)}{\kappa}.
```

This gives quadratic upper constraints on the mean singleton degree without introducing its variance as another unknown in the optimization.

## Consequence for small deletion rates

For $d\le1/200$, the inequality implies the pencil mean cap $u\le1-a+ad$ whenever it is needed in the leading-coefficient proof. First, $g_a(u)\ge a(2u-1)$ everywhere, so $u\le1/2+d$. This gives the pencil cap for $a\le49/100$. For $49/100\le a\le9/11$, the pencil ceiling $u_0=1-a+ad$ lies in the quadratic interval of $g_a$, and

```math
 g_a(u_0)\ge (1-a)^2/4\ge1/121\gt9/1100\ge2ad.
```

Monotonicity of $g_a$ at this positive value gives $u\le u_0$.

The affine cross-support bound already handles $a+b\lt1$. The [restricted moment bound](affine-coordinate-masks.md#optimizing-with-the-deletion-bound) handles singleton fraction at most $11/29$. On the remaining range, $a/b\le9/11$ and $b\le1$, so the preceding comparison applies. The rest of the [pencil optimization](singleton-pencil-bound.md#degree-bounds) uses the pencil hypothesis only through its cap on $u$. It therefore gives the same upper coefficient for the quadratic model with small deletions. The partial duplication construction uses an affine singleton rule and attains the coefficient for the class covering both affine and quadratic rules. The scope is limited to the stated rules. See the [later counterexamples to the general conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-713-bipartite-turan-exponents/README.md).
