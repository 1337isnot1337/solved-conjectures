# Reverse collision bounds for a constant quadratic rule

**Partial result toward Erdős #713.** For the [mixed quadrilateral chain](mixed-side-counterexample.md), a constant nonzero quadratic coefficient in the singleton edge rule gives a bound on the mixed degree moment. The bound allows arbitrary point and line sets and arbitrary cross-edge deletions. When the paired points are a union of vertical fibers over prime fields, this and the earlier forward count show that the sharp coefficient across all symmetric degree-two singleton rules is $L=0.5180287852\ldots$ at arbitrary deletion rates.

## Unique center and reverse collision count

Work over a field of odd order $Q$. With singleton lines $y=mx+c$, consider the symmetric rule

```math
 c+c'=Cmm'+h(m)+h(m'),\qquad h(m)=D m^2+E m+F/2,\qquad D\ne0.
```

The actual singleton edges are any subset of those satisfying the rule. As before, choose a set $X$ of points, double each into a nonadjacent pair, and choose a set $B$ of lines as singletons. The cross edges are any subset of the physical incidences between the doubled points and the lines. Require the [paired condition](paired-vertices.md).

If $C=0$, the singleton common-neighbor relation is supported on pairs of lines with equal shifted intercept $c-h(m)$. Indeed subtracting the two equations for a common neighbor makes the shifted intercepts equal. There are at most $O(Q^3)$ such pairs, since for each shifted intercept there are at most $Q$ lines. Each pair has at most one actual singleton common neighbor. It follows that the sum of squared singleton degrees is $O(Q^3)$, and the sum of those degrees is $O(Q^{5/2})$ by Cauchy–Schwarz. Thus the limiting singleton degree cap of the [pencil theorem](singleton-pencil-bound.md#degree-bounds) holds in this case.

Now assume $C\ne0$. Two distinct lines through $(x,y)$ have distinct slopes $m,m'$. There is exactly one possible singleton common neighbor in the entire plane, with slope $t$ satisfying

```math
 C t=-x-E-D(m+m').
```

Its intercept is then fixed by the edge rule. Conversely, given $(x,y)$, a line through it, and any one of that line's $Q$ possible singleton neighbors, there is at most one partner slope $m'$ given by this equation. Allow loops in the set of possible neighbors for this count and treat them as deleted in the simple graph.

For a physical paired vertex $v$, write $T_v$ for its retained singleton neighbors. Each unordered pair in $T_v$ requires that at least one of its two singleton edges to the possible center be absent, since otherwise $v$ and that center would have two singleton common neighbors. An absent center outside $B$ counts as both singleton edges absent. For fixed $v$, an oriented choice of a line in $T_v$ and an absent edge to its possible center accounts for at most one pair. Thus

```math
 \sum_{v\in\mathcal A}\binom{|T_v|}{2}
 \le\sum_{\ell\in B} d_{\mathcal A}(\ell)(Q-d_B(\ell)),
```

where $\mathcal A$ is the set of physical paired vertices, $d_B$ is the actual singleton degree, and $d_{\mathcal A}$ is the retained degree into $\mathcal A$.

Take the [masked degree limits](masked-affine-cross-moments.md#setup-and-limiting-variables) with $a=\lim |X|/Q^2$, $b=\lim |B|/Q^2$, and both positive. Use $X_1,Y_1$ for the retained cross fractions, $U$ for the singleton degree divided by $Q$, $d$ for the cross deletion fraction, and $\tau=1-d$. Since each side has $O(Q^3)$ available cross edges, replacing the left binomial coefficients by half squares introduces only a lower-order error. Divide by $2abQ^4$ and pass to the limit. The conclusion is

```math
 \mathbb E[U Y_1]\le H:=\tau-\frac b2\mathbb E X_1^2.
```

In particular the cap tracks the concentrated cross deletions through the second moment of $X_1$. It applies without assuming that $X$ is a union of vertical fibers.

## Upper bounds for the combined objective

Let $s=2a+b$, $r=b/s$, and $p=1-r$. Define $Z=\mathbb E X_1^2=1-2d+d\xi$ and $W=\mathbb E Y_1^2=1-2d+d\eta$ using the existing allocation parameters. The cross variances are $\sigma_X^2=d(\xi-d)$ and $\sigma_Y^2=d(\eta-d)$. The paired moments give $\mathbb E V^2/s\le p(1-bW)$, $\mathbb E U^2/s\le r(1-aZ)$, and $\mathbb E[V X_1]+\mathbb E[U Y_1]\le1$.

Use any two nonnegative weights $\mu,\nu$. Subtract $\mu$ times the mixed moment and $\nu$ times the reverse moment from the weighted internal degrees, and apply Cauchy–Schwarz to what remains. Explicitly, the two expectations after subtraction are $\mathbb E[(p-\mu X_1)V]/\sqrt s$ and $\mathbb E[(r-(\mu+\nu)Y_1)U]/\sqrt s$. Adding back the capped moments and including the cross term gives

```math
 \frac12\left[
 \frac{\mu+\nu H}{\sqrt s}
 +\sqrt{p(1-bW)\big((p-\mu\tau)^2+\mu^2\sigma_X^2\big)}
 +\sqrt{r(1-aZ)\big((r-(\mu+\nu)\tau)^2+(\mu+\nu)^2\sigma_Y^2\big)}
 +2pr\sqrt s\,\tau\right]
```

as an upper bound for the leading edge coefficient.

Over prime fields with $X$ a union of vertical fibers, also use the [forward collision bound](quadratic-singleton-collision-bound.md#the-collision-bound) with supporting point $w_0=1/2$. Here $\kappa=a(2-a)$, so the constraint on $u=\mathbb E U$ becomes

```math
 (2-a)(u-1/2)^2+(1-2d)(u-1/2)+a/4-d-\frac{d(\eta-d)}{2-a}\le0.
```

The discriminant is $(1-a)^2+4d(1-a+\eta)$. Taking the upper root gives the additional mean cap

```math
 u\le\frac12+\frac{2d-1+\sqrt{(1-a)^2+4d(1-a+\eta)}}{2(2-a)}.
```

## Certified sharp bound in the vertical-fiber model

If either part has vanishing density, the internal quadrilateral bounds give an edge coefficient at most $1/2$, and the cross coefficient tends to zero. When $a+b\le1$, the [general masked affine theorem](affine-cross-sharpness.md#extension-to-other-cross-supports) gives the bound $L$. The [pencil optimization](singleton-pencil-bound.md#degree-bounds) handles $r\le11/29$ or $s\tau^2\le31/40$ without any extra bound on the singleton rule.

The remaining region satisfies

```math
 11/29\le r\le1,\qquad
 2/(1+r)\le s\le 1/r,\qquad
 0\le d\le46/100,\qquad s(1-d)^2\ge31/40,
```

as well as $d\le\xi,\eta\le1$ and $\xi+\eta\le1+d$. Here the lower bound on $s$ is equivalent to $a+b\ge1$, and the upper bound comes from $b\le1$. In this region use four upper bounds. Two take the individual degree caps, one using the singleton second moment and one using the forward mean cap above. The other two use the displayed bound in $\mu,\nu$ with $\mu=1/4$ and $\nu$ equal to zero or $3/20$.

The [exact interval checker](verify-affine-cross-sharpness.cpp) verifies that at every point in this region at least one bound is strictly below $259/500\lt L$. It uses the same dyadic interval arithmetic and mean-value enclosures as in the [masked affine proof](affine-cross-sharpness.md#verification). The constant quadratic check visits 155,477 closed boxes.

The case $C=0$ follows from the zero singleton mean bound above. The [varying quadratic case](quadratic-common-neighbor-supports.md) and [affine case](singleton-pencil-bound.md) have already been bounded at arbitrary deletion rates. Together these results give $L$ as an upper bound for every symmetric $P(m,m')$ of degree at most two in each variable in the prime-field vertical-fiber model. The [partial duplication construction](affine-bilinear-templates.md#attainment-and-remaining-gap) is an affine rule and does attain this coefficient in the vertical-fiber model. The constant nonzero quadratic rule without the fiber hypothesis and the full conjecture remain open.
