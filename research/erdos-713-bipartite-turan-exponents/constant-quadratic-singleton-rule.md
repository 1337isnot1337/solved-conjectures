# Reverse collision bounds for a constant quadratic rule

**Partial result toward Erdős #713.** For the [mixed quadrilateral chain](mixed-side-counterexample.md), the sharp coefficient across all symmetric singleton rules of degree at most two in each variable is $L=0.5180287852\ldots$. This holds over odd finite fields, with arbitrary dense paired point sets and singleton line sets, and arbitrary cross-edge deletions. Only the available cross incidences and the singleton rule are restricted.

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

## How many possible centers lie in the singleton set

Still assume $C\ne0$. Let $K_0$ be the adjacency matrix on all $Q^2$ lines for the singleton rule, including loops. Each row contains one entry for every target slope. Rows of distinct slopes have codegree one, by subtracting the edge equations. Distinct rows of the same slope have codegree zero. It follows that $K_0 K_0^{\mathsf T}=Q I+J-\bigoplus_{m\in\mathbb F_Q}J_Q$, where $J$ denotes an all-one matrix of the indicated size. In particular $K_0-J/Q$ has norm at most $\sqrt Q$. Thus the vector of numbers of available singleton neighbors in $B$ differs from the constant $|B|/Q$ by $O(Q^{3/2})$ in Euclidean norm.

For each point $(x,y)$, a possible singleton center $(t,c)$ can be reached by a length-two path through a line of its pencil precisely when

```math
 (x+E+Ct)^2+4D(y+c-h(t)-F/2)
```

is a square, including zero. Indeed the intermediate slope $m$ solves $D m^2+(x+E+Ct)m+h(t)+F/2-c-y=0$. There are at most two such slopes. For a set $B'$ of centers, the number reachable from a point differs from $|B'|/2$ by a function whose absolute values sum to $O(Q^{7/2})$ over the entire point plane. To see this, fix $x$ and the center slope $t$. As a function of $(y,c)$, the discriminant is a nonconstant affine function of $y+c$. The [Gauss sum estimate](quadratic-common-neighbor-supports.md#pairs-that-can-have-a-singleton-common-neighbor) bounds the Euclidean norm over $y$ of the corresponding quadratic-character convolution by $\sqrt{Q |B'_t|}$, where $B'_t$ is the intercept set for slope $t$. The zero-discriminant contribution has norm at most $\sqrt{|B'_t|}$. Summing those norms over $t$ gives $O(Q^2)$ for each fixed $x$. Cauchy–Schwarz on the $y$ coordinate and summation over $x$ give the asserted absolute-error bound. It applies to $B'=B$ and to its complement in the plane.

Fix a physical paired vertex $v$ and put $k=|T_v|$. The number of actual paths from $v$ through a singleton to a singleton center is $\sum_{\ell\in T_v}d_B(\ell)$. By the paired condition each center contributes at most one actual path. The count is at most the number of reachable centers in $B$. It is also at most the sum, over $\ell\in T_v$, of their available degrees into $B$. This second bound can be reduced by the number of pairs in $T_v$ with a possible center in $B$, since available centers have multiplicity at most two. Every pair in $T_v$ has a unique possible center. Pairs whose center lies outside $B$ are at most the number of reachable centers outside $B$, again by multiplicity at most two.

These bounds and the reverse count give four simultaneous caps for the path count from $v$, up to errors whose sum over $v$ is $o(Q^4)$:

```math
 bQ^2/2,\qquad
 kQ-\binom{k}{2},\qquad
 bkQ-\binom{k}{2}+(1-b)Q^2/2,\qquad
 bkQ.
```

For the two caps using the available degree into $B$, the total approximation error is $O(Q^{7/2})$ by multiplying the absolute degree errors by retained cross degrees, which are at most $2Q$ at each line. Dividing the caps by $bQ^2$, summing their pointwise minimum over the physical paired vertices, and passing to the limit gives

```math
 \mathbb E[U Y_1]\le
 \mathbb E\min\left\{\frac12, X_1-\frac b2X_1^2,+ bX_1-\frac b2X_1^2+\frac{1-b}{2b},\ bX_1\right\}.
```

For an upper optimization with finitely many moments, take the minimum of the four individual expectations. Two additional upper bounds follow from taking the minimum before averaging. First,

```math
 \min(1/2,bX_1)
 \le\frac12-b(1-X_1)(1/(2b)-X_1).
```

This holds since the product on the right of the subtraction is at most the positive part of $1/(2b)-X_1$. Its expectation gives the cap $1/2-d(b\xi-b+1/2)$. Second, put $T=1-X_1$ and $h_0=(1-b)/b$. The minimum of $1/2$ and the third term in the four-term bound is $`1/2-(b/2)(T^2-h_0^2)_+`$, where the subscript denotes the positive part. Since $b(T+h_0)\ge T$ on $0\le T\le1$, one has $`b(T^2-h_0^2)_+\ge T(T-h_0)`$. This gives the cap $1/2-(d/2)(\xi-h_0)$.

## An upper cap from points with many retained lines

Write $u=\mathbb E U$. Before deletions, the sum of the actual singleton degrees over all available cross neighbors of a physical paired vertex is $buQ^2+o(Q^2)$ in average absolute error per vertex. This follows by applying the [affine incidence norm bound](masked-affine-cross-moments.md#one-variance-budget-for-both-endpoints) to the vector of actual singleton degrees. Its Euclidean norm is at most $Q^2$. The residual after subtracting the constant therefore has Euclidean norm $O(Q^{5/2})$ and total absolute error $O(Q^{7/2})$.

Each removed cross edge costs at most $bQ$ in this sum, plus the absolute error in the available singleton degree of its line. The total contribution of those errors is $O(Q^{7/2})$ by the same degree estimate for $K_0$ as above. Thus at the limiting scale the actual path count from a physical paired vertex, divided by $bQ^2$, is bounded below by $u-b(1-X_1)$. Since it is also bounded above by $1/2$ with vanishing mean absolute error, the limiting distribution satisfies

```math
 u\le 1/2+b(1-X_1)\qquad\text{almost surely}.
```

Multiply by $X_1$ and take expectations. For $\tau>0$ this gives the singleton mean cap

```math
 u\le 1/2 + b\frac{\tau-\mathbb E X_1^2}{\tau}
       =1/2 + \frac{bd(1-\xi)}{1-d}.
```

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

## Certified sharp bound for arbitrary point sets

If either part has vanishing density, the internal quadrilateral bounds give an edge coefficient at most $1/2$, and the cross coefficient tends to zero. When $a+b\le1$, the [general masked affine theorem](affine-cross-sharpness.md#extension-to-other-cross-supports) gives the bound $L$. The [pencil optimization](singleton-pencil-bound.md#degree-bounds) handles $r\le11/29$ or $s\tau^2\le31/40$ without any extra bound on the singleton rule.

The remaining region satisfies

```math
 11/29\le r\le1,\qquad
 2/(1+r)\le s\le 1/r,\qquad
 0\le d\le46/100,\qquad s(1-d)^2\ge31/40,
```

as well as $d\le\xi,\eta\le1$ and $\xi+\eta\le1+d$. Here the lower bound on $s$ is equivalent to $a+b\ge1$, and the upper bound comes from $b\le1$. In this region use the [two original moment bounds](affine-cross-sharpness.md#bounds-used-in-the-certificate), the separate degree bound with the new mean cap from highly retained rows, and the displayed bound in $\mu,\nu$. For the last bound the checker takes the following pairs, listed as $40(\mu,\nu)$.

```math
 (10,4),\ (9,5),\ (11,3),\ (8,6),\ (12,2),\ (0,16),\ (14,0),\ (10,2),\ (10,0).
```

For the mixed singleton cap $H$, the checker tries the constant $1/2$, the original reverse cap, the expectation of the exterior-center cap, and the two caps from taking a pointwise minimum before averaging. It selects one cap per box by its upper endpoint. Each cap is valid over the entire mathematical domain, so the choice affects only the running time. All five caps allow arbitrary paired point sets.

The [exact interval checker](verify-affine-cross-sharpness.cpp) verifies that at every point in this region at least one bound, or a convex combination of bounds, is strictly below $259/500\lt L$. It uses the same dyadic interval arithmetic and mean-value enclosures as in the [masked affine proof](affine-cross-sharpness.md#verification). The constant quadratic check visits 3,057,540 closed boxes.

The case $C=0$ follows from the zero singleton mean bound above. The [varying quadratic case](quadratic-common-neighbor-supports.md) and [affine case](singleton-pencil-bound.md) are bounded at arbitrary deletion rates with arbitrary point sets. The [partial duplication construction](affine-bilinear-templates.md#attainment-and-remaining-gap) attains $L$ using an affine singleton rule. This leaves the unrestricted mixed-chain limit undetermined. See the [later counterexamples to the general conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-713-bipartite-turan-exponents/README.md).
