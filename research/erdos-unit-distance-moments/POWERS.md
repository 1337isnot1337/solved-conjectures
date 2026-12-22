# Two powers determine the unit-distance maximum

[Gaussian integral](SINGULARITY.md) · [Jacobian bound](BINARY.md) · [Sources](SOURCES.md)

Write $F=F(n)$ for the largest number of unit pairs among $n\ge2$ distinct points in the plane. Let $X$ consist of $n$ independent standard Gaussian points. Use the same interaction as in Theorem 3. For each unordered pair $e=ij$ put $r_e=\|X_i-X_j\|^2$, $f_e=r_e-1$ and

```math
 K_t(X)=\prod_e\frac{\exp(-1/r_e)}{t+f_e^2},
 \qquad
 g_p=\lim_{t\downarrow0}\frac{\log\mathbb E[K_t(X)^p]}{\log(1/t)}
 \quad(p\ge1).
```

A collision sets the product to zero. The power is taken **before** the expectation. In particular $g_1=g(n)$ in Theorem 3.

**Theorem 7.** The limits exist for all real $p\ge1$ and are rational when $p$ is rational. Write $E=n+g_1-F$. There is a rational number $\lambda$ such that

```math
 g_p=pF-\lambda\qquad\text{for every real }p\ge E-\tfrac12.
```

For positive integers $j$ set $\Delta_j=g_{j+1}-g_j$. Starting at one, stop at the first $j$ satisfying

```math
 j\ge n+g_1-\Delta_j-\tfrac12.
```

Then $\Delta_j=F$. The first such index is exactly $\lceil E-1/2\rceil$. It is at most $`j_* = \max\{1,\lfloor(n-1)/2\rfloor\}`$ and is $O(A/D)$ in the notation of [Theorem 6](BINARY.md). In particular the index is sublinear. The two powers $`j_*`$ and $`j_*+1`$ always suffice, with no preliminary evaluation of $g_1$.

The intercept detects rigidity. Let $R$ be the **minimum**, over configurations attaining $F$, of the rank of the Jacobian of their unit squared lengths. Put $h=2n-3-R$. Then

```math
 \frac h4\le n-\tfrac32-\lambda\le\frac h2 .
```

In particular every maximizer is infinitesimally rigid precisely when $\lambda=n-3/2$. Otherwise the gap is at least $1/4$. The criterion uses exact exponents. These conclusions do not give the order of growth of $F$ or an efficient way to compute it.

## Restricting to compact sets

Let $m=\binom n2$, $b=2n$ and let $Q_B$ consist of the tuples in $[-B,B]^b$ with all $r_e\ge 1/B$, for $B\ge2$. Denote by $J_p(B,t)$ the integral of $\prod_e(t+f_e^2)^{-p}$ on $Q_B$ with ordinary volume measure. On each fixed $Q_B$ the omitted density and weights have positive upper and lower bounds independent of $t$.

For rational $p\ge1$ the proof of [Theorem 3](SINGULARITY.md#why-a-rational-limit-exists) gives

```math
 g_p=\sup_{B\ge2}\limsup_{t\downarrow0}
 \frac{\log J_p(B,t)}{\log(1/t)}.
 \tag{1}
```

Ignore empty or null boxes. To see the parameter changes, the integrand remains semialgebraic and the upper bound in the successive weak $L^1$ estimates becomes $(2B)^b t^{-mp}$. The two omitted tails together cost at most $C_b t^{-mp}(\exp(-pB)+\exp(-B^2/4))$. The same finite ordering of powers after testing the final weak norm against $t^{-a}$ gives a rational threshold in $a$. Below the threshold a fixed box witnesses the lower bound, and above it the test still fails at $B=t^{-\delta}$ for sufficiently small fixed $\delta>0$. The logarithmic factors and the additive $O(t)$ inside the bound in Theorem 3 give (1) and existence of the limit. The threshold is nonnegative by taking a box with nonempty interior.

For real $p$ squeeze between nearby rational powers. For $q>p$ the upper comparison costs at most $t^{-m(q-p)}$ since $K_t\le t^{-m}$. In the other direction the $L^p$ norm on a probability space is nondecreasing in $p$. This gives existence by continuity, since the rational exponents are nonnegative and have slopes in $[0,m]$. The same bounds apply to each box of positive volume with normalized volume measure, so (1) persists.

## The volume exponent

For a set $S$ of $F$ pairs put

```math
 V_{S,B}(s)=\left|\{x\in Q_B: f_e(x)^2\le s\text{ for all } e\in S\}\right|.
```

There is a rational $\lambda$ with the following properties for every $\epsilon>0$.

- For each fixed $B,S$, $V_{S,B}(s)\le s^{\lambda-\epsilon}$ for all sufficiently small positive $s$.
- Some fixed $B,S$ have $V_{S,B}(s)\ge s^{\lambda+\epsilon}$ for all sufficiently small positive $s$.

Here are details justifying the common exponent, including sets with singular points. Apply the successive weak norms of Theorem 3 to the tube indicator, calling the result $W_{S,B}(s)$. At fixed $B$ the level integration bound with lower cutoff $s^{b+1}$ gives

```math
 W_{S,B}(s)\le V_{S,B}(s)
 \le C_B(1+|\log s|)^b(W_{S,B}(s)+s^{b+1}).
```

Take the infimum of rational $a$ for which $W_{S,B}(s)>s^a$ eventually for some fixed $S,B$. The infimum is in $[0,b/2]$. Indeed a maximizer in the interior of a sufficiently large box gives a ball of radius $c\sqrt s$ in the tube, and every fixed box has bounded volume. The weak norm test is semialgebraic in $(B,s,z)$ before substituting $z=s^a$. In the finitely many sign polynomials, terms have powers $i+ja$ with coefficient polynomials in $B$. Between successive rational crossings the eventual signs are fixed for each fixed $B$, even when some coefficients vanish. Thus the infimum is rational. Taking rational tests on either side arbitrarily close to it proves the two assertions with this infimum as $\lambda$. In particular replacing $s$ by a fixed positive multiple of $s$ does not change the exponent.

On such a tube at $s=t$, every constrained factor in $J_p$ is at least $(2t)^{-p}$ and the others are bounded below. Consequently

```math
 g_p\ge pF-\lambda,\qquad
 \kappa:=F-g_1\le\lambda .
 \tag{2}
```

## What rank gives

Cover the zero set of $f_S$ in $Q_B$ by finitely many small coordinate charts. In each chart $R$ independent residuals can serve as the first $R$ coordinates $y$, with the remaining coordinates denoted by $z$. The Jacobians of the chart and inverse are bounded on smaller closed boxes. For small $s$ these charts contain the entire tube by compactness. An empty zero set gives an empty tube for small $s$. Since $|y_i|\le\sqrt s$ on the tube, $\lambda\ge R/2$.

For the opposite estimate take a maximizer of rank $R$. Work in a local slice for the rigid motions by translating its first point to zero and rotating the vector to its second point to the positive horizontal axis. These operations are smooth in a neighborhood because the points are distinct. Restoring the translation and angle yields local coordinates with bounded volume distortion. The residuals are independent of those three parameters, hence their derivative on the slice still has rank $R$. In linear coordinates on the slice use $R$ directions complementary to the kernel and $h$ directions in it. Allow displacements at most $c\sqrt s$ in the first group and $c s^{1/4}$ in the second. Taylor's estimate bounds every constrained residual by $\sqrt s$ if $c$ is small enough. A fixed small range of the three rigid motions stays inside some fixed $Q_B$. This proves

```math
 \frac R2\le\lambda\le\frac R2+\frac h4.
 \tag{3}
```

This is the asserted rigidity estimate. The infinitesimal rigid motions have dimension three even for two distinct points.

## Separating the scales

Fix $B$. Work first near a maximizer, where all residuals outside its set $S$ of $F$ contacts are bounded away from zero. Use a chart as above. Take a smaller product box in the coordinates $(y,z)$ whose closure lies in a larger one, with $y=0$ at the center of both $y$ boxes. The larger closed box maps into some fixed $Q_{B'}$. All derivatives used below are bounded there.

Let $Z_s$ be the projection to $z$ of the part of the smaller box with $\max_{e\in S} f_e^2\le s$. For each such $z$ there is a witness $y$ with all $|y_i|\le\sqrt s$. Varying it throughout $[-\sqrt s,\sqrt s]^R$ keeps all residuals in $S$ bounded by $C\sqrt s$, by the derivative bound. For small $s$ this whole cube is in the larger box. Integrating its volume gives

```math
 |Z_s|\le C s^{-R/2} V_{S,B'}(C' s).
 \tag{4}
```

Normalize the integrand of $J_p$ by multiplying it by $t^{pF}$. Its contribution where the maximum squared residual in $S$ is at most $t$ is $O(t^{\lambda-\epsilon})$. On a shell where that maximum lies in $(s/2,s]$, $s\ge t$, one residual attains the maximum. Sum over the $F$ possibilities. Each selected coordinate $y_i$ has weight $(1+y_i^2/t)^{-p}$ with integral $O_p(\sqrt t)$. If the largest residual is one of these coordinates, that coordinate instead has integral bounded by

```math
 \int_{|v|\ge\sqrt{s/2}}(1+v^2/t)^{-p}\,dv
 \le C_p\sqrt t\,(t/s)^{p-1/2}.
```

If the largest residual is unselected, its weight costs at most $(2t/s)^p$. All other unselected weights are at most one. Using (4) we bound the normalized shell contribution by

```math
 C_p(t/s)^{R/2+p-1/2} V_{S,B'}(C's).
 \tag{5}
```

As soon as $R/2+p-1/2\ge\lambda$, this is $O(t^{\lambda-\epsilon})$. Dyadic shells $s=2t,4t,\ldots$ up to a sufficiently small fixed cutoff cost only a logarithm. One may shrink the initial neighborhoods of the maximizers so their maximum squared residual is below half that cutoff. A finite subcover suffices.

On the compact remainder at most $F-1$ residuals can simultaneously be small, with a uniform cutoff by compactness. Thus the unpowered integrand is at most $C_B t^{-(F-1)}$. Keep one copy for integration and use this estimate on the remaining power $p-1$. By (1) the normalized contribution is

```math
 O_{B,p,\epsilon}\big(t^{\kappa+p-1-\epsilon}\big).
```

Combining this bound with (1), (2) and (5) proves $g_p=pF-\lambda$ whenever

```math
 p\ge\max\{1+\lambda-\kappa,\ \tfrac12+\lambda-R/2\}.
 \tag{6}
```

In fact $1+\lambda-\kappa\le E-1/2$ by (3). Also $\lambda-R/2\le n-3/2-\lambda\le E-3/2$ by (2) and (3). This proves the stated threshold, including equality.

## Why the stopping rule works

On each fixed $Q_B$ at most $F$ residuals can be small, with a uniform cutoff. Multiplying by one more copy of the integrand therefore increases the exponent by at most $F$, by (1). Hence $\Delta_j\le F$. The stopping inequality forces $j\ge E-1/2$. Conversely every such $j$ has $\Delta_j=F$ by the affine formula and satisfies the test. Theorem 6 bounds $E$ below by $3/2$ and above by a constant times $A/D$.

## A universal choice of powers

Consider any distinct tuple with unit graph $G$, $c$ connected components including isolated vertices, and $F-d$ edges. We have $d\ge c-1$. Translate the components one at a time so a leftmost point of the next component lies one unit horizontally to the right of a rightmost point already placed. The process preserves all original edges and adds at least $c-1$.

We claim that the squared-length rows have rank at least

```math
 r=\min\{F-d,n-c+2\}.
```

Take a spanning forest and up to two extra edges. Suppose the selected rows were dependent. Keep just the edges with nonzero coefficients in a dependence. At every incident vertex the weighted sum of outgoing edge vectors vanishes, by looking at that point's two columns. Hence each nontrivial component of the support has minimum degree two. At a degree-two vertex the two neighbours are opposite, since they are distinct points one unit from the vertex.

A connected support component has at most two independent cycles, since deleting the two extra edges leaves a forest. A component consisting of a single cycle is impossible. Every step would continue straight. In the remaining case the sum of degrees minus two per vertex is two. There is either one degree-four vertex or a pair of degree-three vertices, with all others of degree two. Follow the chains between vertices of degree above two. Each is a straight unit-step path. It cannot return to its start, and two different such paths cannot join the same endpoints since those endpoints determine all intermediate points. Neither degree pattern is possible. This proves the claim.

Around this tuple take $r$ independent residuals as coordinates. Each normalized factor $t/(t+f_e^2)$ for these coordinates has integral $O(\sqrt t)$. The other edge factors after normalization are at most one and the nonedge residuals stay bounded away from zero. Thus the neighborhood contributes $O(t^{d+r/2})$ to $t^F J_1$. Now

```math
 2d+r=\min\{F+d,n-c+2+2d\}\ge\min\{F,n+1\}.
```

Finite covering and (1) give $2\kappa\ge\min\{F,n+1\}$. Since $F\ge2n-3$ by a strip of consecutive equilateral triangles starting from one edge, this proves $\lceil E-1/2\rceil\le\max\{1,\lfloor(n-1)/2\rfloor\}$, including $n=2,3$.

The unknown growth rate in [Erdős 1085](https://www.erdosproblems.com/1085) remains in the dependence of these exponents on $n$.
