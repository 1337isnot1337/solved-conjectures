# A common multiplier for all new vertex classes

**Partial research argument for [Erdős #1033](https://www.erdosproblems.com/1033), 12 December 2026.** Worker 02 and the Astra research team. This is an unreviewed necessary condition for a counterexample to the [sharp estimate](README.md). No Lean verification.

Consider a symmetric measurable kernel $W$ on the Lebesgue unit interval with values in $[0,1]$. Write $d=W\mathbf1$ for its degree function and $m=\int d$ for the edge density. A triangle is a triple on which the product of the three weights is positive. Assertions on points, pairs and triples are up to null sets. Fix $4/3\lt y\lt3/2$ and require

```math
d(i)+d(j)+d(k)\le y\qquad\text{on triangles}.
```

**Proposition.** If there is a feasible graphon with $m\gt1/2$, there is one of greatest density. At any such maximizer put $`D=\mathop{\mathrm{ess\,sup}}d`$. For each fixed $D\le C\le1$ there are an integrable function $0\le h\lt1$ and a constant $\rho$ such that

```math
\begin{aligned}
W(\mathbf1-h)&=\rho\mathbf1,
\\ W(i,j)\gt0&\ \Longrightarrow\ h(i)+h(j)\le1,
\\ W(i,j)\lt1,\quad
\bigl(W(i,j)\gt0\ \text{or}\ d(i)+d(j)+C\lt y\bigr)
&\ \Longrightarrow\ h(i)+h(j)\ge1.
\end{aligned}
```

In addition, **every** measurable $0\le U\le1$ with $a=\int U\le C$ and

```math
a+d(i)+d(j)\le y-\epsilon
\quad\text{whenever }U(i)W(i,j)U(j)\gt0
\qquad(\epsilon\gt0)
```

satisfies

```math
\int U(1-h)\le\rho. \tag{1}
```

The margin may depend on $U$. A single $h$ works for all these neighborhoods. Taking $C=D$ preserves the full saturation condition in the [finite regularity argument](regularization.md). Taking $C=1$ admits arbitrary neighborhood sizes, possibly with a different $h$.

## Existence and preliminaries

A counterexample among finite graphs already gives a feasible graphon, by using its equal-cell adjacency kernel. To maximize, take a sequence approaching the supremum and a diagonal subsequence on which the homomorphism densities of all finite simple graphs converge. The limit densities are represented by a graphon, by [Lovász and Szegedy, Theorem 2.2](https://arxiv.org/pdf/math/0408173#page=8). Indeed the theorem identifies the vectors of graphon densities with pointwise limits of finite graph densities, a closed set by a diagonal argument. The constraint above says that the integral of the triangle product times the positive part of $d(i)+d(j)+d(k)-y$ is zero. This integral passes to the limit by uniform polynomial approximation on $[0,3]$. Each monomial in the three degrees contributes a homomorphism density by adjoining distinct leaves to the triangle. Edge density also passes to the limit.

At a maximizer $d\ge m/2$ almost everywhere. Otherwise delete a set $S$ of positive measure $s\lt1$ with $\int_S d\lt ms/2$. Renormalize the measure off $S$ and multiply the remaining edge weights by $1-s$. Degrees do not increase and the new edge density is at least $(m-2\int_S d)/(1-s)\gt m$.

The degrees cannot be constant. If they are, their common value exceeds $1/2$, so almost every positive pair has common neighborhood of positive measure and hence lies in triangles violating the bound. The essential supremum of the degree sum on triangles equals $y$. If it were strictly less, replacing the vertex measure by the density $1+t(d-m)$ for small positive $t$ would preserve the constraint while increasing the edge density to first order by twice the degree variance. The positive set of triangles itself has positive measure, for the same variation would work if there were none. Throughout, changes of density and the addition of finitely many new intervals still give graphons on the unit interval after a measure preserving parametrization.

## Separation on vertex functions

For bounded real vertex functions $B$ put

```math
R(B)=\lim_{\delta\downarrow0}\;
\mathop{\mathrm{ess\,sup}}_{\substack{i,j,k\ \text{a triangle}\\d(i)+d(j)+d(k)\gt y-\delta}}
\bigl(B(i)+B(j)+B(k)\bigr).
```

This limit exists by nesting. It is sublinear and Lipschitz in the supremum norm with constant three.

Allow any finite list of the neighborhoods $U_j$ in (1), and add a fresh vertex class of mass $t\lambda_j$ for each, with $\lambda_j\ge0$. Join its vertices to the old points with weights $U_j$, leaving all pairs within and between fresh classes empty. Change the old measure to density $1+tf$, where $f$ is bounded and $\int f=-\sum_j\lambda_j$. Change the old weights to $W+tY$, with $Y$ bounded and symmetric, taking only directions that stay in $[0,1]$ for all sufficiently small positive $t$. Require that every opening of an old zero entry be on a pair with $d(i)+d(j)+C\le y-\epsilon'$ for some common $\epsilon'\gt0$.

The derivative of the old degrees and half the derivative of the full density are

```math
B=Wf+Y\mathbf1+\sum_j\lambda_jU_j,\qquad
F=\int df+\frac12\iint Y+\sum_j\lambda_j\int U_j .
```

Here $\int df$ denotes the integral of the product of the two functions. The set of pairs $(B,F)$ is a convex cone in $L^\infty\times\mathbb R$. For sums of directions, concatenate the new classes and use the smaller of the two opening margins. The box condition is preserved for small $t$ by convexity.

This cone is disjoint from the open convex cone $R(B)\lt0,\ F\gt0$. Indeed, on old triangles sufficiently close to the bound the first derivative of the degree sum would then be uniformly negative. Elsewhere on old triangles a uniform margin suffices. The degree expansions have uniform errors of order $t^2$. Each new triangle using an opened pair has a strict initial margin, since the third degree starts at most $C$, including on any new class. New triangles using an old positive pair and a fresh point have a strict margin by the choice of the finitely many neighborhoods. Small positive $t$ would therefore improve the density while preserving feasibility.

By separation there is a nonzero continuous functional $\eta F-H(B)$ nonpositive on the first cone and nonnegative on the second, with $\eta\ge0$ by increasing $F$ in the second cone. If $\eta=0$, the functional $H$ is nonpositive on $R(B)\lt0$ but nonnegative at $B=-d$, obtained with $Y=-W$. As $R(-d)=-y\lt0$, this would force $H=0$. Normalize $\eta=1$. Thus $F\le H(B)$ for all variations and $H(B)\le0$ if $R(B)\lt0$. By translation by negative constants, $H$ is positive and

```math
H(B)\le \frac{H(\mathbf1)}3 R(B). \tag{2}
```

For a bounded nonnegative $g$ take $Y(i,j)=-W(i,j)(g(i)+g(j))$. Then

```math
H(dg)+H(Wg)\le\int d(i)g(i)\,di.
```

Since $d\ge m/2$, every bounded nonnegative function is $dg$ for such a $g$. Hence $0\le H(B)\le\int B$ for all $B\ge0$. By continuity in $L^1$ this gives $H(B)=\int hB$ with $0\le h\le1$. This step avoids assuming countable additivity of a multiplier on triangle triples.

## Consequences

Testing arbitrary mean-zero $f$ in both signs gives $W(\mathbf1-h)=\rho\mathbf1$. Testing $Y$ supported on pairs of the indicated kinds gives the two edge signs, by using negative multiples of $W$ or positive multiples of $1-W$ on symmetric measurable subsets. For opening zero entries take the union over margins $1/n$. Taking one fresh class with $\lambda=1$, $f=-\mathbf1$ and $Y=0$ now yields (1).

Put $\tau=\int h$. If $\tau=0$, then $d$ is constant, impossible. On each triangle the three edge bounds imply $\sum h\le3/2$. From (2) with $B=h$ we get $\tau^2\le\int h^2\le\tau/2$. Equality at $\tau=1/2$ would again imply constant degrees. On a triangle with one $h=1$ the other two values must both be zero. Taking $`B=2\mathbf1_{\{h=1\}}-\mathbf1_{\{h=0\}}`$ in (2) gives $`\int_{\{h=1\}} h=0`$, so $h\lt1$ almost everywhere.

Define probability measures $p,\nu$ with densities $(1-h)/(1-\tau)$ and $h/\tau$ relative to the original measure. Let $r=\rho/(1-\tau)$, $q=W\nu$, $`b=\int q\,d\nu`$, $u=y/3$. Then

```math
Wp=r\mathbf1,\qquad
d=(1-\tau)r+\tau q,\qquad
u=(1-\tau)r+\tau b,\qquad
m=(1-\tau)r+\tau u .
```

Indeed (2) applied to $d$ and $-d$ gives $`\int d\,d\nu=u`$. Integrating $d$ against $p$ gives $r$ by symmetry. In particular $r\gt m\gt1/2$, $b\lt u$ and $q(i)+q(j)+q(k)\le3b$ on triangles. More generally, (2) allows averaging any bounded vertex statistic under $\nu$ by using upper bounds for its three-term sum on arbitrarily near-tight triangles. It does not assert the existence of a distribution supported on literal equality triples.

Let $`M=\mathop{\mathrm{ess\,sup}}q`$. For $C=D$ take any measurable set $S$ with $p(S)\gt r$. Put $L(S)$ equal to the essential supremum of $q(i)+q(j)$ over positive pairs in $S$, with value $-\infty$ for an independent set. For every $0\le U\le\mathbf1_S$ with $`\int U\,dp=r`$, we have

```math
\int U\,d\nu\ge\min\{M,3b-L(S)\}. \tag{3}
```

Otherwise $`\int U=(1-\tau)r+\tau\int U\,d\nu`$ would be strictly below $D$ and would give a strict compatibility margin with every old positive pair in $S$ up to null sets. Moving $U$ a small positive fraction toward $\mathbf1_S$ preserves both strict bounds and violates (1). For $C=1$ the same argument gives (3) with $3b-L(S)$ alone, since every neighborhood automatically has size at most one.

For example, let $A$ be independent, put $a=p(A)$ and $\alpha=\nu(A)$, and let $B$ be a disjoint set of vertices with $q\le s\le M$ and $p(B)\gt r-a$. We have $a\le1-r$ by regularity if $a\gt0$. Taking $S=A\cup B$ and $U=\mathbf1_A+(r-a)\mathbf1_B/p(B)$ gives, for $C=D$,

```math
\alpha+(r-a)\frac{\nu(B)}{p(B)}
\ge\min\{M,3b-M-s\}.
```

This is a necessary condition on a maximizing counterexample. It does not yet exclude one.
