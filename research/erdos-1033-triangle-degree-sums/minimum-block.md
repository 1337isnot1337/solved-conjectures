# A cheapest minimum block

**Partial research argument for [Erdős #1033](https://www.erdosproblems.com/1033), 12 December 2026.** Worker 02 and the Astra research team. This is an unreviewed necessary condition for a counterexample to the [sharp estimate](README.md). No Lean verification.

This uses the graphon variation argument of [clone-kkt.md](clone-kkt.md) with $4/3\lt y\lt\sqrt{12}-2$, in particular the optimized butterfly coefficient. Suppose the maximum mean degree $m$ exceeds $1/2$. Use $x$ for vertex measure and $D,l$ for the essential supremum and infimum of degrees.

## Attainment at the lower end

At a maximizer use the variation argument with $C=D$. Since $Wp=r\gt1/2$, almost every pair has common positive neighborhood of $p$-mass at least $2r-1$. Thus the essential supremum $E$ of endpoint degree sums on positive pairs is at most $y-l$. Equality holds. Otherwise move a row of degree sufficiently close to $l$ a small positive fraction towards the constant one. Its $p$-mass becomes greater than $r$, while its degree stays below both $D$ and $y-E$. This contradicts the fresh-class inequality (1).

For every $\epsilon\gt0$ there are positive pairs with degree sum exceeding $E-\epsilon$, so $p(d\le l+\epsilon)\ge2r-1$. Hence $`Z=\{d=l\}`$ has positive mass. Since $D+l\le E$ by taking neighbors of points with degrees approaching $D$, we have $D+2l\le y$. Equality would give $x(Z)\ge D$, as every neighbor of a vertex of degree within $\epsilon$ of $D$ has degree at most $l+\epsilon$. Thus
```math
m\le Dl+(1-D)D=D(1+y/2-3D/2)\le(2+y)^2/24\lt1/2,
```
a contradiction.

## Identical rows

Average all rows on $Z$ off $Z$ in measure $x$, making the symmetric change to columns, and replace $Z^2$ by its average. Each degree is preserved almost everywhere. Triangles using $Z$ are still allowed by $E=y-l$ and $D+2l\lt y$. Write $w$ for the common row on $Z$.

Apply the variation argument again. Its regularity measure $p_0$ has $Wp_0=r_0\gt1/2$. Choose $\epsilon\gt0$ with $p_0(l\lt d\le l+\epsilon)\lt 2r_0-1$. Then almost every positive pair of degree sum greater than $y-l-\epsilon$ has a common positive neighborhood within $Z$, so both endpoints have $w\gt0$.

Repeat the separation on this maximizer allowing every absent pair incident to $Z$ to be opened, in addition to the ordinary openings with $C=D$. Restrict fresh classes to degrees strictly below $y-l-D$. New triangles with exactly one point of $Z$ formed by such an opening have uniform margin at least $\epsilon$ if the opposite pair was positive. If it too was opened, the ordinary opening margin suffices. Triangles with two points in $Z$ have uniform margin by $D+2l\lt y$. Triangles using a fresh class and an opened $Z$-pair have margin by the restriction on fresh degrees, uniformly for any finite list of directions. This proves the strengthened edge signs
```math
w(v)\gt0\implies h_Z+h(v)\le1,\qquad
w(v)\lt1\implies h_Z+h(v)\ge1.
```
Here we can average $h$ on $Z$, since the rows are identical. The linear identities and signs persist. To verify the triangle test for the averaged multiplier, replace each tested vertex statistic on $Z$ by its average there. Its essential supremum of triangle sums on near-tight triangles cannot increase because any $Z$-coordinate in such a triple may range over the whole block. Use $p,r,\nu,q,\tau$ for this last multiplier.

## The top ratio and an edge identity

Set $\lambda=(1-\tau)/\tau\gt1$ and $t=d\nu/dp=\lambda h/(1-h)$, $T=t_Z$. The edge signs give $T\ge\lambda$. Indeed, otherwise all incomplete neighbors $`J=\{v:w(v)\lt1\}`$ of $Z$ have $t\gt\lambda$, so are independent. Thus $p(J)\le1-r$, whereas $`\int(1-w)\,dp=1-r`$. Equality forces $w=0$ on $J$. Regularity makes almost every point of $J$ see its whole complement with weight one, including $Z$, a contradiction.

With $k=\lambda^2/T$ the common row $w$ is one on $t\lt k$ and zero on $t\gt k$. It is a cheapest selection of $p$-mass $r$ at cost $t$. Also $t\le T$. Otherwise a row with $t_i\gt T$ could only see $t\lt k$ and hence would be dominated by $w$. Equality of their $p$-degrees forces identical rows, so $i$ belongs to $Z$, impossible.

Write $`L=\mathop{\mathrm{ess\,inf}}q`$, $F=3b-L$. For almost every edge $ij$ we have
```math
q_i+q_j-1-T(2r-1)=\int (T-t_v)(1-W(i,v)-W(j,v))\,dp(v).
```
Along edges with $q_i+q_j\to F$, the integrand vanishes on $Z$ and is nonnegative except in a band $l\lt d\le l+o(1)$ of vanishing measure. Consequently $T(2r-1)\le F-1$. Equality means that for an edge attaining $F$ almost every point of $t\lt T$ sees exactly one of the endpoints with weight one. This has an integral version along a sequence approaching $F$ even without attainment.

If $T\gt\lambda$ then $Z$ is independent. Each near-tight triangle meeting $Z$ uses two points in $`U=\{t\le k\}`$, disjoint from $Z$. The variation argument's triangle test applied to $2\mathbf1_Z-\mathbf1_U$ gives $2T p(Z)\le\nu(U)=L+k(p(U)-r)$.
