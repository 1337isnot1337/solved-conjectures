# Two powers determine the unit-distance maximum

[Gaussian integral](SINGULARITY.md) · [Jacobian bound](BINARY.md) · [Sources](SOURCES.md)

Write $F=F(n)$ for the largest number of unit pairs among $n\ge2$ distinct points in the plane. Let $X$ consist of $n$ independent standard Gaussian points. Use the same interaction as in Theorem 3. For each unordered pair $e=ij$ put $`r_e=\|X_i-X_j\|^2`$, $f_e=r_e-1$ and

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

Finite covering and (1) give $`2\kappa\ge\min\{F,n+1\}`$. Since $F\ge2n-3$ by a strip of consecutive equilateral triangles starting from one edge, this proves $`\lceil E-1/2\rceil\le\max\{1,\lfloor(n-1)/2\rfloor\}`$, including $n=2,3$.

## A test using near-maximizers

The same estimates give a way to study small powers, even below the guaranteed threshold. For each distinct tuple $x$ write $d(x)$ for its deficit in unit pairs and $h(x)$ for $2n-3$ minus the rank of its actual unit rows. For every $p\ge1$,

```math
 \max_x\bigl(h(x)/4-pd(x)\bigr)
 \le g_p-pF+n-\tfrac32
 \le\max_x\bigl(h(x)/2-pd(x)\bigr).
 \tag{7}
```

The maxima are over finite sets of possible values. For the lower estimate, repeat the slice construction leading to (3) at any one tuple using just its $F-d(x)$ contacts. The volume is bounded below by a constant times $t^{n-3/2-h(x)/4}$. On this set the integrand is bounded below by a constant times $t^{-p(F-d(x))}$ in a fixed large box. For the upper estimate, use all independent rows of a maximal independent subset as coordinates near each tuple. Each such coordinate contributes $O_p(\sqrt t)$ after normalizing the edge factors, just as in the preceding section. Cover each fixed box by finitely many neighborhoods and use (1).

In particular, if every tuple satisfies $h(x)\le2d(x)$, then already $g_1=F-n+3/2$. Conversely that equality requires $h(x)\le4d(x)$ for every tuple. This gives two concrete conditions on configurations close to optimal. We have not proved the sufficient condition in general.

## Products of configurations

Restore $n$ in the notation and put $H_p(n)=g_p(n)+n-1$. For $a,b\ge2$ and $p\ge1$,

```math
 H_p(ab)\ge H_{bp}(a)+H_{ap}(b).
 \tag{8}
```

For the proof choose fixed compact boxes for the two factors. In each box take the unweighted integral in (1) with exponent within $\epsilon$ of its supremum from below, uniformly for sufficiently small $t$. Explicitly, for each of $q=bp$ and $q=ap$ we choose $B$ so that $J_q(B,t)\ge t^{-g_q+\epsilon}$ for **all sufficiently small** $t$. This uniformity follows from the weak norm tests in the proof of (1). For real powers one can first choose a nearby smaller rational power and use monotonicity of the norm on normalized volume.

Write the first tuple as $(x_i)$ and anchor the second by $y_1=0$. For this second tuple subtract its first point from all the others. The lost translation contributes at most a fixed factor to the original integral. Enlarge the set of possible anchored tuples to a rotation-invariant bounded ball intersected with the same separation conditions. This preserves a lower witness.

Consider the array

```math
 z_{ij}=x_i+y_j+v_{ij},\qquad
 v_{i1}=v_{1j}=0,\qquad \|v_{ij}\|\le\sqrt t .
```

For at least half the rotations of the second tuple, every difference $x_i-x_k+y_j-y_l$ with distinct labels $(i,j),(k,l)$ stays uniformly away from zero. Indeed, when both differences are nonzero their lengths have fixed positive lower bounds. The dangerous rotations placing their sum within distance $\rho$ of zero lie on an arc of length $O(\rho)$ in angle. Choose $\rho$ small enough for a union bound over all pairs. When one difference vanishes use separation in the other tuple. By rotation invariance and averaging, restricting to these good pairs of tuples costs at most a factor of two in the product integral.

All resulting arrays lie in some fixed larger separated box for small $t$. The change of variables has absolute determinant one, as the first column recovers $x$ and the first row then recovers $y$. The free perturbations contribute a volume factor proportional to $t^{(a-1)(b-1)}$. On each row or column the perturbation in a squared length is $O(\sqrt t)$, so $t+f_e^2$ increases by at most a constant factor. The weights for all remaining pairs are bounded below by positive constants. There are $b$ copies of the first tuple's weights and $a$ copies of the second tuple's weights. This yields

```math
 g_p(ab)\ge g_{bp}(a)+g_{ap}(b)-(a-1)(b-1)
```

after letting $\epsilon$ decrease to zero, which proves (8).

The usual sum construction has at least $bF(a)+aF(b)$ unit pairs. If this already equals $F(ab)$, (8) at sufficiently high powers gives

```math
 \eta(ab)\ge\eta(a)+\eta(b)+\tfrac12,
 \qquad \eta(n)=n-\tfrac32-\lambda(n).
```

Thus equality in the product construction forces a rigidity defect. With $k$ factors attaining the corresponding sum bound the defect in the intercept is at least $(k-1)/2$, by iteration. In particular an extremum with only infinitesimally rigid realizations must beat every such nontrivial product bound.

## Why the first power need not give the rigid correction

The first failure occurs at six points. For $2\le n\le10$ these are the exact exponents for all real $p\ge1$.

| $n$ | $F(n)$ | $pF(n)-g_p(n)$ |
| --- | --- | --- |
| 2 to 5 | $2n-3$ | $n-3/2$ |
| 6 | 9 | 4 |
| 7 | 12 | $11/2$ |
| 8 | 14 | 6 |
| 9 | 18 | 7 |
| 10 | 20 | 8 |

The small counts are [known](https://arxiv.org/abs/2412.11914v2). We include elementary details because we need rank bounds at **all** configurations, including those short of the maximum. Write $m$ here for the actual number of unit edges, $d=F(n)-m$ and $r$ for their row rank. By (7), a lower bound $B$ on $2d+r$ gives $g_p\le pF-B/2$ simultaneously for all $p\ge1$.

### Counting around one vertex

Let a vertex of maximum degree $k$ be the origin. Call its neighbours the ring and the remaining $n-1-k$ points the exterior. Write $a$ for the number of edges within the ring, $b$ for those from ring to exterior and $c$ for those within the exterior. Thus $m=k+a+b+c$.

Ring edges take steps of sixty degrees around a unit circle. Each component is a path or a complete regular hexagon. In particular $a\le k$, with $a\le k-1$ whenever $k$ is positive and not divisible by six. Each exterior point has at most two neighbours in the ring by circle intersection. Call it full if it has two. A full point with neighbours $u,v$ equals $u+v$ since the other common neighbour is zero. These two edges are noncollinear, since their midpoint in the antipodal case would be the origin.

Keep all the spokes, a forest obtained by dropping one edge per ring cycle, and all the edges counted by $b$. These rows are independent. Inspecting the exterior columns in a dependence eliminates the last group. Peel leaves of the forest using the nonparallel spoke and ring edge at each leaf. This gives

```math
 r\ge m-c-\lfloor k/6\rfloor.
 \tag{9}
```

When $k\le2$ all the rows are independent. When $k\le3$ we also have $r\ge2m/3$. In a connected component with a cycle take a spanning tree and one extra edge, giving as many independent rows as vertices by the forest argument. There are at most three halves as many edges as vertices. Trees give all their edges.

Two restrictions on full points will be useful.

1. If all their supporting ring vertices belong to the same regular hexagon, the full points are pairwise nonadjacent. The only sums of two distinct vertices with length neither zero nor one are sums of adjacent vertices. These lie on a regular hexagon of radius $\sqrt3$.
2. A triangle of full points must use at least five different ring vertices. Indeed three distinct supporting pairs using at most four labels form a triangle, a star or a three-edge path on those labels. In the first two cases subtracting sums gives a triangle on the ring, impossible. In the path case write the sums as $u+v,v+w,w+z$. Then $u-w$ and $v-z$ are unit vectors with unit sum, so their directions differ by 120 degrees. Each unit chord's two endpoints on the unit circle belong to the regular hexagon generated by its direction, since the endpoints together with the origin form an equilateral triangle. Hence all four labels lie on a single hexagon, contrary to the first restriction.

### Two through seven

For $2\le n\le5$, either $k\le2$ or at most one point is exterior. In both cases $m\le2n-3$ and $r=m$. The strip of triangles attains the bound. Thus $2d+r\ge2n-3$, and (3) gives the matching lower bound on $g_p$.

For six points, degree at most three gives $m\le9$, and larger degree gives $m\le9$ by the ring count. A strip again gives nine. For $k\ge3$ there are at most two exterior points, so $r\ge m-1$. For smaller $k$ all rows are independent. Hence $2d+r\ge8$. Two equilateral triangles related by a generic unit translation give a flexible maximizer. The matching exponent follows from (8) with $6=2\cdot3$.

For seven points the wheel has twelve unit edges. For $k=4,5,6$ the ring bounds on $m$ are respectively $12,11,12$ and (9) gives $r\ge m-1$. With $k\le3$ we have $m\le10$ and $2d+r\ge24-4m/3>10$. Thus $2d+r\ge11$ in every case, which suffices by (3).

### Eight and nine

For eight points the product of a unit segment with a four-point unit rhombus made of two equilateral triangles gives fourteen edges. The ring bounds for $k=5,6,7$ are $14,14,13$ and (9) gives $r\ge m-1$. Degree at most three gives at most twelve edges and $2d+r\ge28-4m/3\ge12$.

Suppose $k=4$. Then $a\le3,b\le6,c\le3$. If $a=3$ the ring lies on one regular hexagon. With $b=6$ none of the exterior points are adjacent to one another, and with $b=5$ at least two are full and those two are nonadjacent. This excludes $m\ge15$ in this case. With $a\le2$, fifteen edges would require $b=6,c=3$, a triangle of full points supported on four labels. Thus $F(8)=14$. By (9) we need only treat $m=14,c=3$ to get $2d+r\ge12$. The exterior triangle has a vertex with at most one ring attachment. At that vertex one of its two triangle edges adds an independent row, as required.

For nine points take sums of two relatively rotated unit equilateral triangles, giving eighteen contacts. Degree at most four gives at most eighteen by the degree sum. The ring bounds for $k=5,6,7,8$ are $18,17,15,15$. Delete a vertex of degree $j\le4$. The new deficit is $d'=d+j-4$. Restoring the vertex adds at least $u(j)$ independent rows, where $u(0)=0$, $u(1)=u(2)=1$ and $u(j)=2$ for $j\ge3$. The eight-point bound gives

```math
 2d+r\ge12+2(4-j)+u(j)\ge14 .
```

For the matching lower bounds on $g_p$ use (8) with $8=2\cdot4$ and $9=3\cdot3$.

### Ten

Start with sums of two unit equilateral triangles, each having a vertex at zero. If the first triangle is $0,u,v$, add $u+v$. For a generic relative rotation this gives ten distinct points with at least twenty contacts.

The only case where the degree sum or the immediate ring count can give more than twenty is $k=5$ or $6$. For six ring points equality at twenty-one requires a complete ring hexagon and a triangle of full exterior points, impossible. For five ring points $a\le4,b\le8,c\le5$. If $a=4$, at least twenty-one edges would require $b\ge7,c\ge4$, impossible because at least three of the four exterior points would be full and pairwise nonadjacent.

Otherwise twenty-one edges require $a=3,b=8,c=5$. The four exterior points form two triangles with common edge $XY$ and respective third vertices $Z,W$. All are full. The supporting pairs for $X,Y$ must be disjoint, since otherwise both $Z$ and $W$ would have to use the same two remaining labels to reach five. Write $X=u+v,Y=w+z$. The supporting pairs of $Z,W$ both contain the fifth ring vertex $e$. If the other labels are on the same side, say $Z=u+e,W=v+e$, adjacency to $X$ makes $e$ a common unit neighbour of $u,v$, hence $e=X$. This is impossible. In the other case write $Z=u+e,W=w+e$. The two common neighbours of $X,Y$ have sum $X+Y$, so $2e=v+z$, impossible for distinct points on the unit circle. This proves $F(10)=20$.

We need $2d+r\ge16$. For $k\le3$ this follows from $m\le15$ and $r\ge2m/3$. For $k\ge6$ the loss in (9) is at most four. For $k=5$ the loss is at most five. The only remaining case there is $m=20,c=5$. The preceding argument excluding four full points forming two triangles still applies. At a nonfull vertex one of the incident triangle edges gives an additional independent row.

Let $k=4$. If $c\le4$ we are done. If $c=5$ we are done unless $m=20$. In that case every vertex has degree four and, at every choice of center, $b=12-2a$ and $c=4+a$. Each center has $a\ge1$ since $b\le10$. Some center has $a\ge2$, since otherwise the number of incidences of vertices with triangles would be ten, not a multiple of three. Choose such a center.

It remains to recover $c-4$ further independent rows when $c=6,7$. Regard degrees in the following paragraph as internal to the five exterior points. A vertex of degree four has no ring attachments and can contribute two rows in independent directions. A vertex of degree three has at most one attachment and can contribute one row. At most one of its three incident edges is parallel to its attachment.

For $c=6$ the degree sum is twelve. Take a degree-four vertex if possible, otherwise two degree-three vertices using edges avoiding each other. For $c=7$ the degree sum is fourteen. If there is a degree-four vertex take it and a second vertex of degree at least three, each using edges avoiding the other. Three available directions at the first vertex suffice for two independent choices. Otherwise there are at least four vertices of degree three. Choose one, $v$, and an edge $vw$ independent of its attachment if present. Choose two further degree-three vertices $x,y$ outside $v,w$. At $x$ take an edge avoiding $y$ independent of its attachment, and at $y$ any edge independent of its attachment. Modulo the attachment directions the three rows have triangular form on the blocks $v,x,y$, hence are independent. This finishes the upper estimate.

For the lower estimate the ten-point construction varies in four smooth parameters. Two specify translation, one rotates the first triangle and one rotates the second. The four parameters are recovered locally from the position of zero and the directions of the first side in each triangle. Restrict to a small product box of parameters with no collisions. A fixed compact subbox thickened by $c_0\sqrt t$ in the other sixteen local coordinates has volume at least a constant times $t^8$. Every prescribed squared unit length stays within $O(\sqrt t)$ of one. This gives $g_p\ge20p-8$.

In particular, at $n=6,8,9,10$ the first difference $\Delta_1$ already equals $F$, while the stopping test first certifies the answer at $j=2$. The guaranteed threshold need not be the earliest point of linearity.

[Exact examples](verify_powers.py) check the edge counts and ranks of the displayed constructions through ten points. The unknown growth rate in [Erdős 1085](https://www.erdosproblems.com/1085) remains in the dependence of these exponents on $n$.
