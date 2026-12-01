# Reuse of short distance-cycle supports

These are a structural reduction and an exact control for [Erdős #660](README.md). The [pinned deficit argument](pinned-deficit-constraints.md#simple-cycles-for-many-choices-of-the-two-pins) provides many short simple cycles in the two-label graphs of many choices of pins. Here a cycle's support means its two alternating target sets, up to exchange.

## At most a linear number of pins for a support with different vector sums

Let $A,B\subseteq P$ be disjoint sets of size $\ell$, and write
```math
u=\sum_{a\in A}a-\sum_{b\in B}b,\qquad
v=\sum_{a\in A}\lVert a\rVert^2-\sum_{b\in B}\lVert b\rVert^2.
```
Say a pin matches the sets when their multisets of squared distances to it agree. A cycle with support $(A,B)$ has both its pins matching the sets. Every matching pin $p$ satisfies $2p\cdot u=v$, by summing its squared distances.

Suppose $u\ne0$, and the support occurs in a simple cycle for some pair of pins. Every matching pin lies on the plane $`\Pi=\{p:2p\cdot u=v\}`$. If reflection across $\Pi$ maps $A$ to $B$, then all corresponding target pairs give parallel edges for every choice of two matching pins. A simple cycle of length at least four cannot use both edges of any parallel pair, so its support cannot be $(A,B)$. Thus there exists $a\in A$ whose reflection across $\Pi$ does not belong to $B$. A matching pin lies on the bisector of $a$ and some $b\in B$. None of these $\ell$ bisectors equals $\Pi$. Each meets $\Pi$ in at most a line, containing at most two vertices by convex position. Consequently at most $2\ell$ vertices can match $A$ and $B$. This bounds the number of ordered pin pairs of any simple cycle using the support by $2\ell(2\ell-1)$.

In particular, either a fixed-deficit configuration has $\Omega_\varepsilon(n^3/(\log n)^2)$ distinct supports of short simple cycles with $u\ne0$, or $\Omega_\varepsilon(n^3)$ incidences between ordered pin pairs and short simple cycles with $u=v=0$. To see this, use the earlier bound of $\Omega_\varepsilon(n^2)$ ordered pin pairs with $\Omega_\varepsilon(n)$ independent simple cycles each, of length $O_\varepsilon(\log n)$. Within one two-label graph a simple cycle is determined by its target edges, so the selected cycles at that pin pair have distinct supports.

## Cycles made by two reflections

For any fixed $(A,B)$, a matching pin has a bijection $f:A\to B$ preserving its distance labels. If the $\ell$ bisectors of $(a,f(a))$ coincide, then $f$ is the restriction of reflection across their common plane. Otherwise fix one $a_0\in A$ and use any $a_1\in A$ whose bisector differs from that of $a_0$. There are at most $\ell(\ell-1)^2$ choices of $a_1,f(a_0),f(a_1)$. Each choice with distinct bisectors confines the pin to a line or an empty set. Therefore at most $2\ell(\ell-1)^2$ vertices can match $(A,B)$ by a bijection using at least two distinct bisectors.

If both matchings of a simple cycle are reflections, their composition permutes $A$ in one cycle of length $\ell\ge2$. The reflecting planes cannot be identical, since the matchings differ, or parallel, since their composition would be a nonzero translation preserving a finite set. Their composition is therefore a rotation about their intersection line. Its orbit on $A$ is a regular $\ell$-gon, interpreted as an opposite pair for $\ell=2$. The reflecting planes contain the axis, so the reflected orbit $B$ lies on the same circle as $A$. Thus every noncoplanar support can occur for at most $4\ell(\ell-1)^2 n$ ordered pin pairs even when $u=v=0$, since one of its two cycle matchings must use distinct bisectors.

## A sphere on which every cycle at two prescribed vertices has equal sums

For every integer $k\ge3$ there is a full-dimensional convex polyhedron with $n=k^4+2$ vertices on the unit sphere and two vertices $p,q$ with the following properties.

- Each of $p,q$ sees $O(n^{3/4})$ distinct distances.
- The two-label graph for $(p,q)$ is simple, and every cycle has $u=v=0$. There are $n-O(n^{3/4})$ independent cycles.
- Each circle contains $O(n^{3/4})$ vertices, and every vertex other than $p,q$ sees at least $n-3$ distinct distances.

Take $p=(1,0,0)$ and $q=(0,1,0)$. Start with the incidence graph of the $k^3$ lines $y=mx+t$ for integers $1\le m\le k$ and $1\le t\le k^2$, and the $2k^3$ points with integer $1\le x\le k$, $1\le y\le 2k^2$. Each line contains exactly $k$ of the points. Translate the planar arrangement in the $x$-direction by $h=10k^2$ and write the line parameters after translation as $m_i,t_i$, and the points as $x_j,y_j$. Put
```math
c_i=-t_i-m_i^2/4,\qquad e_j=y_j-x_j^2.
```
The $c_i$ are distinct and positive. Indeed $c_i=h m_i-t_i^{\rm old}-m_i^2/4$, and the $h m_i$ term separates different slopes. The $e_j$ are distinct and negative because for different $x_j$ the differences of squares exceed the possible differences of $y_j$. Choose a sufficiently small positive transcendental $\delta$ and set
```math
a_i=\sqrt{1/2+\delta^2 c_i},\qquad
b_j=\sqrt{1/2+\delta^2 e_j},\qquad
X_{ij}=(a_i,b_j,\delta(x_j-m_i/2)).
```
All $a_i,b_j$ lie in $(0,1)$. For each incidence $y_j=m_i x_j+t_i$ include $X_{ij}$ as a vertex. Its squared norm is $1+\delta^2(y_j-m_i x_j-t_i)=1$. Different incidences give distinct vertices by their first two coordinates. The sphere exposes each vertex. One row gives at least three noncollinear vertices in the plane with first coordinate $a_i$, and $p$ lies outside that plane, giving full dimension.

Squared distances to $p$ and $q$ are $2-2a_i$ and $2-2b_j$. Thus the two-label graph on the target edges $X_{ij}$ is exactly the simple incidence graph. The self and cross distances at $p,q$ add two isolated edges because $a_i,b_j\in(0,1)$. Every cycle has zero alternating vector sum since $X_{ij}$ is a sum of a vector depending only on $i$ and a vector depending only on $j$. The squared norms are all one, so $v=0$ also. The lower bound for cycle rank follows by subtracting the number of label vertices from the number of graph edges.

For the circle bound it is enough to count targets in a plane $\lambda X+\mu Y+\nu Z=d$. Fix a column $j$ and use $t_i=y_j-m_i x_j$ for an incident row. If $\lambda\ne0$, square the plane equation after isolating $\lambda a_i$. The resulting equation is quadratic in $m_i$, with quadratic coefficient $-\delta^2(\lambda^2+\nu^2)/4$, and therefore allows at most two slopes. Each slope determines the intercept from $j$. If $\lambda=0$ and $\nu\ne0$, the equation directly fixes the slope. If $\lambda=\nu=0$, the plane fixes $b_j$ and contains at most one column, with at most $k$ incident rows. Thus every plane has at most $4k^3+2$ vertices.

Finally, the polynomials $1/2+s T^2$ in the indeterminate $T$, for the distinct nonzero values $`s\in\{c_i\}\cup\{e_j\}`$, have simple roots and are pairwise relatively prime. Any nonempty product of them is a nonsquare in $\mathbb Q(T)$, as seen by the odd multiplicity of an irreducible factor. Transcendence of $\delta$ transports this squareclass independence to $\mathbb Q(\delta)$. The products of distinct chosen square roots then form a basis in the multiquadratic extension over $\mathbb Q(\delta)$. Fix a vertex $X_{i_0j_0}$ and compute its dot product with $X_{ij}$:
```math
a_{i_0}a_i+b_{j_0}b_j+
   \delta^2(x_{j_0}-m_{i_0}/2)(x_j-m_i/2).
```
The last term is in the base field. The row product supplies a distinct basis element for each $i\ne i_0$, and is in the base field for $i=i_0$. The same holds for the column product, whose nonconstant basis elements are disjoint from those of the row products. Consequently the dot product distinguishes all target edges. Excluding the vertex itself leaves $k^4-1=n-3$ distinct positive distances at that vertex.

The construction permits many simple cycles with equal alternating sums for a prescribed pair, even with small intersection with each circle. A proof from such cycles must use the fixed deficit across a large set of pins at once.
