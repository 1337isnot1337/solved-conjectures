# The leading term for tetrahedra

For a fixed positive three-volume, the maximum number of unordered tetrahedra among $n$ points of $`\mathbb R^8`$ is $`(1/256+o(1))n^4`$. Among $n$ points of $`\mathbb R^6`$ with an additional prescribed vertex, it is $`(1/27+o(1))n^3`$.

Use the [weighted reduction](triangles.md) with $r=4$ in the unpinned case and $r=3$ in the pinned case. Restrict to a minimum support attaining the maximum on its finite hypergraph. We may suppose there is an edge. Every pair of supported vertices is covered by a supported edge. We will show that the support has just $r$ vertices.

By the [structure theorem](structure.md), each vertex has a direction plane $U_i$, and in every edge these planes form a direct sum. The ellipse containing a given arc is intrinsic. Indeed an open arc determines its plane and its quadratic equation up to scale, as is seen by mapping it to a unit circle and restricting quadratic polynomials to that circle. Call a vertex circular if this ellipse is a circle.

## What sinks force

In an edge a sink has velocity normal to the moving span. Its distance to each fixed choice of another vertex is constant, so it is circular. All points of every other arc project onto its plane at the projection of its center, and so does the extra origin if present. Here projection onto a direction plane is linear. This follows by expanding the squared distance around the circle center, since a linear functional constant on a circular arc vanishes on its direction plane.

There are at most two nonsinks. Indeed the unpinned order has at least two sinks by the zero row sums, and the pinned order has at least one. Moreover **at most one circular vertex can be a nonsink**. To see this, take a total ordering respecting the arrows. At most the first vertex can have more than two successors in the unpinned case, or more than one in the pinned case. At any other nonsink $i$ the tangential part of its velocity is a multiple of a fixed direction when the other points are held fixed. It is a multiple of the difference of two later points in the first case and of a single later position vector in the second. This follows from the velocity decomposition, including the zero row sums in the first case.

If $i$ were circular, the parametrization in the structure theorem would have constant speed. Its normal component has length one. Its tangential component would thus have constant length and, by continuity on an interval and the fixed direction, be constant. Its dot product with that direction is the dot product of the full velocity with the direction, a sinusoid of positive frequency without a constant term. It can only be identically zero. The decomposition in the coefficient space is unique, so $i$ would be a sink. This reasoning holds with every choice of the other points.

In particular, all circular vertices in the support have mutually perpendicular planes by pair coverage. Write $s$ for their number. We have $`r-2\le s\le r`$. If the whole support has at most $r$ vertices we are done. Assume henceforth there are more.

## Finding a common set of circles

For a noncircular vertex $v$, let $D_v$ consist of the circular vertices with planes not perpendicular to $U_v$. When two noncircular vertices $v,w$ are covered, all $`r-2`$ other vertices in that edge are circular sinks. Thus

```math
|D_v\cup D_w|\le s-(r-2).
```

In any edge with just one noncircular vertex, at most one included circle lies in its $D_v$, since such a circle must be a nonsink. We distinguish the following possibilities.

* If $`s=r-2`$, every edge contains all these circles as sinks.
* If $`s=r-1`$, there are at least two noncircular vertices. The union of their $D_v$ over the support has size at most one by the pair bound. It cannot be empty, since then all their planes would lie in the same two-dimensional complement, contradicting directness for a pair. Write $j$ for its unique member. Every edge with two noncircular vertices omits $j$, because at most one noncircular vertex can have empty $D_v$. Edges with just one noncircular vertex use all circles. Thus the $`r-2`$ circles other than $j$ occur in every edge. They occur as sinks together with every noncircular vertex by the two-vertex argument. They also occur as sinks with $j$, by covering $j$ together with a noncircular $v$ with $`j\in D_v`$. These two vertices are already nonsinks.
* If $s=r$, every noncircular vertex has $`|D_v|\ge2`$. Otherwise its plane would lie in a single circle plane by the orthogonal decomposition of the ambient space, contradicting directness for a covered pair. Each $D_v$ has size at most two, since an edge containing $v$ either uses two noncircular vertices or omits just one circle and includes at most one member of $D_v$. The pair bound makes all $D_v$ the same two-element set $D$, also allowing the case of just one such $v$. Every edge contains all $`r-2`$ circles outside $D$. In every edge containing a noncircular vertex, both nonsink positions are occupied, either by the two noncircular vertices or by one and the included member of $D$. Thus the circles outside $D$ appear as sinks with each remaining vertex, using pair coverage of each member of $D$ with a noncircular vertex.

In each case we have $`r-2`$ mandatory circles. All other arcs project to one common point on the direct sum of those circle planes, by the sink property. This holds even if a particular all-circle edge was never used to deduce the projection property.

## A four-dimensional comparison for all pairs

Fix one point of each mandatory circle. Together with the origin in the pinned case this gives two fixed points. They are distinct because a tetrahedron has positive volume. Let $V$ be the four-dimensional orthogonal complement of the mandatory planes. All remaining arcs lie in a single translate of $V$. The joining line of the fixed pair has nonzero projection onto the mandatory planes. Indeed on the plane of a mandatory circle, the other fixed point projects to the center and the chosen point differs from that center by a nonzero radius. For two mandatory circles the center assertion follows from their joint sink occurrence in an edge with a noncircular vertex.

Take one fixed point as origin and project orthogonally off the joining line by $P$. Then $P$ is injective on $V$. For **any** pair of remaining arcs, a covering edge consists of those two arcs and the mandatory circles. Thus their projected positions $u,v$ satisfy

```math
|u|^2|v|^2-(u\cdot v)^2=\text{positive constant}.
```

By [Section 2 of the dimension argument](dimension.md#2-two-moving-vertices) at least one norm is constant. Holding the other argument fixed, the square of the dot product is constant along the constant-norm arc, hence so is the dot product by continuity. Taking differences in both variables proves that the two projected direction planes are orthogonal. This holds for all pairs inside the same four-dimensional $P(V)$, which can accommodate at most two such planes. This contradicts support size greater than $r$.

The maximum on the support is therefore at most $`r^{-r}`$ by the arithmetic-geometric mean inequality. Choosing balanced numbers of points on the usual $r$ mutually orthogonal circles gives the lower bound.
