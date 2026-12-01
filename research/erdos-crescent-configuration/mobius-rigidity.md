# Möbius rigidity of distance-equality patterns

Partial work on [Erdős #217](https://www.erdosproblems.com/217), tracked in [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). The [affine obstruction](affine-rigidity.md) does not cover nonlinear transformations. Here the largest class alone excludes a different family: non-similarity Möbius maps for crescents of size at least 14, and non-similarity infinitesimal Möbius motions as soon as the size is at least five.

## Infinitesimal result

In complex coordinates an infinitesimal Möbius velocity is $v(z)=a+bz+cz^2$ for complex constants. The derivative at time zero of the squared distance of the pair $z,w$, divided by its original squared distance, is
~~~math
 2\mathop{\mathrm{Re}}\frac{v(z)-v(w)}{z-w}
 =2\mathop{\mathrm{Re}}(b+c(z+w)).
~~~
If $c\ne0$, preserving equalities to first order forces every edge in any one length class to have a common sum of projections onto one fixed axis. For a given class of length $d$, write this sum as $C$. Every occupied projection value $x$ can connect only to $C-x$. Each projection column has at most two points, by no three collinear.

The paired columns with $x\ne C-x$ give a bipartite graph on at most four vertices. All the edges have the same horizontal separation and hence the same absolute difference in height. There cannot be a complete $K_{2,2}$: both points in one column would have to be at the midpoint height of the two points in the other. A single column paired to itself has at most one edge. Thus the full graph of the length class is a forest with components of at most four vertices, including isolated points. It has at most $n-\lceil n/4\rceil$ edges, less than $n-1$ for $n\ge5$. This contradicts the most frequent distance in a crescent. Therefore $c=0$, leaving only infinitesimal similarities.

## Finite result

Any non-similarity Möbius or anti-Möbius map with no pole in the input set is, up to pre- or post-composition by similarities, an inversion in a circle with center outside the set. Indeed a fractional linear map with a nonconstant denominator is a constant plus a nonzero constant times a reciprocal about its pole; the reciprocal differs from real Euclidean inversion by conjugation. If $r_z,r_w>0$ are distances from the pole, transformed distance is original distance times a fixed constant divided by $r_zr_w$. Thus if an inversion respects all equalities in a length class of length $d>0$, the product $r_zr_w$ is the same number $K$ for its edges.

Group the points by their distance from the pole. Every radius group has at most three points. Edges in this class connect a group at radius $r$ only to the group at radius $K/r$. Between unequal paired radii $r,s$, every vertex has degree at most two: its neighbors are the intersection of the circle about that vertex of radius $d$ and the circle about the pole of the other radius. So each component has at most six vertices and is either a path, an isolated vertex, or a cycle of length four or six. The self-paired radius $\sqrt K$ gives at most three vertices and can contribute at most one triangular cycle.

To examine the even cycles, choose the pole as origin. The angular displacement across each edge is either $+\theta$ or $-\theta$, where
~~~math
 \cos\theta=(r^2+s^2-d^2)/(2rs).
~~~
An even cycle requires $0<\theta<\pi$, since the endpoint angles would otherwise be unique. At each cycle vertex, a nonbacktracking traversal keeps using the same sign of angular increment (the opposite sign returns to the preceding vertex's angle and radius). A four-cycle therefore requires $\theta=\pi/2$. This yields $r^2+s^2=d^2$ in addition to $rs=K$, so there is at most one unordered pair of radii with such a cycle, and it contributes at most one cycle of four vertices.

A six-cycle forces $\theta=\pi/3$ or $2\pi/3$. Rotate coordinates so that one vertex at radius $r$ has angle zero. The other vertices at radius $r$ then have angles $\pm 2\pi/3$. At radius $s$ there is a mirror pair with angles $\pm \pi/3$ in the first case or $\pm 2\pi/3$ in the second. The two mirror pairs have distinct projections onto the reflection axis: the projections are $-r/2$ and $s/2$ in the first case, or $-r/2$ and $-s/2$ in the second. Any two such pairs with distinct projections lie on a common circle: its center on the axis is obtained by solving the linear equation making its squared distances to the two pairs equal. This violates general position. Hence there are no six-cycles.

A length class therefore has at most seven vertices on cyclic components altogether. All remaining components are trees with at most six vertices. Counting edges minus vertices componentwise gives
~~~math
 e_d\le n-\left\lceil (n-7)/6\right\rceil .
~~~
For $n\ge14$, even the class of multiplicity $n-1$ cannot satisfy this bound. Hence no non-similarity Möbius or anti-Möbius map preserves the original equalities of such a crescent.

The bounds use only equality preservation, not preservation of unequal labels or of general position in the image. They do not exclude arbitrary non-Möbius deformations, nor do they imply a crescent is forced to admit a deformation.
