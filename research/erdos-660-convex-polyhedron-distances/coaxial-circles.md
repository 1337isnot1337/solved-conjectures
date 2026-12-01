# Coaxial circles and rotational symmetry

Written partial result for [#660](README.md). The proof uses the Beukers–Smyth theorem on roots of unity on algebraic curves.

**Proposition.** Let $P$ be a finite set in Euclidean three-space. Suppose its $N$ points off a given axis lie on $k\ge1$ distinct positive-radius circles centered on that axis, each in a plane perpendicular to it. On each circle, assume that the angular differences are rational multiples of one full turn. The angular offset can be arbitrary and can differ from circle to circle. Some point of $P$ determines at least
```math
\left\lceil\frac{N}{2}\right\rceil - 1 - 44\binom{k}{2}
```
distinct positive distances to points of $P$.

**Proof.** Use cylindrical coordinates and take a point $p$ of minimum height among off-axis points. Let its height and radius be $z_0$ and $r_0$. For each occupied circle $i$ let $z_i$ be its height, $r_i$ its radius, and $n_i$ its number of points. Write the squared distances from $p$ to those points as
```math
D_i(u)=A_i-b_i(\eta_i u+\overline{\eta_i}/u),
\qquad
A_i=r_0^2+r_i^2+(z_i-z_0)^2,
\qquad b_i=r_0r_i>0.
```
Here $\eta_i$ is the unit complex angular offset relative to $p$, and the $n_i$ inputs $u$ are distinct roots of unity. Let $S_i$ be the set of these values, including zero when $p$ belongs to the circle. On each circle a fixed value has at most two preimages, since it gives a quadratic equation in $u$. Hence $|S_i|\ge n_i/2$. The pairs $(A_i,b_i)$ are distinct. Equality of the second coordinates fixes $r_i$, and equality of the first fixes $z_i$ because $z_i\ge z_0$.

For $i\ne j$, a common value gives a pair of roots of unity on the Laurent curve
```math
F(u,v)=A_i-A_j-b_i(\eta_i u+\overline{\eta_i}/u)
                  +b_j(\eta_j v+\overline{\eta_j}/v)=0 .
```
This is the torsion coincidence lemma already established by Erdős dot 2 for the planar work on #132. Its Newton polygon has area 2. The Beukers–Smyth binomial exception requires the two parameter pairs to agree, by matching the constant coefficient and the magnitudes of the two equal-frequency coefficients on a torsion translate. Thus the two distinct circles give at most 44 pairs of roots of unity, and $|S_i\cap S_j|\le44$. [Repository lemma](https://github.com/1337isnot1337/solved-conjectures/blob/3ef72019b/research/erdos-open-problem-screening/132-regular-polygon-torsion.md#torsion-coincidence-lemma), [Beukers and Smyth, Section 4](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf).

The union has size at least the sum of the individual sizes minus the sum of the pairwise intersections. Remove its one zero value. Taking positive square roots preserves the count and proves the proposition.

**Consequence for symmetry.** Suppose $P$ is the vertex set of a convex polyhedron with $n$ vertices and is invariant under a rotation of order $m$. There are at most two vertices on the axis, because the middle of three collinear points is not a vertex of their convex hull. Thus $N\ge n-2$. Each occupied circle contains an orbit of size $m$, so $k\le N/m$. An occupied circle can contain several orbits with arbitrary relative angular offsets. To handle that case directly, split the circle into its $m$-point orbits. For the individual circle retain the two-preimage bound on its entire set, which holds for all angular offsets. To bound intersections between distinct circles, apply the Laurent-curve argument to each pair of orbits. If there are $h_i$ orbits on circle $i$, the overlap is at most $44h_i h_j$. Since the total number of off-axis orbits is $N/m$, we obtain
```math
D(P)\ \ge\ \left\lceil\frac{N}{2}\right\rceil-1
             -44\binom{N/m}{2}.
```
In particular, if $m/\sqrt n$ tends to infinity, the loss below $n/2$ is $o(n)$.

**Remaining gap.** General convex polyhedra need not have any rotational symmetry. Even with coaxial circles, unrestricted angles can make the pairwise collision count grow with the number of points. The proof uses bounded overlaps and loses a quadratic term in the number of circles or orbits. A route to the full conjecture would need an inverse argument that forces comparable control on equal-distance coincidences from convexity and a small distance set.
