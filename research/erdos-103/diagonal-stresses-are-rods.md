# Every diagonal diameter stress is a small fan of unit rods

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This classifies the second alternative of the [convex-dual positivity theorem](convex-dual-stress-positivity.md), without assuming that the diameter graph is a matching.

**Theorem.** If a nonzero nonnegative diameter equilibrium has diagonal cable transfer matrix \(R=M^{-1}\), its positive unit support is a union of full straight unit rods, one for each positive diameter, with one common pivot site whenever there is more than one rod. Its contact weights on the rod for cable \(i\) are all \(D\mu_i\), where \(D\) is the diameter. There are at most three positive cables; if the pivot is an original diameter anchor there are at most two.

## Singleton resistances prohibit disjoint terminal paths

Let \(T\) denote the set of distinct original anchors. The preceding theorem shows that the effective resistances on distinct anchors are \(h_u+h_v\) for \(u,v\in T\), with \(h_u\ge0\). At any anchor with repeated cable ports the singleton weight is zero; a connected network cannot have two distinct anchors of weight zero.

The same boundary resistances are realized by the electrical star with arm resistances \(h_u\), taking a zero arm to mean that terminal is the hub itself. Effective resistances on a finite boundary determine its response matrix: if \(J\) centers the boundary vectors, then \(-J\rho J/2\) is the pseudoinverse of the boundary conductance matrix, by expanding each resistance as its two diagonal entries minus twice its off-diagonal entry. Thus the original boundary response is that of this star. With positive arm resistances, the off-diagonal entries of the response are \(-g_u g_v/(\sum g)\), where \(g_u=1/h_u\), by elimination of the hub. If an arm has resistance zero, the response is the ordinary star Laplacian with its hub at that terminal. In both cases every order-two minor on disjoint terminal sets vanishes.

By [Curtis–Ingerman–Morrow's disjoint connection theorem](https://sites.math.washington.edu/~reu/jim_announcement/papers/cim.pdf), no two vertex-disjoint paths in the positive unit graph join four different terminals. Indeed, if such paths existed, replace each by a subpath between two consecutive terminals visited on it. The subpaths have no other boundary terminals in their interiors, and with four distinct endpoints their pairing is noncrossing by the planar disk embedding. A noncrossing pairing of four terminals is a circular pair after choosing the orders, so the corresponding minor is positive, contrary to the star response. Only the anchors need to be designated boundary nodes; non-anchor sites on the geometric hull can be regarded as lying just inside a slightly deformed disk boundary.

## A common cut vertex and straight arms

For \(|T|\ge4\) let \(K\) be a minimal subtree of the unit graph containing \(T\). Every edge of \(K\) separates terminals on its two sides. It cannot separate at least two on both sides, or it would give two disjoint terminal paths in the tree. Orient each edge towards the side with at least two terminals. There is a sink \(z\) (finite tree); every component of \(K-z\) then contains exactly one terminal, reached by one simple arm of \(K\). There is no path in the unit graph minus \(z\) connecting any two different arms: if there were, keep a subpath joining two different arms with no interior vertex in \(K\), extend it to their two terminals via those arms, and use the two remaining terminals joined in \(K\) via \(z\) for a disjoint second path. One of those remaining terminals may itself be \(z\). This contradicts the connection exclusion. Thus every component of the original graph minus \(z\) contains at most one terminal.

A component without any terminal would have its position coordinates harmonic everywhere with sole boundary value at \(z\), hence all its sites would equal \(z\), impossible. In a component with unique terminal \(u\), the position coordinates are harmonic with boundary values only at \(u,z\), so all sites are on the segment \([u,z]\). A connected unit graph on distinct 1-separated sites on this segment is precisely the full unit-step path; there cannot be an off-path site between unit steps. Thus the whole positive unit graph is exactly a geometric star of unit paths.

Let \(r_u\) be the resistance from \(u\) to \(z\) on this tree (zero if \(u=z\)). It now has boundary resistances \(r_u+r_v\). The singleton parameters are unique for three or more terminals, since \(2r_u=\rho_{uv}+\rho_{uw}-\rho_{vw}\) for distinct \(u,v,w\). Consequently any repeated anchor, whose \(h_u=0\), is the pivot \(z\).

Every \(u\ne z\) is then incident to exactly one cable \(uw\). Its force equation at the leaf of its unit arm makes the ray towards \(w\) equal the ray towards \(z\). If \(w\ne z\), its own force equation makes the ray from \(w\) to \(u\) equal the ray from \(w\) to \(z\), so \(z\) lies on \([u,w]\). Thus the two arms give one straight \(D\)-length unit rod for the cable; if \(w=z\) the rod is a single arm. At \(u\) the unit edge multiplier is \(D\mu_i\), and equilibrium at the degree-two interior sites makes it constant along that arm. The same holds on the opposite arm. Distinct diameter directions are nonparallel, so different rods meet only at \(z\).

If there are exactly three distinct anchors, diagonal \(R\) has full rank, whereas the incidence columns on three anchors have rank at most two. Covering three anchors therefore uses exactly two cables, sharing an anchor \(z\). Its singleton resistance weight is zero, so the boundary response of the two nonhub terminals has zero mutual conductance. By the order-one disjoint connection criterion there is no path joining them while avoiding \(z\). The same harmonic argument gives the two unit rods. Two anchors give a single rod by the harmonic argument with those two boundary values.

## The number of rods and null data

At an interior pivot each diameter rod supplies two different unit neighbors, and every two unit-neighbor rays have separation at least \(60^\circ\). There are at most six neighbors, hence at most three rods. If the pivot is itself a diameter anchor it is an extreme point of the packing hull, so it cannot lie in the interior of any diameter segment. All rods start there. The far endpoints are at radius \(D\) and their mutual distances are at most \(D\), so their rays have pairwise angular separation at most \(60^\circ\), while first-step neighbors require at least \(60^\circ\). At most two such rays can exist. This proves the bounds.

For scalar values \(f\) on a rod \(x_0,\ldots,x_D\), its signed energy equals
\[
 \mu_i\left(D\sum_{j=0}^{D-1}(f(x_{j+1})-f(x_j))^2-
                       (f(x_D)-f(x_0))^2\right).
\]
By equality in Cauchy–Schwarz it vanishes exactly when the values are affine along the rod. Thus a zero-energy stationarity velocity in the whole diagonal support is affine on each rod, with the common pivot velocity automatically consistent, as required for the existing common-pivot jet construction.
