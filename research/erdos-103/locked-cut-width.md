# Quantitative locking of a contact-component cut

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). The previous [component contraction](contact-component-contraction.md) guaranteed one large unit-contact component. Finiteness of the number of minimizers substantially constrains *every* component and every cut.

**Proposition.** Let A be an exact unit-separated diameter minimizer of diameter D at an order with only finitely many incongruent minimizers. Partition A into nonempty S and T with no unit-distance pair across the cut. Then their convex hulls meet, the sum of their enclosing radii is at least D, and the sum of their diameters is at least sqrt(3) times D. In particular every proper unit-contact component has diameter at least (sqrt(3)−1)D and at least 1+(sqrt(3)−1)D vertices. At such an order the contact graph has at most a constant times the square root of the number of points many components.

## Exact criterion for translating one side

Orient every diametral cross vector as x−y with x in S and y in T. A nonzero translation w of S that preserves the upper bound D must satisfy
```math
2(x-y)\cdot w+\lVert w\rVert^2\le 0
```
for every diametral cross vector. Thus all these dot products must be strictly negative. Conversely, if one direction gives strictly negative dot products, all sufficiently small positive translations along that direction are feasible. All cross lower bounds are initially slack, every upper bound on a nondiametral pair is slack, and internal distances do not change. The same holds with any direction if there are no diametral cross pairs.

Such a translation gives infinitely many incongruent minimizers: the distance of any fixed cross pair is nonconstant as a function of the translation length, while each congruence class has only a finite set of distances. Optimality gives diameter exactly D throughout. Therefore, under the finiteness assumption, the crossing diametral vectors must be nonempty and zero lies in their convex hull, by strict separation from a finite convex hull otherwise.

Write the resulting certificate as positive weights summing to one on finitely many cross pairs, with weighted sum of the oriented differences equal to zero. In particular the weighted means of their endpoints on the two sides coincide, so the two convex hulls meet.

## From the balancing certificate to a width bound

Let b be the common weighted mean. The squared RMS of the vectors x−y in the certificate is D squared. Minkowski's inequality for weighted square norms bounds D by the sum of the weighted RMS distances of the x's and y's from b. For either endpoint family, its weighted mean minimizes the weighted sum of squared distances to a center. Using instead the center of an enclosing disc for its whole side shows that its RMS from b is at most that side's enclosing radius. This proves the stated radius-sum bound. Jung's theorem bounds each enclosing radius by the corresponding diameter divided by sqrt(3), proving the diameter sum.

A proper contact component is one such side; its complement has diameter at most D. A path of unit edges between most distant vertices needs at least their separation many edges. Since D grows at least on the square-root scale by the area argument in the previous note, all components are large if there is more than one, giving the claimed order bound on the number of components.

## Three crossings and endpoint reuse

The balancing certificate can be chosen to have exactly three oriented diameter vectors, by planar Carathéodory. It cannot use two antipodal vectors: if x−y is the negative of x'−y', both of length D, then
```math
(x-x')-(y-y')=2(x-y).
```
Both differences on the left have length at most D. Equality in the triangle inequality thus forces x−x'=x−y, or x'=y, impossible across the cut. A one-vector balance is also impossible. Hence three distinct directions are needed, with zero strictly inside their triangle.

If two of those three crossings share an endpoint on either side, their directions differ by at most sixty degrees, since the other endpoints are at most D apart. The third balancing direction lies opposite that short sector, so it differs from at least one of the two by at least 150 degrees in minor angle. The length of the difference of the two corresponding oriented diameter vectors is at least 2D sin(75 degrees). That same difference is a difference of one internal displacement in S and one in T, of total length at most the sum of their diameters. Each side therefore has diameter at least (2 sin(75 degrees)−1)D in this endpoint-sharing case. In particular, below that threshold on either side, any three-crossing certificate must use distinct endpoints on both sides.

The argument gives necessary structure at orders with finitely many optima. It does not exclude large interlocked components or a single connected contact graph; those are the main remaining obstacles.
