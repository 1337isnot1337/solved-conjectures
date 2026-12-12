# The diameter graph and its multipliers

This is the common setup from the [earlier research proof](https://github.com/1337isnot1337/solved-conjectures/blob/41f872f988379833fa0efb09b66a58d9ee5d5219/research/erdos-1045-even/tree-instability.md#1-the-graph-and-its-multipliers). It applies to local maxima with distinct sites. The [two-motion test](trace.md) rescales the diameter to one, and the [Fourier estimate](fourier.md) uses diameter two.

Use complex coordinates and let

```math
L=\sum_{i\lt j}\log |z_i-z_j|,\qquad
g_{ij}=\log(|z_i-z_j|/2),\qquad M=\binom n2 .
```

Maximizing $`L`$ is equivalent to maximizing the ordered product $`\Delta=e^{2L}`$. An optimizer exists by compactness after translation, and the regular polygon on the unit circle gives $`\Delta\ge n^n`$ by the derivative of $`z^n-1`$. The points at a local maximum of positive product are distinct.

Recall the diameter-graph argument of [Cambie, Decadt, Dong, Hu and Tang, Section 2](https://arxiv.org/pdf/2603.07088#page=5). If the graph were disconnected, translating a component slightly would be feasible in all directions. The product of distances across the cut is the modulus of a nonconstant polynomial in the translation, impossible at an interior maximum. Every point is now an endpoint of a diameter and is strictly exposed by the supporting line perpendicular to that diameter. Two disjoint diameters cross. Indeed, if they were opposite sides of a convex quadrilateral, the sum of the diagonals would strictly exceed the sum of these sides by the triangle inequality at the crossing.

For an edge on a cycle, the path back between its endpoints crosses the edge's line at every step except the first and last. The first and last internal vertices are on the same side, since the first and last steps meet each other (at a common vertex for a triangle, by crossing otherwise). Thus the cycle is odd. Two different cycles sharing two or more vertices would give three internally disjoint paths between two vertices, hence an even cycle. For cycles sharing at most one vertex, an edge of one disjoint from the other would cross all edges of an odd cycle, also impossible. Thus the graph is a tree or has exactly one odd cycle.

The active differentials are independent. In a dependence, inspection at a leaf forces its edge coefficient to vanish. Remove leaves repeatedly. At a remaining cycle vertex, the two edge directions are noncollinear, so both coefficients vanish. The multiplier rule therefore gives unique $`\lambda_e\ge0`$ with

```math
dL=\sum_{e\ \mathrm{active}}\lambda_e\,dg_e,\qquad
\sum_e\lambda_e=M,
```

where the second equality follows by dilation.

**Every bridge already has positive multiplier at every order.** Translate one component obtained by cutting the bridge. Only one constraint crosses this cut at equality. Its strict inward directions form an open half-plane. If the multiplier were zero, the logarithm of the cross product would have zero differential. Its first nonconstant Taylor term would be the real part of a nonzero complex monomial of degree at least two, positive in some strict inward direction. Such a term exists by taking a local analytic logarithm of the nonconstant cross polynomial. This would increase the product along a feasible ray.
