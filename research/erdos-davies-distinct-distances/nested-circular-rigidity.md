# Nested circular rigidity at the three-halves threshold

Partial result for the [Erdős–Davies conjecture (#657)](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). It treats the equality regime of the [atomic-palette bound](atomic-palette-bound.md).

**Theorem.** Suppose diameter-one isosceles-free sets have a macroscopic component at step size s≤K/n and a δ-popular length at most s, as in the previous checkpoint. If Δ(A)/n→3/2, pass to any convergent subsequence of the normalized empirical measures. Its limit must be half a point mass at c and half uniform arclength on a positive-radius circle centered at c. Moreover, there are disjoint subsets P,Q, each of size n/2+o(n), representing those parts. If b is the centroid of P and t=diam(P), then:

- all of Q lies in a circle annulus about b of width o(t);
- after translating by b and dividing by t, P converges in Hausdorff distance to the circle of radius 1/2, and its empirical measure converges to uniform arclength there.

In particular, the outer annular error is negligible even relative to the diameter of the shrinking central cluster, not just relative to the macroscopic scale.

## 1. Equality forces uniform arclength outside

The atomic-palette theorem gives exactly one atom and some diffuse mass. Its bound 1+sum_i max(a_i,α) forces α=1/2, just one supporting circle of radius R>0, and a_i=1/2. The limiting palette measure has atoms of mass exactly 1/2 at 0 and R, and nonatomic mass exactly 1/2. Every peripheral pin therefore has the same diffuse distance measure: each such pinned diffuse measure is dominated by that nonatomic part and has the same total mass. Parameterize the outer probability measure by an angular law σ. The folded-angle distribution about angle θ is recovered from the chord-length distribution by the inverse chord map. Hence for every positive integer k, the integral of cos(k(φ−θ)) against σ(dφ) is constant for θ in the support of σ. If the kth complex Fourier coefficient were nonzero, this equality would force θ into one finite level set of a nonconstant cosine. This contradicts nonatomicity. Uniqueness of Fourier coefficients on the circle gives uniform arclength. In particular a mixed limit with a proper closed arc as outer support cannot achieve the ratio 3/2.

## 2. Exact cross distances constrain the outer radial errors

Choose shrinking neighborhoods of c and of the outer circle sufficiently slowly, retaining both limiting masses. Let P,Q be the points in those disjoint neighborhoods, so each has n/2+o(n) vertices and their weak limits are the two indicated distributions after normalization to probabilities. All cross squared distances belong to a shrinking band about R². Let L be the set of these distinct squared distances, and D its range (max minus min). Since the limiting palette mass at R is exactly 1/2, the number of unsquared labels in the shrinking band is at most n/2+o(n), by the closed-neighborhood upper bound for weak convergence. Squaring is injective here. Also each pin in P or Q sees distinct labels on the opposite side. Thus |L|=n/2+o(n) and each of these rows misses o(n) labels of L, uniformly over pins.

For numbers in an interval of width D, deleting m of N numbers changes their average by at most mD/N, from the weighted average of the kept and discarded lists. Consequently any two cross-row averages, even on opposite sides, differ by o(D). More generally their normalized uniform laws on the exact labels differ in total variation by o(1), by the same deletion count.

Let b be the centroid of P, and write p'=p−b, q'=q−b. The average over p in P of |q−p|² is |q'|² plus the mean of |p'|², which does not depend on q. Thus the full oscillation of |q'|² on Q is o(D). Let γ be its average. As t=diam(P) tends to zero and |p'|≤t, the exact identity
~~~text
|p−q|² − γ = (|q'|²−γ) + |p'|² − 2 p'·q'
~~~
implies D≤o(D)+t²+4t, since |q'|≤1. In particular D=O(t), the squared radial oscillation is o(t), and |q'|→R uniformly. Taking square roots at R>0 proves that the radial width itself is o(t).

## 3. Normalize the inner cluster and compare both kinds of pins

The last identity yields the uniform approximation
~~~text
(|p−q|² − γ)/t = −2 ((p−b)/t)·(q−b) + o(1).
~~~
All these values lie in a common bounded interval. The total variation result for exact row laws survives the common rescaling by γ and t. For pins p in P the second moments of the rescaled cross law are therefore equal up to o(1), uniformly. Using the approximation and the uniform arclength limit of Q, these second moments equal
~~~text
2 R² |(p−b)/t|² + o(1),
~~~
uniformly: only the three entries of the second-moment matrix of q−b enter, and |(p−b)/t|≤1. It follows that the norms of all normalized p have oscillation o(1). Since their diameter is one, every limiting common radius is at least 1/2.

Take any subsequential weak limit τ of the normalized P points; after a further subsequence their common radius converges to some ρ≥1/2. The limit τ is supported on that circle. For each unit direction u, choose pins q from Q with q−b→Ru. The rescaled cross law at q tends to the distribution of −2R u·X with X of law τ. The total variation comparison implies that this law is independent of u. Therefore the characteristic function of τ depends only on the norm of its argument. Uniqueness of characteristic functions implies rotational invariance, so τ is uniform arclength on its circle. The diameter of this support is at most one, since all the approximating sets have diameter one. Hence ρ=1/2. The same reasoning on all subsequences shows empirical convergence, and uniform radial concentration together with full limiting support gives Hausdorff convergence.

**Gap.** This is a two-scale rigidity statement, not an exclusion of the equality regime or a solution to #657. The proof controls the outer radial error compared with t, not compared with 1/n or t/n. Weak uniformity of the inner angles does not give regular angular spacing. The next issue is whether the same exact cross labels can coexist with scalene triples once the two scales are tied this tightly.

The [supporting checker](verify_nested_circular_rigidity.py) tests the finite deletion and centroid identities exactly and checks the circular projection moment on staggered polygon models. The polygons deliberately do not satisfy the isosceles-free requirement.
