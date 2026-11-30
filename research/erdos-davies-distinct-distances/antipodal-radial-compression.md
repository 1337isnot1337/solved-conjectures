# Near-diameter rows compress radial spread inside narrow angular clusters

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). No resolution is claimed.

Normalize an isosceles-free n-point set to diameter one and centroid zero. Put s = Δ−(n−1), δ = (s+1)/n, and let R be the root mean squared radius. Consider a sequence with δ→0. The [row-sum theorem](self-pin-angular-moments.md) gives a uniform radial error O(δ) and R→1/2. Write e = √δ and b = (δ log(2/δ))^(2/3).

**Theorem.** There is a subset of n−o(n) good pins p such that for every q in the original set with circular angular separation α between p and q at most e,
~~~
||p|−|q|| ≤ C(δ^(3/2) + e α).
~~~
Consequently, all but o(n) points can be covered by o(n) polar boxes of angular width o(δ) and radial width O(δ^(3/2)). These boxes have Euclidean diameter o(δ), even if the original annulus only has thickness O(δ).

## 1. Most pins have a normal-sized pocket opposite them

Let μ be the empirical law of the arguments, λ be uniform arclength in radians, and B = μ * μ̃ the circular difference law, with μ̃ the reflected law. The [distance distribution proof](palette-distribution-rate.md#2-squaring-the-moments-controls-the-pairs) gives arc discrepancy O(b) for B, with b=o(e). For a fixed constant c>0 write r=ce. For x on the circle let f_r(x) be μ([x−r,x+r]) divided by λ([−r,r]). Its λ-mean is 1. Its variance in λ is O(b/r): by Fubini, the second moment is the integral against B of the autocorrelation of the normalized arc indicator, with arclength-normalized convolution. This autocorrelation is a tent function, of peak π/r and total variation 2π/r for small r. Its integral against λ is 1. By the arc discrepancy bound the difference of its integrals against B and λ is O(b/r), either by layer cake on its concentric arc superlevel sets or by variation. The argument includes atoms of B.

We need concentration at centers sampled from μ shifted by π, rather than from λ. Partition the circle into equal cells of size between r/20 and r/10. A cell containing a center x with μ([x−r,x+r]) less than half its uniform prediction consists entirely of centers y with μ([y−0.9r,y+0.9r]) below 5/9 of its uniform prediction. Likewise, if the original count exceeds twice its prediction then all y in its cell have μ([y−1.1r,y+1.1r]) above 20/11 of its prediction. The two λ-variance bounds imply that such cells collectively have λ-mass O(b/r). The number of bad cells is O(b/r²). On the other hand, the sum of squared masses of all cells under the shifted law is O(r+b), since two independent draws in the same cell have angular difference of magnitude at most r/10. Cauchy–Schwarz bounds the shifted μ-mass in the bad cells by O(√(b/r))=o(1).

Apply this at r=e and at a fixed sufficiently large multiple of e. All but o(n) pins then have Ω(ne) points within angle e of their antipode and at most O(ne) within the larger arc. Increasing the fixed multiple if needed does not affect the argument.

## 2. Compare a truncated row before and after turning the pin

Write x for a good pin and y for any point at angular separation α≤e from it. Rotate y at fixed radius to a virtual point y' with the same argument as x. Radii of x, y, y' are within O(δ) of R. Compare rows using
~~~
T(d) = max(d − (2R−Lδ), 0),
~~~
where L is a sufficiently large fixed constant. Its range on all actual or virtual rows in this argument is O(δ), by the sum-of-radii upper bound. Including the self-distance, two actual pinned rows contain n distinct labels each and miss exactly s labels of the same global list. Therefore |sum T(|x−z|)−sum T(|y−z|)| = O(sδ), with sums over z in the set.

Whenever T is positive along the rotation from y to y', the angle from the moving pin to z is within O(e) of π. Indeed, for squared distance the deficit from the squared sum of radii is 2 r_pin r_z (1+cos β), where β is the separation. The positive-part threshold forces that deficit to be O(δ). Because the whole turn has length at most e, every z that is active anywhere along it lies within a fixed multiple of e of the antipode of x. By goodness there are O(ne) such z. At an active point the angular derivative of distance has magnitude r_pin r_z |sin β|/d = O(e). Integrating along the turn, on which the positive-part function is Lipschitz and piecewise differentiable, the change in the sum is O(ne² α).

Next move from radius |x| to radius |y'| while staying on their common ray. The summand is nondecreasing in the pin radius: whenever the summand is positive, z is nearly antipodal, and the radial derivative (r_pin−r_z cos β)/d is positive. For every z within e of the antipode of x the distance is at least 2R−O(δ) at every intermediate radius. With L large enough the test is strictly active on this arc, and the radial derivative is bounded below by an absolute positive constant. Goodness supplies Ω(ne) such terms. Consequently the absolute row-sum change during the radial move is at least c₀ne ||x|−|y'||. The triangle inequality through the two moves yields
~~~
||x|−|y|| ≤ O(sδ/(ne) + e α) ≤ O(δ^(3/2) + e α),
~~~
as required.

## 3. Apply the earlier angular cover

The [short-angle crowding theorem](short-angle-thickness-gain.md) applied with h a sufficiently large constant times δ covers all angles by o(n) arcs of length o(δ), after a constant rescaling of the radius. Retain arcs containing good pins and choose one such pin in each retained arc. The theorem bounds the radial spread of every point in that arc by O(δ^(3/2)), even if not good itself. The retained arcs cover all good pins. This gives the polar boxes and the asserted Euclidean cover.

**Gap.** A cover by o(n) small boxes does not control the angular spacing, internal point counts, or shapes of the boxes. The diameter test alone cannot turn the boxes into a regular grid or show that the underlying annulus globally has thickness o(δ). It gives local radial spread in terms of angular separation, not radial constancy around the full circle.

The [supporting checker](verify_antipodal_compression.py) verifies the exact discrete tent-correlation identity and the short-scale radial estimates on rational examples.
