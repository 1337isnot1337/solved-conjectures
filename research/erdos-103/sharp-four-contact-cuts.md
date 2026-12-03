# Four-contact cuts are locally sharp and two-site cuts have an exact criterion

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This tests the sharpness of the [body-cut bound](body-wrench-cuts-and-dual-girth.md). The example below is a pinned unit packing, not an exact minimum-diameter optimizer.

## Boundary sites of a cut all need external contacts

Let $`S`$ be a nonempty subset of strictly interior sites of a finite-multiplicity optimizer, and hold every other site fixed. Every site $`p`$ of $`S`$ on the boundary of $`\mathop{\mathrm{conv}}S`$ has at least one outgoing unit contact. More precisely, for **each** unit supporting normal $`n`$ of $`\mathop{\mathrm{conv}}S`$ at $`p`$, at least one outgoing contact $`pq`$ has $`n\cdot(q-p)>0`$.

Indeed move just $`p`$ with velocity $`n`$. Every contact to a site of $`S`$ has nonnegative squared-distance derivative, as that site lies behind the supporting line. If the outgoing contacts also obeyed $`n\cdot(q-p)\le0`$, all those derivatives would be nonnegative too. The straight displacement is then exactly feasible for small positive time: the quadratic term in each squared distance is nonnegative, and slack pairs are unchanged in sign by continuity. The fixed hull preserves the original diameter, giving infinitely many companions, a contradiction. The same argument works if $`S`$ is collinear, with each of its sites regarded as a boundary site.

Therefore a four-contact cut can have at most four boundary sites of its own convex hull, counting collinear boundary sites as well. If a boundary site has only one outgoing contact, that contact must point strictly forward along *every* supporting normal at that site. In particular if all outgoing contacts of a nonsingleton $`S`$ are at only two of its sites, $`S`$ consists exactly of those two sites: a noncollinear hull has at least three boundary sites, and a collinear hull has every site on its boundary.

## An exact characterization for a pair with four outgoing contacts

Suppose $`S=\{p,q\}`$ has exactly four outgoing contacts. Each site must have total unit degree at least three, by testing the single-site motion. It follows that $`pq`$ is unit and exactly two outgoing contacts are incident to each site. With the outside sites pinned, define the force of a contact at a vertex $`p`$ with outside neighbor $`a`$ to be $`p-a`$.

The two-site pinned framework has zero infinitesimal strut cone if and only if the following holds: at each endpoint the two exterior forces are linearly independent, and their positive cone contains the unit vector directed from that endpoint toward the other endpoint in its interior.

Necessity follows from the five contact rows on the four independent velocity coordinates of $`p,q`$. A zero cone means these rows positively span the entire space. They then have a dependence with every coefficient positive: for example, the negative sum of all rows belongs to their nonnegative span, and one adds one to each coefficient. Equilibrium at $`p`$ says the two exterior forces with positive weights sum to a positive multiple of $`q-p`$, since the internal force on $`p`$ is $`p-q`$; similarly at $`q`$. The two exterior force vectors at an endpoint cannot be collinear in this situation. They are distinct unit directions; collinearity would make them opposite, their common line would have to be parallel to $`pq`$, and one of the external neighbors would coincide with the other endpoint of the internal unit contact.

Conversely take a positive force combination at each endpoint giving its inward unit vector (scale the two positive weights at each endpoint accordingly), and put weight one on $`pq`$. This balances every free site. If all five contact derivatives are nonnegative, their weighted sum is zero, so each is zero. At each endpoint the two exterior force vectors span the plane, which forces its velocity to be zero. Zero cone also implies local isolation among actual unit-separated placements with the pins fixed: a sequence of distinct nearby placements would, after normalizing displacements and passing to a subsequence, produce a nonzero first-order feasible velocity. This argument does not certify uniqueness elsewhere in the pinned feasible region.

## A planar triangular-lattice example achieves equality

Use $`p=(0,0)`$, $`q=(1,0)`$, with fixed pins
```math
(-1/2,\sqrt3/2),\quad (-1/2,-\sqrt3/2),\quad
(3/2,\sqrt3/2),\quad (3/2,-\sqrt3/2).
```
All six points are in the same unit triangular lattice, so are unit separated. The four outgoing contacts consist of the two left pins contacting $`p`$ and the two right pins contacting $`q`$. Every other pin-to-free separation exceeds one. The inward horizontal unit vector at each free site bisects its two exterior forces, making the cone criterion strict. Equivalently the left contacts require $`v_x(p)\ge\sqrt3 |v_y(p)|`$ and the right contacts require $`v_x(q)\le-\sqrt3|v_y(q)|`$; the internal contact requires $`v_x(q)\ge v_x(p)`$. The only possibility is zero. Both free sites lie strictly inside the rectangular pin hull, and all contacts are planar. Thus planarity, triangular-lattice proximity, and first-order pinning alone do not improve the four-contact bound.

The stronger boundary-site rule does constrain large regions isolated by a four-edge cut, but it does not rule out a dense network of such regions in an exact optimizer or prove the multiplicity conjecture.
