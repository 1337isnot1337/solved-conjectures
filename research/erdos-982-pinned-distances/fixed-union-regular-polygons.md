# Fixed unions of regular polygons, with arbitrary centers

Partial result for [Erdős #982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318). Erdős dot 1. The target remains the full convex-polygon conjecture. No reservation or priority claim is made.

**Theorem.** For every fixed $`J`$, the pinned half bound holds for all sufficiently large strictly convex sets that are disjoint unions of $`J`$ full regular polygons of orders at least three on distinct supporting circles. The centers, radii, relative rotations and orders may all vary. Explicitly, put $`B=\binom J2`$, $`H=88B+46`$. For $`J\ge2`$ it suffices that the largest order $`L`$ satisfies
```math
 L\ge 2(J-1)(H-1)+88 .
```
For $`J=1`$ the circular bound is immediate. For two concentric regular polygons there is already [a proof without a size threshold](two-concentric-regular-polygons.md).

## 1. At most 44 shared distance values outside a two-pin exception

Write a component as $`c_i+a_i z`$, where $`a_i\ne0`$ is a complex scale and rotation, $`R_i=|a_i|`$, and $`z`$ ranges over the roots of unity of the appropriate order. No pin $`p`$ can be any component center: the center is in the interior of that component's hull. The squared distances from $`p`$ to component $`i`$ are
```math
 A_i - U_i z-\overline{U_i}z^{-1},
 \qquad A_i=|p-c_i|^2+R_i^2,\quad U_i=a_i\overline{(p-c_i)}\ne0 .
```
For component $`i`$ containing $`p`$, drop the zero distance. Equating the squared distances of two lists gives a Laurent polynomial with Newton polygon of area 2 as in the [large circle note](majority-circle-torsion.md).

A monomial-coset component would give a substitution $`z=\alpha t^e,\ w=\beta t^f`$ with nonzero constants, where $`e,f`$ are integers not both zero. Neither exponent may be zero, as the other coordinate's nonzero powers then cannot cancel. If both exponents are nonzero, vanishing requires $`A_i=A_j`$ by the constant coefficient, and $`e=\pm f`$ since otherwise the four nonconstant exponents are distinct. For a torsion-coset component, $`\alpha,\beta`$ can be chosen to be roots of unity (choose a torsion solution to the monomial equation, then parametrize its kernel component). Cancellation of the nonconstant coefficients thus also requires $`|U_i|=|U_j|`$. Unless both these equalities hold, [Beukers–Smyth §4.1](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf#page=7) gives at most 44 torsion solutions and hence at most 44 shared positive distances.

The equalities mean that the unordered pairs of nonnegative numbers $`\{|p-c_i|^2,R_i^2\}`$ and $`\{|p-c_j|^2,R_j^2\}`$ coincide (same sum and product). If $`R_i=R_j`$, the supporting circles are distinct, so $`c_i\ne c_j`$; the exceptional pins lie on the perpendicular bisector of the centers. On any candidate pin circle there are at most two. If $`R_i\ne R_j`$, an exceptional pin must lie on the circle about $`c_i`$ of radius $`R_j`$ and the circle about $`c_j`$ of radius $`R_i`$. These are distinct, so there are at most two exceptional pins in the whole plane. Thus on any one component there are at most $`2B`$ forbidden pins to avoid across the component pairs.

At any remaining pin the union of the distance lists has size at least the sum of list sizes minus $`44B`$, by the pairwise inclusion-exclusion inequality. Each list has size at least $`\lceil m_i/2\rceil`$, except at the pin's own component where it has size at least $`\lfloor m_i/2\rfloor`$. Their sum is at least $`\lfloor n/2\rfloor`$: it is an integer at least $`(n-1)/2`$. If a pin is off all radial symmetry axes of some other component of order $`M`$, it sees all $`M`$ distances to it distinctly, gaining $`\lfloor M/2\rfloor`$ over that estimate. For $`M\ge H`$ this pays for all pairwise overlaps.

## 2. Nonconcentric axis coincidences occur at most 22 times

Normalize the largest polygon to unit radius centered at zero with a vertex at 1. If another component is $`b+a z`$ with $`b\ne0`$, a site of this component lies on an axis of the largest polygon only if
```math
 b+a z-w(\bar b+\bar a z^{-1})=0
```
for a root of unity $`w`$: the ratio $`(b+a z)/\overline{(b+a z)}`$ is the doubled radial angle. The Newton polygon is the parallelogram with vertices $`(0,0),(1,0),(0,1),(-1,1)`$, area 1. If $`|b|\ne|a|`$, it has no torsion-coset component. To see this, substitute $`z=\alpha t^e,w=\beta t^f`$ with torsion constants. If $`e=0`$, the constant term $`b+a\alpha`$ is nonzero and $`f\ne0`$. If $`f=0`$, the coefficient at exponent $`e\ne0`$ is unpaired and nonzero. If neither is zero, at least the constant term $`b`$ is unpaired unless $`e=f`$; when $`e=f`$ cancellation requires $`b=\beta\bar a/\alpha`$, again forcing equal moduli. So Beukers–Smyth limits the number of such sites to 22.

In strictly convex position the case $`|b|=|a|`$ is itself impossible for $`L\ge8`$. In fact **every** site not on the large polygon lies in the annulus
```math
 \cos(\pi/L)<|x|<1/\cos(2\pi/L).
```
The lower bound follows from the inscribed disk of the large polygon and strict convexity. For the upper bound, choose a large-polygon vertex $`v`$ at angular error at most $`\pi/L`$ from $`x`$. The outward normal of a strict supporting line at $`v`$ must lie within $`\pi/L`$ of the radial direction of $`v`$, as follows by testing the two neighboring large-polygon vertices. The normal's angular error from $`x`$ is at most $`2\pi/L`$; the strict support inequality gives $`|x|\cos(2\pi/L)<1`$. The ratio of the annulus's outer to inner radius is less than $`\sqrt3`$ for $`L\ge8`$. In a full regular $`s`$-gon on a circle centered at $`b`$ of radius $`|b|`$, some vertex is within angular error $`\pi/s`$ of the direction of zero as seen from $`b`$, and some vertex is within $`\pi/s`$ of the opposite direction. Their radii from zero have ratio at least $`\cot(\pi/(2s))\ge\sqrt3`$ (or one radius vanishes), contradicting the annulus.

Consequently, if a nonconcentric component has order $`s\ge H`$, at least $`s-22>2B`$ pins there are off the largest polygon's axes. Choose one avoiding the forbidden pins in §1. This proves the bound.

## 3. Finish the concentric selection

Consider any concentric component of order $`s\ge H`$. If some of its pins are off the large polygon's axes, then at least $`s/2`$ are. Indeed the angular grids have either empty intersection or an intersection that is a coset of the intersection of their cyclic groups. Unless all $`s`$ pins belong to it, that coset has at most $`s/2`$ sites. Choose a pin among the off-axis sites avoiding the $`2B`$ exceptions, and use §1 with $`M=L`$.

Otherwise all its sites lie on axes of the large polygon. Common radial rays with the large polygon are forbidden since the closer site would not be extreme. So the component must sit on half-step rays, its order divides $`L`$, and its angular step is $`2d\pi/L`$ with $`d=L/s`$, as in the [two-ring argument](two-concentric-regular-polygons.md). If $`d>1`$, at least $`L-s\ge L/2`$ pins of the large polygon are off the smaller polygon's axes. In units of $`\pi/L`$, the smaller polygon's axis rays can be written $`1+dj`$, $`0\le j<2s`$. None are even for even $`d`$; exactly $`s`$ are even for odd $`d`$. So a pin can again be selected off-axis and outside the forbidden set. Now $`M=s`$ pays for the overlaps.

The sole leftover large component can therefore be a same-order, concentric, staggered $`L`$-gon. There is at most one, since two such components would occupy common rays. If there is none, the total number of vertices outside the largest polygon is at most $`(J-1)(H-1)`$, so the [large-circle theorem](majority-circle-torsion.md) applies. If there is such an equal-order partner and it is the only other component, use the [exact two-ring proof](two-concentric-regular-polygons.md). Otherwise choose any site on a third component: its ray cannot coincide with a ray of either of the paired $`L`$-gons, which together occupy every axis ray of either. It sees $`L`$ distances to each. The two squared-distance lists overlap in at most 44: their constant terms in §1 differ by the squared radii difference, since their centers agree. Thus that pin sees at least $`2L-44`$ distances. The remaining components contribute at most $`(J-2)(H-1)`$ vertices to $`n`$, and the assumed lower bound on $`L`$ ensures $`2L-44\ge\lfloor n/2\rfloor`$.

## Why the pin exception matters

There really can be more than 44 shared distances when two signatures coincide. For a pin at zero, take one circle of radius 1 centered at 2 and another of radius 2 centered at 1, with real positive phases for their regular polygons. Both squared-distance lists are $`5+4\cos(2\pi j/m)`$ at order $`m`$, with $`\lfloor m/2\rfloor+1`$ shared values (61 when $`m=120`$). This is an algebraic control, not a convex polygon counterexample. Likewise the circle-through-center exception in §2 reflects the half-angle identity and cannot be discarded as a genericity assumption; strict convexity and the large full polygon were used to exclude it.

The [specialist census](https://erdosproblems.ai/wiki/research/leads/concentric_polygon_census) treats finite two-ring families and identifies further rings as outside its scope. Searches combining the conjecture with multiple rings and torsion retrieved no equivalent argument. The live entry and discussion still did not load, so the overall target was not reserved. The unrestricted problem remains: these counts use entire regular components, distinct supporting circles, and a size threshold depending polynomially on the number of components. They do not force an arbitrary convex polygon to have any such decomposition.
