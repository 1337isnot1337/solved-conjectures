# Interior defect loops need enough contacts to pin rigid-body motions

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Strengthens the [pure-stretch cycle obstruction](two-defect-paths-and-stretch-forest.md) to quantitative cut and direction conditions.

## A cut that pins an interior body has at least four struts

Let $`X`$ be an exact optimizer at an order with finite multiplicity. Take any nonempty set $`S`$ of points strictly interior to its hull, leaving $`X\setminus S`$ fixed. A *strut* here is simply an exact unit contact. If $`|S|=1`$, at least three struts leave $`S`$. If $`|S|\ge2`$, at least four struts leave $`S`$. More strongly, the outgoing force and torque rows must positively span a three-dimensional space in the latter case.

In fact, restrict to rigid-body infinitesimal velocities on $`S`$, $`v(p)=a+\omega Jp`$, where $`a`$ is a planar translation, $`\omega`$ is a rotation rate and $`J`$ is rotation through 90 degrees. The parameter-to-velocity map is injective if $`|S|\ge2`$, by subtracting the velocities of two distinct points. For each outgoing contact $`pq`$, $`p\in S`$, $`q\notin S`$, the half-derivative of squared distance along these velocities is
```math
(a,\omega)\ \longmapsto\ (p-q)\cdot a+\omega\det(p,p-q).
```
Internal and wholly fixed contacts have derivative zero. Every vector satisfying all the outgoing nonnegative inequalities therefore gives an exact packing motion by taking $`p\mapsto p+\tau v(p)`$ for small positive $`\tau`$. For each contact, the squared distance has nonnegative linear coefficient and nonnegative quadratic coefficient. Every noncontact remains separated for small $`\tau`$ by its strict slack. The moved points stay inside the fixed convex hull, so all pairs still have distance at most the original diameter, and a fixed hull pair retains that diameter. A nonzero velocity produces infinitely many placements and hence infinitely many isometry classes (the fixed hull has only finitely many symmetries). Thus the nonnegative cone of the rows is zero, which is equivalent to their positive span being all of the dual space. In three dimensions at least four rows are required. For a singleton use only translation, with the same proof in two dimensions.

If a set of interior vertices is partitioned into $`k`$ nonsingleton bodies and $`l`$ singletons, apply independent rigid infinitesimal motions to the bodies and translations to the singletons. The same argument shows that the contacts between different parts or going to the fixed complement provide positively spanning rows in dimension $`3k+2l`$; in particular there must be at least $`3k+2l+1`$ such contacts if $`k+l>0`$. The individual parts need not be intrinsically rigid: restricting to these velocity fields is only a sufficient test for finding motions.

For an exactly four-strut cut of a nonsingleton body, the rows must have rank three and a unique positive dependence up to scale. Their force vectors cannot lie in a closed semicircle, and the four contact lines cannot be concurrent (rotation about the common point would annihilate all the rows). For example, if the signed force directions are exactly $`u,-u,v,-v`$ for nonparallel unit vectors $`u,v`$, then the two opposite pairs' signed torque differences
```math
\det(p_{u}-p_{-u},u),\qquad \det(p_v-p_{-v},v)
```
must be nonzero and have opposite signs. Indeed force balance makes the two coefficients within each opposite pair equal, and their positive weighted torque sum must vanish; if both torque differences vanish, the span has dimension at most two. This is a directional test, not an exclusion of every four-strut cut.

## Consequence for near-triangular defect graphs

Use the embedded dual of an interior approximate triangular-lattice patch as in the [two-path note](two-defect-paths-and-stretch-forest.md), with every contact from a vertex enclosed by a dual cycle represented by a nearest-neighbor reference edge. Retain dual crossings at stretched edges and at exact unit edges whose class differs from a chosen crystalline class. No crossed edge of the second kind ceases to be a contact.

A simple cycle of retained dual edges entirely inside the patch separates a nonempty set of primal sites from the rest, with exactly the crossed reference edges between the two sides of the cut. The actual unit contacts across it are precisely its off-class unit crossings, not its stretched crossings. By the rigid-body cut theorem:
- any such cycle enclosing a single site has at least three off-class unit crossings;
- any such cycle enclosing two or more sites has at least four.

In particular contract each tree component of the internal stretched-edge dual forest to a vertex, keeping the off-class unit dual edges and ignoring crossings to the exterior. The resulting embedded multigraph has no loops or parallel edges. A loop or a two-edge cycle would lift to an internal simple cycle with respectively one or two off-class unit crossings: expand each contracted vertex along the unique path in its tree between its two incidences, length zero if they are at the same triangle. Paths in distinct trees are disjoint. This contradicts the bounds above. The same lifting argument shows that every triangle in the contracted graph encloses, in its lifted form, exactly one lattice site, with exactly three contacts across that cut.

This rules out a defect path returning around an interior body with only one, two, or three off-class brakes. It does not forbid configurations with a connected network of many four-strut or larger cuts, or bound the number of narrow five-way faces in an exact optimizer. No claim about the full conjecture is made.
