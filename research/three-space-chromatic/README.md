# Unit-distance colourings in three and four dimensions

Every colouring of Euclidean three-space separating points at distance one uses at least **ten colours**. In four-space it uses at least **fourteen colours**. Both lower bounds apply to arbitrary colourings. Both are **partial results** on the respective Hadwiger–Nelson problems. The exact chromatic numbers remain open.

## Three dimensions

[Proof of the lower bound of ten](ten.md) · [Sources and author audit](ten-sources.md) · [Finite checks](check_ten.py) · [Issue 1688](https://github.com/1337isnot1337/solved-conjectures/issues/1688)

The proof starts with a hypothetical nine-class covering up to volume zero. The set of points where a two-dimensional obstruction can persist is totally disconnected. To localize the obstruction, record the degrees of sphere maps modulo two, separating a colour into parts by unit spheres about density points. Locally, at most two critical points can share the same record for a colour. This forces an isolated obstruction. A cover of a separating set in a thin spherical shell rules it out.

The supporting arguments are arranged in the following order.

1. [The unit two-sphere needs six measurable colours](sphere.md). Two poles rule out accumulation of cyclic interfaces. At a pentagonal interface the signs would have to change too often in one angular step. [Sphere sources](sources.md) · [Checks](verify.py).
2. [Area gap and spatial overlap](consequences.md). The [projection argument](projections.md) explains the regularity of plane integrals used in the localization.
3. [Closure and degree arguments](closures.md) for regions with at most six supports. The [separating shell](seven.md) rules out the octahedral case. [Checks](check_closures.py).

## Four dimensions

[Proof of the lower bound of fourteen and author audit](fourteen.md) · [Small-sphere sources](four-sources.md) · [Reflection checks](check_four_space.py) · [Graph and area checks](check_ten.py) · [Issue 1701](https://github.com/1337isnot1337/solved-conjectures/issues/1701)

The [first step](four-space.md) excludes five measurable colours on the two-sphere of radius $`\sqrt3/2`$. Two reflections put a forbidden chord between points of the same forced colour. The [next step](fourteen.md) uses this result to adapt the three-dimensional argument to the unit three-sphere. It gives ten measurable colours there, and the spatial inequality of [Pokutta](https://lemmata.iol.berlin/three-space-color-bounds) gives fourteen colours in four-space.

## Spheres of varying radius

[Six colours on two-spheres](radii.md) · [Sources and author checks](radii.md#7-sources-scope-and-author-checks) · [Exact arithmetic](verify.py)

For $`r>1/\sqrt2`$, let $`\theta`$ be the angle of a unit step on the circle of neighbours at distance one. When $`\theta/\pi`$ is irrational or the rotation has odd order, six measurable colours are necessary. For $`r\le\sqrt3/2`$ under these hypotheses, six suffice. The argument uses a separating set in a thin band, the possible changes of the two traces along the circle, and both poles when the rotation has order five.

**Verification.** The two-sphere results use measurability. No Lean formalization of the new arguments. The written proofs and finite checks have author review only, with no independent mathematical review or external refereeing.
