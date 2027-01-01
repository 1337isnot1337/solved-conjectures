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

## Monochromatic forests

With nine colours in three dimensions or thirteen in four, [robust finite tests](sparse/README.md) force monochromatic induced trees of prescribed size and degree even if some points are left blank. For measurable colour classes, [a single infinite tree](sparse/trees.md) contains every countable forest, and a measurable set of possible roots has positive lower Banach density. These are applications of the bounds above.

## Spheres of varying radius

For unit chord length, a measurable colouring of a two-sphere of radius $`r>1/\sqrt3`$, $`r\ne1/\sqrt2`$, needs at least six colours. **Exactly six suffice for $`1/\sqrt3\lt r\le\sqrt3/2`$ with the same exception.** The lower bound permits a null set of uncovered points. At the excluded radius $`1/\sqrt2`$ four suffice. At $`1/\sqrt3`$ the [answer to Malen’s question](https://github.com/1337isnot1337/solved-conjectures/blob/a85ed7afbdaf976f3300a12fa4ff9cdced38221f/research/malen-five-sphere/proof.md) gives exactly five.

1. [The first range of angles](radii.md) uses a separating set in a thin band and the possible changes of the two traces along a circle. At rotation order five the opposite pole supplies an obstruction. Section 6 checks the classical upper bound including the right endpoint. [Exact arithmetic](verify.py).
2. [The exceptional angles](rotations.md) admit genuine two-colourings on individual circles. Comparing nearby circles and varying the heights of two strips removes these exceptions.
3. [Obtuse steps](obtuse.md) cover the smaller radii above the five-colour example. On a square of interfaces, two diagonal pairs cannot occur at nearly opposite longitudes. On a pentagon the two sides would have to alternate around an odd cycle.
4. [Three-spheres](three-spheres.md) need at least ten measurable colours for every $`r>1/\sqrt2`$. A choice of side reduces the number of possible exceptions to eight. No cycle of triangles with all edges shorter than a quarter-circle can carry odd degree on so few vertices. Section 5 gives the higher-dimensional spherical corollary.

**Verification.** The two-sphere results use measurability. The geometric lower bounds are written proofs with finite checks. The forest applications include [Lean checks of graph arguments](sparse/audit.md). The written proofs have author review only, with no independent mathematical review or external refereeing.
