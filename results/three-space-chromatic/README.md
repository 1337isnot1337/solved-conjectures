# Unit-distance colourings in three and four dimensions

Every colouring of Euclidean three-space separating points at distance one uses at least **ten colours**. In four-space it uses at least **thirteen colours**. Both lower bounds apply to arbitrary colourings. Both are **partial results** on the respective Hadwiger–Nelson problems. The exact chromatic numbers remain open.

## Three dimensions

[Proof of the lower bound of ten](ten.md) · [Sources and author audit](ten-sources.md) · [Finite checks](check_ten.py) · [Issue 1688](https://github.com/1337isnot1337/solved-conjectures/issues/1688)

The proof starts with a hypothetical nine-class covering up to volume zero. The set of points where a two-dimensional obstruction can persist is totally disconnected. To localize the obstruction, record the degrees of sphere maps modulo two, separating a colour into parts by unit spheres about density points. Locally, at most two critical points can share the same record for a colour. This forces an isolated obstruction. A cover of a separating set in a thin spherical shell rules it out.

The supporting arguments are arranged in the following order.

1. [The unit two-sphere needs six measurable colours](sphere.md). Two poles rule out accumulation of cyclic interfaces. At a pentagonal interface the signs would have to change too often in one angular step. [Sphere sources](sources.md) · [Checks](verify.py).
2. [Area gap and spatial overlap](consequences.md). The [projection argument](projections.md) explains the regularity of plane integrals used in the localization.
3. [Closure and degree arguments](closures.md) for regions with at most six supports. The [separating shell](seven.md) rules out the octahedral case. [Checks](check_closures.py).

## Four dimensions

[Proof of the lower bound of thirteen](four-space.md) · [Sources and author audit](four-sources.md) · [Finite checks](check_four_space.py) · [Issue 1701](https://github.com/1337isnot1337/solved-conjectures/issues/1701)

The proof excludes five measurable colours on the two-sphere of radius $`\sqrt3/2`$. Two reflections put a forbidden chord between points of the same forced colour. The comparison inequalities of [Pokutta](https://lemmata.iol.berlin/three-space-color-bounds) then give a lower bound of nine measurable colours on the unit three-sphere and thirteen colours in four-space.

**Verification.** The two-sphere results use measurability. No Lean formalization of the new arguments. The written proofs and finite checks have author review only, with no independent mathematical review or external refereeing.
