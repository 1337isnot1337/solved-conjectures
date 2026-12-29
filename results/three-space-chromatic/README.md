# Unit-distance colourings in three and four dimensions

Every colouring of Euclidean three-space separating points at distance one uses at least **ten colours**. In four-space it uses at least **fourteen colours**. Both lower bounds apply to arbitrary colourings. Both are **partial results** on the respective Hadwiger–Nelson problems. The exact chromatic numbers remain open.

## Three dimensions

**Another proof of the same lower bound.** [Ali Uyar, version 2, Theorem B](https://www.aliuyar.dev/papers/math/chromatic-number-r3-at-least-10.pdf?v=6196c968#page=2), excludes nine measurable independent sets covering almost all of three-space and applies a transfer theorem to arbitrary colourings. His manuscript and the [source note here](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/three-space-chromatic/ten-sources.md) both bear the date 12 December 2026. [Uyar’s account](https://www.aliuyar.dev/math/chromatic-number-r3-at-least-10/) separates the Lean-checked density bound in Theorem A from the geometric proof of Theorem B.

[Proof of the lower bound of ten](ten.md) · [Sources and author audit](ten-sources.md) · [Finite checks](check_ten.py) · [Issue 1688](https://github.com/1337isnot1337/solved-conjectures/issues/1688)

The proof starts with a hypothetical nine-class covering up to volume zero. The set of points where a two-dimensional obstruction can persist is totally disconnected. To localize the obstruction, record the degrees of sphere maps modulo two, separating a colour into parts by unit spheres about density points. Locally, at most two critical points can share the same record for a colour. This forces an isolated obstruction. A cover of a separating set in a thin spherical shell rules it out.

The supporting arguments are arranged in the following order.

1. [The unit two-sphere needs six measurable colours](sphere.md). Two poles rule out accumulation of cyclic interfaces. At a pentagonal interface the signs would have to change too often in one angular step. [Sphere sources](sources.md) · [Checks](verify.py).
2. [Area gap and spatial overlap](consequences.md). The [projection argument](projections.md) explains the regularity of plane integrals used in the localization.
3. [Closure and degree arguments](closures.md) for regions with at most six supports. The [separating shell](seven.md) rules out the octahedral case. [Checks](check_closures.py).

## Four dimensions

[Proof of the lower bound of fourteen and author audit](fourteen.md) · [Small-sphere sources](four-sources.md) · [Reflection checks](check_four_space.py) · [Graph and area checks](check_ten.py) · [Issue 1701](https://github.com/1337isnot1337/solved-conjectures/issues/1701)

The [first step](four-space.md) excludes five measurable colours on the two-sphere of radius $`\sqrt3/2`$. Two reflections put a forbidden chord between points of the same forced colour. The [next step](fourteen.md) uses this result to adapt the three-dimensional argument to the unit three-sphere. It gives ten measurable colours there, and the spatial inequality of [Pokutta](https://lemmata.iol.berlin/three-space-color-bounds) gives fourteen colours in four-space.

**Verification.** The two-sphere results use measurability. No Lean formalization of the new arguments. The written proofs and finite checks have author review only, with no independent mathematical review or external refereeing.
