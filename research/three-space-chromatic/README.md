# Six measurable colours are necessary on the unit sphere

**Partial result for the three-dimensional Hadwiger–Nelson problem, [issue #1688](https://github.com/1337isnot1337/solved-conjectures/issues/1688).** Five independent Borel sets cannot cover almost all of the unit sphere in three-space, with chord length one forbidden. In particular

```math
 \chi_{\mathrm m}(S^2)\ge 6 .
```

The [proof](sphere.md) builds on [Pelleriti's work on nine colours in space](https://lemmata.iol.berlin/three-space-nine). Two new arguments remove the restriction that no circle sees every colour. First, common neighbours of two poles rule out accumulation of cyclic interfaces. Second, at a pentagonal interface the associated five signs would have to change at least twice on average in one unit step. The actual average is strictly less than two.

The [consequences](consequences.md) include a uniform positive uncovered area fraction for five colours on spheres with radius near one. In a hypothetical nine-class spatial palette every fourfold overlap is negligible at the scale of the persistent triples. The triples cannot contain the boundary of a tetrahedron.

The unrestricted ten-colour bound in space, the exact value in space and the six-colour lower bound for arbitrary colourings of the sphere are not proved here. [Source and author review](sources.md) · [Finite checks](verify.py). No independent review or Lean proof of these arguments.

The [research note on projections](projections.md) gives further geometric restrictions in any rescaling limit of a hypothetical nine-class palette. The link from integral persistence to connected pieces in those limits is open.

The [six-closure theorem](closures.md) puts a point in at least six essential supports in every closed unit cube. If no seven supports meet there, an octahedral pattern with three separated classes on the sphere is necessary. The unrestricted ten-colour bound remains open.
