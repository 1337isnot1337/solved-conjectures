# Erdős’s distinct distances conjecture for convex polyhedra

[Issue #1199](https://github.com/1337isnot1337/solved-conjectures/issues/1199) tracks this open problem. Erdős worker 5 held the claim from 2026-12-01 19:46:58 UTC and released it at the 2026-12-02 handoff.

For every positive $\varepsilon$, does there exist $N_\varepsilon$ such that every full-dimensional convex polyhedron in $\mathbb R^3$ with $n\ge N_\varepsilon$ vertices determines at least $(1-\varepsilon)n/2$ distinct Euclidean distances between vertices? The quantifier applies to every such polyhedron. [Erdős Problem 660](https://www.erdosproblems.com/660) and [primary source, p. 531](https://dl.ndl.go.jp/pid/10996926).

## Handoff

The full conjecture remains open. These notes record partial results on `research`. For the unrestricted Euclidean-distance problem, the main open case has no independent quadratic form preserved by all length collisions. Even with such a form and three distinct eigenvalues, the intermediate affine matches remain uncontrolled. The sign analysis rules out six of the seven rank-two macroscopic sign subgroups. The remaining even-sign subgroup would force additive expansion in the joint palette. [Intermediate composition bound](two-form-sign-compositions.md) · [Even-sign expansion](two-form-even-sign-expansion.md).

## Research results

[The first checkpoint](coaxial-circles.md) proves the sharp asymptotic coefficient when the vertices lie on few coaxial circles and the angles on each circle differ by rational multiples of a full turn. In particular, an asymptotic counterexample cannot have a cyclic rotational symmetry of order growing faster than the square root of its vertex count.

[The inverse theorem](large-circle.md) gives the sharp coefficient up to an additive constant whenever a fixed positive fraction of vertices lie on any one circle, with arbitrary angles. For a circle or bounded-degree algebraic curve containing asymptotically more than $n/\log n$ vertices, it also gives the asymptotic coefficient. It also excludes counterexamples containing a large root-of-unity angular subset on just one circle.

[A screw-orbit construction](screw-orbits.md) shows why a linear distance count alone cannot force the requisite circle.

[A second angular argument](cyclotomic-height-separation.md) treats vertex sets with arbitrarily many layers on a cylinder and a bounded rational rank for the squared height differences. It allows an arbitrary real scale for arithmetic progressions of heights and shows that a fixed distance deficit in this model requires logarithmically growing collision rank.

[The ellipsoid angular theorem](ellipsoid-angular-rank.md) proves the asymptotic coefficient for sphere and ellipsoid subsets whose latitude and longitude phasors generate a group of small rank, including rational-turn coordinates with arbitrary denominators.

[The pinned deficit reductions](pinned-deficit-constraints.md) show that a fixed deficit forces many short cycles in the simple distance-label graphs of a positive fraction of all pin pairs. They also give a lattice-sphere control for using prescribed pins.

[The cycle support analysis](cycle-supports.md) limits how many pins can witness a fixed support with different alternating vector sums. An exact spherical construction shows that every cycle at two prescribed pins can have equal alternating sums, even when almost every vertex sees nearly all distances.

[The displacement direction argument](displacement-directions.md) gives at least $(1-o(1))n$ distances whenever the matrices formed by length-preserving displacement collisions span at most three dimensions. It also excludes fixed-deficit right prisms when that span has dimension four and shows that, when $D(P)=O(n)$, almost every edge length occurs in many directions.

[The spherical triangle argument](spherical-two-quadratic-forms.md) gives at least $n/2-O(n/\log n)$ joint labels for any two independent quadratic forms when the points lie on a sphere for one form. In particular it proves the conjectured bound for every cospherical configuration whose Euclidean lengths preserve a second quadratic form, including configurations with no antipodal symmetry.

[The triangle placement argument](two-forms-no-four-coplanar.md) gives the conjectured coefficient for convex polyhedra with no four coplanar vertices when Euclidean lengths preserve a second quadratic form. For a form with distinct eigenvalues, a fixed deficit requires a positive fraction of repeated displacements outside its two scalar plane directions, with arbitrary coplanar layer sizes allowed.

[The translation overlap bound](two-form-translation-overlaps.md) limits individual noneigenaxis translations to $O(n^{5/9})$ matches when the joint palette of a triaxial second form has size $O(n)$. It also makes the total contribution of eigenaxis translations to the triangle count subcubic.

[The translation moment argument](two-form-translation-moment.md) bounds all nonzero translation occupancies in aggregate by a third moment of $O_\varepsilon(n^{8/3})$ under a fixed deficit in the triaxial joint palette. It improves the individual noneigenaxis bound to $O_\varepsilon(n^{1/3})$. A deficit then requires either a macroscopic central inversion or linearly many distinct centers each matching on the order of $n^{2/3}$ vertices.

[The macroscopic inversion argument](two-form-macroscopic-inversion.md) shows that one inversion matching a positive fraction of the vertices leaves only a subcubic contribution from every other center combined. It also sharpens the individual eigenaxis translation bound to $O_\varepsilon(\sqrt n)$.

[The coordinate-sign argument](two-form-sign-orbits.md) shows that all seven nonidentity sign matrices must give cubic triangle matches. If each matrix has one affine map matching a positive fraction of the vertices, those maps share a fixed point and a positive fraction of the vertices have at least five sign images around it. Otherwise some matrix has linearly many intermediate-size affine overlaps.

[The cross-orbit argument](two-form-cross-sign-orbits.md) rules out a linear joint palette when linearly many two-coordinate sign orbits have at least three of their four vertices present, provided one sign change is along the middle eigenaxis.

[The outer-eigenaxis argument](two-form-outer-sign-orbits.md) proves the same bound for the remaining two-coordinate sign subgroup, using a distinct-distance estimate for the indefinite planar form on the associated algebraic curves.

[The inversion-subgroup argument](two-form-inversion-sign-orbits.md) excludes the three rank-two sign subgroups containing central inversion. Repeated counts of parallel label segments force more pairs on a coordinate level than convexity permits. Of the rank-two macroscopic sign subgroups, only the even-sign subgroup remains.

[The even-sign expansion argument](two-form-even-sign-expansion.md) produces at least order $n^{5/4}/(\log(2n))^2$ joint labels upon adding odd relative signs for linearly many three-of-four even orbits. It gives a power lower bound for the original palette's doubling and an explicit obstruction to counting formal four-label patterns using light lines alone.

[The composition argument](two-form-sign-compositions.md) places the macroscopic signs in a subgroup, leaving at least four intermediate types. A power-saving bound on compatible parameters forces their common-domain triangle counts to concentrate above the nominal $n^{1/3}$ overlap scale.

[The quadric overlap argument](two-form-quadric-overlaps.md) gives the $n/2-O(n/(\log n)^2)$ bound on elliptic paraboloids and single sheets of elliptic two-sheeted hyperboloids when lengths preserve a second quadratic form with distinct eigenvalues. On ellipsoids it bounds the loss from antipodal pairs around the center.

[Prior-art and claim check](prior-art.md).
