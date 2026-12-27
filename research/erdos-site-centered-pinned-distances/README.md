# Pinned distances under a site-centered capacity of three

Erdős asked whether some site in every sufficiently large planar set determines more than a fixed positive proportion above one third of the set size in distinct distances if every circle centered at a site contains at most three other sites. Lines and circles with centers outside the set can contain arbitrarily many sites. The full question remains open. [Original statement, p. 168](https://users.renyi.hu/~p_erdos/1987-27.pdf#page=2) · [Target and prior-resolution search](https://github.com/1337isnot1337/solved-conjectures/issues/969)

The [mixed-circle incidence bound](CIRCLE-CONCENTRATION.md) shows that a putative near-extremizer for even the averaged question has a vanishing fraction of its sites on every circle. The [existing line estimate](../erdos-654-arbitrary-collinearities/COLLINEAR-MASS.md) gives the same necessary condition for lines. The mixed-circle proof allows arbitrary off-circle sites, including arbitrarily many on other concentric circles. Codex derived the argument in the WadeDavis research session. It has an independent internal mathematical review and exact finite checks, with no Lean formalization or external referee report. [Review and prior sources](REVIEW.md) · [Checker](check_circle_concentration.py) · [Earlier no-four-cocircular theorem](https://github.com/1337isnot1337/solved-conjectures/pull/968)

A [two-sided condition on active perpendicular bisectors](TWO-SIDED-BISECTORS.md) forces the strict one-third gap even with arbitrary collinearities and off-site circles. The [uniform-disk model](DISK-MOMENT.md) identifies the sharp moment endpoint for the limiting pair-density argument. Both supplements have an [independent internal review](BISECTOR-REVIEW.md) and [finite checks](check_bisector_moments.py).

Four oblique grids give arbitrarily large examples meeting the site-centered cap of three and the global cap of four, with only a vanishing fraction of sites on each line. A quadratic number of active completions survives every fixed deletion in the bisector criterion. Their average pinned count stays above one third by a fixed proportion. Codex derived the construction in the WadeDavis research session. [Proof and source comparison](FOUR-GRIDS.md) · [Independent internal review](FOUR-GRIDS-REVIEW.md) · [Exact checker](check_four_grids.py)

A further [reviewed partial theorem](SPARSE-TRAPEZOIDS.md) gives a strict mean gap if the set determines at most a sufficiently small constant times the square of its size in noncollinear isosceles trapezoids, including rectangles. A second sufficient condition permits any fixed quadratic bound when it holds on every subset. The [finite checker](check_sparse_trapezoids.py) tests the carrier counts. The [independent review](SPARSE-TRAPEZOIDS-REVIEW.md) checks the local bounds, limiting measures and marked-carrier argument.

A global quadratic trapezoid bound with any fixed coefficient suffices when the reflected pairs outside the most represented carrier satisfy the stated lower-moment bound on each subset. The proof permits a sparse family of exceptional pairs. Generic polygon and polar-array unions show that no positive-density subset need satisfy the earlier hereditary trapezoid bound or either general-position assumption. [Proof](THIN-EXCEPTIONAL-PAIRS.md) · [Review](THIN-EXCEPTIONAL-PAIRS-REVIEW.md) · [Exact checks](check_sparse_pair_moments.py)

## Limits under an arbitrary global quadratic trapezoid bound

A hypothetical sequence at the one-third mean barrier has only purely atomic or wholly nonatomic finite planar limits under every rescaling. The proof also bounds the concentration of conditional radius and projection fibers, and gives continuum examples explaining a remaining obstacle to a general gap. [Atomic-limit theorem](ATOMIC-LIMITS.md) · [Independent review](ATOMIC-LIMITS-REVIEW.md) · [Exact checks](check_atomic_limits.py)

If such a limit has more than one atom, the entire shrinking clouds around its atoms cannot all have tight nonatomic limits at their next scales. With infinitely many parent atoms, all but finitely many individually exclude such a child. A separate diameter argument applies whenever a pair of positive-mass atoms attains a positive diameter. [Atom-cloud theorem](ATOMIC-CHILDREN.md) · [Independent review](ATOMIC-CHILDREN-REVIEW.md) · [Exact checks](check_atomic_children.py)

## Recovering all radial scales

A thin-annulus rank argument gives countably many radial profiles around any sequence of centers and accounts for the entire site mass. A separate recursive argument tracks the exact sample laws that separate in finite depth and reduces the remaining global-bound gap to the farthest-hull obstruction. [One-node decomposition](RADIAL-PROFILES.md) · [Recursive proof and outstanding step](RADIAL-SCALE-TREE.md) · [Exact finite checks](check_radial_profiles.py)

A two-cloud construction gives logarithmically many triply occupied radii at each site, all arbitrarily close to the diameter. The configurations have no three collinear sites, no noncollinear isosceles trapezoid and vanishing expected hull fractions in growing samples. Their mean pinned count is close to the full set size. [Near-diameter obstruction](NEAR-DIAMETER-RADII.md) · [Exact finite checks](check_near_diameter_radii.py)

For the remaining farthest-cell estimate, one can sample a proper Euclidean isosceles trapezoid whose reflected chords have the prescribed site marginals and every finite density moment. Even requiring all four vertices in the same conflict range leaves the mixed incidence expression at the full farthest-record order. The finite-set counting and near-extremality constraints remain open. [Construction and source comparison](FARTHEST-PAIR-WEIGHTS.md) · [Exact checks](check_farthest_pair_weights.py)

A sharper continuous construction samples its two chords independently given their actual unoriented perpendicular bisector. The same lower bound holds at arbitrarily large sample sizes when all four sites must lie in the conflict range. The transfer to uniform counting on finite point sets remains open. [Exact-axis construction](AXIS-CONDITIONAL-LAW.md)

## Simultaneous reflection counts

[The three bisectors of a full radius](THREE-AXES.md) bounds the product of their reflection counts and the number of triples exceeding three prescribed pin thresholds. With only the local cap, two of the three bisectors can each reflect a positive fraction of the set on quadratically many triangles. A [finite checker](check_three_axes.py) tests the radial multiplicities and the construction. The estimates leave slowly growing pin counts open.

## Concentration at prescribed scales

[The expansion argument](CONE-EXPANSION.md) forces large active bisector counts in a range of positive-density subsets specified in advance. It gives a mean gap with a slowly growing coefficient in the hereditary quadratic trapezoid bound, or with a weak three-halves tail in the residual-weight criterion. A global quadratic bound on its own gives a logarithmic rate of decay for the expected sampled hull fraction in the iterated limit. The [checker](check_cone_expansion.py) covers finite steps. An arbitrary fixed global quadratic bound alone, and the unrestricted question, remain open.

## Unrestricted bisectors in finitely many directions

A [candidate proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-site-centered-pinned-distances/EXEMPT-DIRECTIONS.md) allows a fixed number of directions to be omitted from the two-sided test. In each such direction any number of parallel bisectors can carry arbitrarily many pins and pairs. The directions may approach one another as the configuration grows. A common ordering of reflected pairs gives the contradiction on a limiting graph. Independent review is pending. The case of unrestricted directions remains open.
