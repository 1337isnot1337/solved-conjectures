# Ulam's packing problem in three dimensions

Research for https://github.com/1337isnot1337/solved-conjectures/issues/3036,
rank 456 at https://www.proofatlas.ai/open-problems/#problem-ulam-packing-conjecture-for-the-ball.
The global question remains open. Does every convex solid in three
dimensions have supremal packing density at least $\pi/\sqrt{18}$ under
all Euclidean isometries? The inequality permits equality.

## A local bound from the principal radii

For a body of constant width two, let $d$ be one minus its volume
radius. Use probability area measure on the sphere of outer normals
and write $r_1,r_2$ for the two principal radii in normal coordinates.
The result at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/DEVELOPABLE.md>
gives absolute constants $\epsilon,c>0$ such that for $0<d\le\epsilon$
and

```math
\int_{S^2}|(r_1-1)(r_2-1)|\,d\sigma\le\epsilon
```

the double-lattice packing density is at least $(1+cd)\pi/\sqrt{18}$.
In particular, the closer of the two radii may vary from point to
point and only its mean absolute deviation needs to be sufficiently
small. This comparison uses the pointwise scalar inequality and
rank-one argument below, then applies developability in the limiting
tangent planes. It imposes no rotational symmetry.

## A constant-width body with an approximate axis of revolution

For a body of constant width two write $d$ for one minus its
volume radius. Remove the degree-one spherical harmonic from the
support function $1+f$ by translation. The argument at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/AXIS.md>
gives absolute $\epsilon,c>0$ such that if $0<d\le\epsilon$ and

```math
\int_{S^2}|(w\times u)\cdot\nabla f(u)|^2\,d\sigma(u)\le\epsilon d
```

for some unit vector $w$, then double-lattice packing density is
at least $(1+cd)\pi/\sqrt{18}$. The measure is normalized surface
area. In particular the bound holds for every body of revolution of
constant width two with sufficiently small positive deficit. This
includes bodies with arbitrarily fine angular variation along a
meridian.

The argument first reduces to six one-dimensional functions with
two contributions to the gradient energy. The shift estimates below
do not suffice pointwise for arbitrary assignments of those energies.
Averaging those estimates over the axis directions gives a contradiction
for every distribution of the energies with latitude. The final
inequalities are two polynomial tests in one variable. The proof
includes the integer weights and a rational arithmetic checker.
Item 14 below gives a different argument using conditional extrema
to obtain a stronger pointwise conclusion.

## Asymmetric bodies near the ball

The estimate at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/RADIAL.md
applies to every convex body sufficiently close to the ball after an affine
change. The lower bound for density relative to the ball is

```math
1+c\,d(K)-(1/2-\kappa)G(K),
```

for absolute positive constants $c$ and $\kappa<1/2$. Here $d(K)$ is the
relative symmetric difference from a nearest equal-volume ellipsoid, with
an infimum used in the definition. The quantity $G(K)$ is the relative
volume increase on replacing the body by its half difference body.
Section 6 proves the comparison with the ball if the odd part of the
support function satisfies a small curvature bound. The even part may
be nonsmooth. The sign in the remaining cases is open.

## What a counterexample would require

The argument at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/ROUGHNESS.md>
bounds the angular scale of the remaining obstruction. Normalize the
centroid, volume and second moments as in the radial estimate. Write $L$
for the mean absolute radial error from the unit ball and $F$ for its
odd part. Assume $L>0$.

If no double-lattice packing beats the sphere density by a fixed small
multiple of $L$, then $F$ must have integral norm at least $cL$ in the
band of spherical harmonics of degrees between $b/\sqrt L$ and
$A/\sqrt L$, for absolute positive constants $b,c,A$. At every fixed
separation between $\sqrt L$ and $\pi$, a positive fraction of direction
pairs must see differences of order at least $L$ in $F$. This gives the
desired density gain, for example, when a sequence of odd parts can be
approximated in integral norm to error $o(L)$ by polynomials of degree
$o(1/\sqrt L)$. This argument does not exclude the required oscillations.

## Constant width and dependence at six contacts

For bodies of constant width two, measure the volume-radius deficit
$d$ from the unit ball. If a sequence approaches the ball without a
positive first-order density gain in $d$, examine its odd support
function on the angular scale $\sqrt d$ and divide its values by $d$.
The following results concern the resulting random functions in the
six planes tangent at the oblique contacts of hexagonal close packing.

1. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/LIMIT.md>
   shows that their joint limit is stationary under simultaneous shifts
   coming from infinitesimal rotations. In almost every ergodic component,
   any two fields are independent. A planar estimate on the mean squared
   gradient forces at least two fifths of the components to have dependent
   fields. Every such component requires a relation among nonzero
   translation frequencies.
2. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/INCIDENCE.md>
   proves a rigidity lemma. For triples of directions in the stated
   general position, three measurable tangent vectors, each depending
   only on its own direction, can sum to zero on a set of rotations
   of positive measure only by vanishing almost everywhere on that set.
3. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/TRIPLE.md>
   applies the lemma to the possible translation frequencies. It gives
   independence of every three fields and raises the necessary proportion
   of dependent components to five eighths. Relations involving four or
   more directions remain possible.
4. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/FOUR.md>
   rules out many patterns of dependence. In a positive fraction of
   components, at least three distinct quadruples must be dependent.
   For every split of the six labels into two triples, one of those
   quadruples must contain an entire side of the split.
5. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/AVERAGES.md>
   proves weak continuity of a trilinear rotation average. It shows
   that the frequencies entering four-term relations come from
   countable lists depending only on the individual directions.
6. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/RIGIDITY.md>
   classifies these relations. A single vector from a fixed countable
   set in three-space must give all four frequencies by orthogonal
   projection followed by multiplication by the coefficients of the
   primitive relation between the four directions. The proof extends
   measurable functional equations on positive-measure sets of
   rotations to countably many analytic solutions on the whole group.
7. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/PHASES.md>
   separates the common frequencies from the remaining randomness.
   Once their phases at all six contacts are fixed, the fields in any
   quadruple are conditionally independent. The last section gives
   a necessary inequality on a compact abelian group. Whether that
   inequality can hold at the required gradient energy remains open.
8. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/TRANSFER.md>
   derives two estimates on the gradient energy in a component.
   To shift the contacts beyond the original rotation action, one
   conditions on the phases and on two more fields. Every summand
   in the resulting quadratic estimate then needs at most four
   fields in addition to the phase lists.
9. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/ENERGY.md>
   applies these shifts. The sum of the six mean squared gradients
   is at most $1224/91$ in almost every component. Averaging over
   rotations shows that the proportion of dependent components
   must be at least $103/133$.
10. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/SPLIT.md>
    gives probability greater than $1/12000$ for dependence between
    a triple forming one layer and a field from the other layer.
    The absolute coefficients in such a frequency relation must
    be $1,2,2,3$. These results leave open whether a limiting law
    meeting all the conditions exists.
11. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/SCALAR.md>
    treats three contacts whose two envelope values are determined by
    frequencies from the same line in three-space. In any such component
    outside a null set, the sum of the six mean squared gradients must
    be strictly below twelve, even with unrestricted fields at the other
    three contacts. The result on approximate axes above allows residual
    variation beyond the common line phases and uses an orientation
    average instead.

12. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/NIL-DRIFT.md>
    studies a rotation about a fifth contact acting on a quartet. A
    Fourier estimate on two-step nilsystems prevents two nontrivial
    vertical modes from contributing at the required common frequencies.
    In accounting for these frequencies it is important to keep track
    of the rational linear relations among the labels.
13. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/NIL-FIVE.md>
    uses this estimate and the Host–Kra structure theorem. After
    conditioning on the translation eigenfunctions of all six fields,
    any five fields have the product of their own conditional laws.
    The conditioning uses **all** marginal eigenfunctions. The
    classification in item 7 need not automatically apply to a
    relation of five frequencies.

14. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/POINT.md>
    handles scalar fields with a common projected direction at each
    contact. Taking a conditional supremum of a one-dimensional
    envelope gives an additional gradient estimate. A weighted
    combination of two contact inequalities now applies at every
    orientation. An integer calculation on four cones checks the
    remaining inequality in the projection entries.
15. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/RANK-ONE.md>
    allows a different line of variation in each tangent plane.
    Dependence of the contact values forces agreement on the
    projection of a common ambient direction at enough contacts
    to apply the previous estimate. Thus with positive probability
    at least one field must have gradients spanning its whole plane.
16. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/PLANE-SHIFTS.md>
    keeps the frequencies in a fixed plane through the origin.
    Conditional independence for any three fields permits a
    six-dimensional space of simultaneous shifts. This gives a
    projection bound and a sufficient test for a strict loss of
    gradient energy on passing to those frequencies. Whether a
    polynomial weight passes the test in that note is unresolved.
17. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/TILT.md>
    retains two complete fields. After conditioning near an
    extremum in the first one, a change of measure improves the
    estimate at the second in return for a covariance term at the
    other four. Fourier expansion reduces the off-diagonal
    constraints on a positive semidefinite matrix to five linear
    equations per pair of contacts. This gives additional tests
    for the plane energy estimate.

## A different periodic packing

The construction at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/MIRROR.md>
reflects alternating rows in every layer and offsets them vertically.
It shortens four horizontal contacts for suitable bodies of constant
width. For the obstruction to a density gain under all Euclidean
isometries it gives a further necessary condition. The squared
maximum spherical gradient of the support function, after removing
the degree-one harmonic, is at most $(24+o(1))d$.

## A uniform result for rounded bodies

The proof at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/UNIFORM.md
gives an absolute threshold $T$. If $C$ is a nonempty compact
convex set, $B$ is the unit ball and $t>0$ is at least $T$ times the
diameter of $C$, the proposed bound for $C+tB$ is the sphere density.
The construction uses two translated lattices of centers. It reverses
the body through a point on passing from one lattice to the other.
It gives a strict improvement unless the rounded body is an ellipsoid.
The argument makes no smoothness or symmetry assumption on $C$.

The threshold does not treat every body close to a ball. The missing case
includes bodies with fine angular variation and no large ball summand.
The central difficulty is to make the decrease in the mean volume per
copy exceed the loss in volume of the body itself.

## Scope and sources checked on 27 December 2026

* In https://doi.org/10.1016/j.aim.2014.07.015, Theorem 5 and Remark 1
  establish the symmetric local case. See https://arxiv.org/pdf/1212.2551#page=17.
* In https://doi.org/10.2140/gt.2015.19.343, Section 3, Kallus proves
  a directional assertion for Minkowski addition. His interval can depend
  on the perturbing body. Section 4 asks about the unrestricted local
  comparison in three dimensions. See https://arxiv.org/pdf/1305.0289#page=14.
* The explicit radius in https://github.com/LeeMarshall1113/ai-math-results/tree/5f6ca518c9f6c6747fef93ed766ecdb41a6db4a8/results/ulam-explicit-radius
  assumes central symmetry. The estimate in https://doi.org/10.5281/zenodo.25124862
  is a lower bound below the sphere density for centrally symmetric bodies.
* The statement formalization at https://github.com/google-deepmind/formal-conjectures/pull/11203
  and the symmetry split at https://github.com/lefttosolve2/open-math-agents/pull/272060
  leave the asymmetric comparison to be proved.
* The density inequality in Proposition 2.2 of
  https://zenodo.org/records/19863521/files/Ulam_Packing_Revised.pdf#page=2
  fails for the unit ball. Its minimum pair distance is two, giving a
  proposed lower bound of one. This exceeds the optimal sphere density.
  The full text of https://zenodo.org/records/16452746 was restricted.

Searches for Ulam packing, local pessimum, pessimal packing, asymmetric
double lattices, parallel bodies and uniform Minkowski perturbations located
no earlier proof of the uniform statement. Sources included the author's
publication list, arXiv, DataCite, Semantic Scholar and OpenCitations,
the repository's prior-art venues, Omega problem records, Principia,
Mathlib and formalization trackers. OpenAlex rate-limited the forward
queries. Conjectures.io timed out. Queries for local packing of bodies of constant
width near the ball using the principal radii or the Hessian of the
support function located no matching earlier result. These searches
are bounded.


## Review

On 27 December 2026 a separate OpenAI Codex session checked the rounding draft
with SHA-256 `532864a679b498a032ae556f1373f21c6c7c2e923eda586d3fcbddb337069bc1`.
It verified the contact multiplicities and the use of Kallus's multiplier,
the compactness argument, the layer separation and determinant, the annular
estimate, the affine normalization and the strictness condition. It found no
mathematical blocker. The proof now states explicitly that reflections
are allowed. Subsequent changes to this version are editorial and
mathematical typesetting only. There is no Lean proof or numerical
evaluation of the threshold.

The same reviewer separately checked the radial-contact draft with SHA-256
`4194a363d3e76d81b4de33b299a54d0e45600845686bc99746fcf0cfb4f08cc0`.
The review covered the convex hull bound, harmonic projections, displacements,
orientation average and mixed-volume criterion. It found no mathematical
blocker. Section 6 now explicitly repeats the near-ball hypothesis.

A different OpenAI Codex session checked the frequency argument at SHA-256
`2159f09a4c453f0cc3abcf18b0b72c6c8bacb628958e5c579260ac26a32dd4e6`.
It used the two earlier estimates, checked the negative tail, truncated
convex hull, supporting-plane estimates, propagation through all angles
and both spectral bounds, and reported no gap. This was an internal
mathematical review, without a formal check or assessment of priority.

A separate OpenAI Codex session checked the limit argument at SHA-256
`439e5b5485440c571409026f034dc6abc5200a5e63c67eba2e4561087b857e3a`.
It checked the normalization, stationary energy, generic line argument,
decomposition and tensor projection, taking the previous two packing
constructions and multiplier input as given. Another session checked
the standalone incidence lemma at SHA-256
`ce4b9f5091d41ffb72a583c448aacfb9abd42a18f6a236a0087111d2411a0474`,
including the positive-measure restriction, finite graph and two
differentiations. The first reviewer then checked the use of both
results at SHA-256
`f4a4efcb79db9802ef5da00b95877cd5a400527231e058860dd56bea8de503d4`,
including the conditional laws, enumeration of frequencies and atoms,
and the stronger proportion. These reviews found no mathematical
blocker. The incidence proof now makes truncation outside the retained
set explicit. The reviews cover the written arguments only.

The reviewer of the limit argument also checked the balanced cut
argument at SHA-256
`6d8b0f0e3328e9a9880b558d3c5f150e225f90b82cd7161046c7a28ff7db975d`,
including the simultaneous contact inequalities, the equality case
and the uniform gap by compactness. The reviewer of the frequency
bound checked the trilinear estimate at SHA-256
`ce76aaaeee8756d1e6cc7b9e3bc638879f2c50fabceb1ddd4e65f3561601823b`,
including the angular estimate, scale decomposition and projection of
frequency atoms. The reviewer of the incidence lemma checked the
general extension and classification at SHA-256
`ee12d0d113001486e18c32c8aeaf968fd02a25636e74ff5d0580a5983f2dcc39`,
including stability under small losses, the representation and the
harmonic calculation. Each of these internal mathematical reviews
accepted preceding results where cited and reported no blocker.
Later changes to the drafts are review status and formula formatting.

The reviewer of the limit argument checked the conditional phase
result at SHA-256
`fb90c36bd952c0788339178a4a81bfedde6ed79ad7d36bf264db50f66b45925d`,
assuming the four stated inputs. This check covered the additional
frequency terms, the testing by products of eigenfunctions including
outside phases and the final conditional bound. It found no mathematical
blocker. The subsequent edits to the draft are editorial.

The reviewer of the frequency bound checked the shift argument
at SHA-256
`9a03825853f85fd66df6c8341b956171cfa6c53c3c82c86da96f603c725f1b33`,
including the conditional translation, variance terms and scalar
specialization. The reviewer of the incidence lemma checked the
energy bound at SHA-256
`757d96ec33e470087b3e2f64396f18d0f56c718bae69cb3a360a4e83af53b706`,
including the projection constants and orientation average.
The reviewer of the limit argument checked the layer estimate
at SHA-256
`bac5857b2430fc76928637303a60273f89f21d8130692fa75767d4f3f42e1df1`,
including the clipping argument and the numerical constants.
The reviewer of the incidence lemma also checked the reflected
rows at SHA-256
`08d8ba5f7540fd9079501f2abe7f0a89b3c3c0d4a42f9692ca714d7d5976ea5a`,
including the contact types, the construction and the derivative
estimates. All four checks took the cited earlier results as given
and found no mathematical blocker. Subsequent edits are editorial.

The reviewer of the limit argument checked the three-contact proof at
SHA-256
`253c2bd0e4d14cf6241762391cc6d203c1b8b8c52e376e82004625f188becb83`
and the integer checker at
`798aca64e1178c999d257e5d82547fb9e50ae06d395b30cc477a659f334967cb`.
The review covered the simultaneous shifts, the projections, the
conditional bound and the coefficient algorithm and found no blocker.

Two separate sessions checked the approximate-axis argument at
SHA-256
`4bc14e50990a4d96ef557ea3f54b6edb26f22bd902e7eec28142167fa7520cd8`.
The reviewer of the shift estimates checked Sections 1–3, including
the limiting rotational derivative, common conditional functions of
latitude and the contradiction by averaging. The reviewer of the
incidence lemma checked Sections 4–7, the geometry, the exact moment
formulas, the supplied output and the checker at
`3e4b1e732d1ee93e4e24de982243dedb12d0a21b25e2b2cd325805597e835ccc`
with weights at
`9517d3c550e09091b67e56b261e6b0d8b6040ed94d1e5e6a78cc98b982a2fb81`.
They took the cited earlier results as given and found no mathematical
blocker. I ran the two exact checkers. The internal reviewers inspected
the algorithms without rerunning them. Later edits clarify the order
of the six rows and change typesetting and review status only.

For the five-field result, two separate OpenAI Codex sessions checked
the respective drafts on 27 December 2026.

* The frequency argument was checked at SHA-256
  `1514898e5ead4ebd881f50519aa9680ca82a261bf8557ac249b388fe96ca7b77`.
  The review covered the commutator calculation including the
  disconnected group case, rational subspaces and the use of generic
  rotations. It assumed the stated nilsystem inputs.
* The projection argument was checked at SHA-256
  `75749f5f5861982a7dd6819e0a1829b44da0b35e5d2da0b395280aa281d7d64e`.
  The review covered Fourier summability, the seminorm reduction,
  vertical approximation and conditioning at the fifth contact.
  It assumed the frequency estimate, the four-field result and the
  cited Host–Kra facts.

Neither reader identified a blocker in that scope. The proofs are
written arguments without formal verification.


For the principal radii result, separate OpenAI Codex sessions
checked the following steps on 27 December 2026. These were
written mathematical checks assuming the stated earlier results.

* The scalar estimate at SHA-256
  `1365a06dcef934bdd5408bd2b58944feb70bee6320a100d771c61017d84a1aa8`
  was checked for conditioning on the phase lists, regularity of
  the conditional essential supremum, the one-dimensional change
  of variables and the two resulting contact inequalities.
* A second reader checked the mixture at
  `bd97b0b7206c34465c7b6142cbfcb153da3ce0a2950c5247c7dc9a4bdabdedab`
  and the reduction to integer polynomials at
  `8ea99609b50f37b15b1f1cd7702884745cd2f74a4b4af88f0032e21f3a71fb1e`.
  The checker was reviewed at
  `876a2f4249491b76c166eb232fcfeaf854f1f244f9970af3210ba268aad93494`.
  The exact tests already passed on the four original cones. I
  then removed the unused subdivision code and strengthened the
  numerical comparison from 100 to 97 in the displayed units.
  The same reader checked the revised loop and the final geometric
  argument at `795fa718fbfd4226954b3a3c13da006f1a9a2011053a625845b198aeb8f057ff`.
* The reduction from different lines to the scalar estimate at
  `a44b930f55bdedcc2b8cfdd8576df766b679315bc95c6d24b2a1ec5b8acc2c31`
  was checked for ergodicity, label alignment, balanced cuts and
  the exceptional sixth field. A later edit explicitly separates
  the zero energy case.
* The geometric implication at
  `a4e2a70f103b528fa8ef5f4fd12e7ffc9cf14c0308953b6b4c6ebeeb63ac8427`
  was checked for the Hessian limit, the distributional determinant,
  the use of Theorem 2 at <https://arxiv.org/pdf/1405.4765#page=3>
  and the extension from chords to parallel lines.

I ran <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/point-check.py>
at SHA-256 `f8adccfb9537fcb1625a17b5996dcb262accf7f44c992e8c928799a3bca3e420`
with assertions enabled. The 1,092 strict integer comparisons
and the checks of the vanishing coefficients passed. The internal
reviews found no blocker in the steps checked. These are written
proofs with a small exact calculation, without formal verification.

A separate OpenAI Codex session checked the plane argument at
SHA-256 `17d22219aab37f79b64422e4aa07b2a626ee726377e520f01f3e42b18872d1bc`
and the change of measure at
SHA-256 `39589798d3ee652fba6123c5ed4a878105c3205e3435380e8c254b8ffb46d69d`.
The former review covered the restricted conditional distribution,
the projections and the implication from (6) to (7). The latter
covered the Hessian estimate, the weighted joint laws and the
quartic constraints, assuming the restricted distribution. Neither
review establishes the existence of a suitable averaging weight.
The edits since the reviews are typesetting and review status.
