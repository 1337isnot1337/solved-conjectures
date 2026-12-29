# Earlier Lean reports for three December missions

This page preserves the checks and remaining gaps recorded during the original formalizations. The open steps described below reflect that stage. For the current proof of each statement, see the [formalization guide](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/formalization.md) and the [accepted submissions](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md).

## Li tree

The 44-module development is registered with 71 required theorem
endpoints. The original hosted gate passed at source snapshot
`20e0e95eb421cf8ea728d34aa29a6d0eb1137789`: all 44 fresh strict sources,
25 literal contracts, 1,247 owned declaration names (932 theorems and
95 private names), all 71 required endpoints, and 44 exact stock-kernel
targets. The separate hosted supplement passed against the same object
bytes and covers every reachable serialized proof occurrence. Both
original artifacts and the complete baseline backup were authenticated
and independently reviewed before this registration.
The original 38-module contribution is by [aadrianvv](https://github.com/aadrianvv)
in [PR #35](https://github.com/1337isnot1337/solved-conjectures/pull/35),
original head `fb700255fed86b6ac29b4980ff4704fa46adab63`.

The explicit tree has 31 vertices, maximum degree 4, one degree-4 vertex with
exactly one leaf neighbour, and is neither a spider nor a caterpillar. Every
one of the 6,842 integer partition types is realized by genuine nonempty,
disjoint, covering connected vertex blocks. Exactly eight connected
partitions have type `(3,2^14)`. An equivalence with deleted-edge subsets gives
exactly `2^30 = 1,073,741,824` connected vertex partitions in total.

For every finite colour type of cardinality at least 31, the actual
proper-colouring polynomial has full elementary coefficients
`[e₂¹⁴e₃]=29` and `[e₂⁸e₃⁵]=−6304`. The five degree-31 coefficients using only
`e₂,e₃` are `29, 83, −6304, −6800, −8384`. Full-coordinate restriction and
colour-renaming theorems prove stability. No separate infinite-variable
symmetric-function ring is constructed, and 31 is a sufficient degree-bound
threshold without a minimality claim for these coefficients.

The positive coefficient contradicts Li's strict-negative prediction in
Problem 4.9. The leaf count contradicts the first question of Problem 4.6.
The count eight contradicts the separate informal prediction
`b_(3,2^14)=1`; uniqueness of the degree-4 vertex remains true. The negative
coefficient proves that this tree is not elementary-positive.

The original Python dynamic program and the vertex-deletion contribution
argument remain alternative explanations. The formal development proves the
main conclusions independently; it does not certify those Python programs
or every numerical step of the alternative argument. The [separate structure supplement](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/li-coefficient-sign/LEAN.md#graph-distance-and-branch-vertices)
proves that the ranks are actual distances, that the only branch vertices
are 0 and 8, and that the distance classes have sizes 16 and 15.
Its two-module check shares `LiBasic` with the original 44-module proof.

[Theorem inventory, scope and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/li-coefficient-sign/LEAN.md).
The complete merged accepted-package gate remains separate. Earlier dated
checkpoints retain their historical scope, including their former Li queue
status. The repository-wide campaign remains incomplete.

The original [run 44599210697, job 135825706963](https://github.com/1337isnot1337/solved-conjectures/actions/runs/44599210697/job/135825706963)
produced artifact `14568527194`, ZIP SHA-256
`281b57fd87cf7d6123cdcabff4a5803f3d426116dbb4a9aa01370318b2a138ed`.
The unchanged receipt SHA-256 is
`da585dbd99530825af7bac8c4730c1a6666bfa151ce98ad4c6f52b9d537aa09d`.
All 272 original members, source/object/direct-import bindings, process
logs and profiles, original git controls, and compiler/checker pins have
been authenticated. The artifact authentication SHA-256 is
`cc956d198ed081f35fb7ea35ff22aaf9bbec7b3ce2138519c43db53d778fef29`;
the independent root review SHA-256 is
`9de0d30a11a09d0c54bfdd76358f6ef2e3abdcc07254c314af520bbfbd04361b`.

The [raw-occurrence supplement, run 44606051622 / job 135849912826](https://github.com/1337isnot1337/solved-conjectures/actions/runs/44606051622/job/135849912826)
passed at `26ef845d1ec4adb15e0c87c9264905baeb69491f` against the exact original
44 compiled objects. It rechecked all 25 literal contracts and traversed
17,647 dependency nodes and 316,338 edges from all 1,247 owned declarations.
The scan indexed 22 differing theorem bodies across the imported environment;
none was reachable from those roots, so no extra variant alias checks were
needed. The trust-zero checked-kernel negative control was rejected. The
only transitive axioms were `propext`, `Classical.choice`, and `Quot.sound`.

The raw artifact is `14569498196`, ZIP SHA-256
`7ea288555021d503775aa3886fc59edc65ae9a096ca26bb9add7e9950b1e1489`,
with receipt SHA-256
`8cb7e81896bc67b3c68ed976f256e6894b6c52318063ab0894360fed1d0a8b46`.
The preserved baseline backup is artifact `14569584489`, ZIP SHA-256
`dfbb03a7571256df786f9c28f45b306cb924f89403ba403d81063072e6f1eb2f`;
its inner archive equals the original baseline ZIP byte for byte.
The raw-artifact authentication SHA-256 is
`6abda54c54c591fef864220fd7624374ad25af865a94989204969305eecb0610`;
the independent review SHA-256 is
`8f14f2f5844973ea3d432b741185e01a8385841fc0d8f8b90e7181e88f5d6aee`.
The supplement retains the original source-build and stock-replay evidence;
it does not claim to have repeated those stages.

## Bessel weights

`Conjectures.LopezPousoSeguraBesselConvex`, `Conjectures.LopezPousoSeguraBesselMidpoint` and `Conjectures.LopezPousoSeguraBesselAverage` prove strict trapezoid and midpoint inequalities, the weighted-average identity, and the signs and strict monotonicity of all three source sequences under explicit convexity, antiderivative, positive-weight and endpoint hypotheses. `Conjectures.LopezPousoSeguraBesselLimit` transfers the first sequence’s limit to the third for divergent positive weights, while `Conjectures.LopezPousoSeguraBesselGap` derives the second limit from the first and stated zero/weight asymptotics. `Conjectures.LopezPousoSeguraBesselConstant` derives all three limit constants from the source asymptotics and the explicit deviation-sum identity. `Conjectures.LopezPousoSeguraBesselDiverge` derives divergence of the weight sums from those assumptions. `Conjectures.LopezPousoSeguraBesselMixture` proves strict convexity for a nonzero positive mixture of the rational kernels, under explicit integrability hypotheses. `Conjectures.LopezPousoSeguraBesselODE` transfers strict convexity of the squared phase function to its inverse-phase derivative on the positive axis under explicit ODE and positivity hypotheses. `Conjectures.LopezPousoSeguraBesselEndpoint` extends this through zero under endpoint continuity and connects the mixture and ODE hypotheses to all three sign statements. `Conjectures.LopezPousoSeguraBesselFinite` derives the kernel integrability hypotheses for any finite positive measure and applies the result to all three sign statements. `Conjectures.LopezPousoSeguraBesselTannery` proves the deviation-resolvent dominated-convergence step, and `Conjectures.LopezPousoSeguraBesselResolve` checks the resolvent remainder estimate and constant extraction under their stated hypotheses. `Conjectures.LopezPousoSeguraBesselScaled` restores the original scaled resolvent, and `Conjectures.LopezPousoSeguraBesselSummable` derives absolute summability from the cubic error bound. `Conjectures.LopezPousoSeguraBesselDenominator` proves the denominator correction tends to zero under a concrete summable majorant; `Conjectures.LopezPousoSeguraBesselMajorant` derives that majorant from linear weight growth, inverse-square root error and quadratic lower bounds. `Conjectures.LopezPousoSeguraBesselDecomp` combines the deviation and denominator limits, and `Conjectures.LopezPousoSeguraBesselSeries` proves the two required series converge from the growth bounds. `Conjectures.LopezPousoSeguraBesselBridge` combines these estimates and reduces the deviation constant to the main resolvent identity and the reference expansion. `Conjectures.LopezPousoSeguraBesselGrowth` derives the comparison growth bounds from the reference terms and combines the two resolvent expansions into all three exact limits. `Conjectures.LopezPousoSeguraBesselConditional` combines the signs, monotonicity and exact limits into one theorem with all analytic inputs explicit. `Conjectures.LopezPousoSeguraBesselReference` proves the reference kernel integral, its first derivative at zero, and the Bernoulli coefficient. The Bessel identification, endpoint continuity, special-function asymptotics, main resolvent identity and reference Euler–Maclaurin expansion remain to be formalized; repository-wide verification is pending.

## Pfaffian bound

`Conjectures.JohnsonPfaffianFour` proves the log-convex four-point inequality and the bound for all three matchings on four ordered nodes, using the explicit four-by-four Pfaffian formula. `Conjectures.JohnsonPfaffianUncross` proves that uncrossing improves the matching product and decreases total edge span for any four ordered vertices. `Conjectures.JohnsonPfaffianIntervals` proves the source interval twin-vertex pigeonhole lemma; `Conjectures.JohnsonPfaffianSummation` proves the summation-by-parts deduction of the endpoint inequality from nonnegative prefix sums. `Conjectures.JohnsonPfaffianTelescoping` and `Conjectures.JohnsonPfaffianSource` prove the all-order source kernel factorization with nonnegative interval coefficients. `Conjectures.JohnsonPfaffianProduct` proves product expansion into interval intersections and complement scaling; `Conjectures.JohnsonPfaffianMatching` defines the signed matching-sum Pfaffian and proves diagonal scaling, and `Conjectures.JohnsonPfaffianSmall` connects it to the verified four-node case. `Conjectures.JohnsonPfaffianRotation` constructs a bijection on canonical matchings, proves crossing-count invariance, and derives cyclic invariance of the matching-sum Pfaffian. `Conjectures.JohnsonPfaffianSwap` constructs the adjacent-vertex involution and proves it has no fixed point when the adjacent edge is absent. `Conjectures.JohnsonPfaffianParity` proves crossing-parity reversal and cancellation of the actual signed matching sum off the adjacent edge for twin rows over any commutative ring. `Conjectures.JohnsonPfaffianResidual` characterizes residual matchings and proves the order-preserving relabeling to the smaller standard vertex set, giving the full twin-row Pfaffian deletion identity. `Conjectures.JohnsonPfaffianSparse` proves the source sparse-support zero-or-twin reduction for interval matrices over any commutative ring, and verifies that restriction to the remaining ordered vertices preserves interval supports and their weights. `Conjectures.JohnsonPfaffianRestriction` groups restricted interval coefficients and proves the full sparse-support reduction to a smaller interval matrix. `Conjectures.JohnsonPfaffianCoefficients` proves the source coefficientwise nonnegativity and homogeneity of the interval Pfaffian in every even order. `Conjectures.JohnsonPfaffianPositive` specializes the result to nonnegative real interval coefficients and proves nonnegativity of the actual Pfaffian matching sum. `Conjectures.JohnsonPfaffianPrefix` proves nonnegativity of each bordered prefix matching sum by differentiating the coefficient-positive interval Pfaffian. `Conjectures.JohnsonPfaffianExpansion` proves the first-row expansion and the endpoint bound expressed through the last prefix difference. `Conjectures.JohnsonPfaffianEndpoint` and `Conjectures.JohnsonPfaffianOuter` regroup interior coefficients and identify that difference with the smaller principal Pfaffian, establishing the source endpoint inequality for every positive even order. The all-order matching induction and repository-wide verification remain open.
