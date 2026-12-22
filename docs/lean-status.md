# Lean verification status

## Binary symmetric channel reliability

The [written partial theorem](../results/bsc-reliability/) has finite checks and no Lean formalization. Its [audit](../results/bsc-reliability/AUDIT.md) separates the three unconditional statements from an application using a proposed linear programming bound.

## Trifference and the weighted fourth moment

The [weighted estimate](../results/trifference/) has a [written review](../results/trifference/REVIEW.md) and finite checks. It has a [Lean proof](../results/trifference/FORMALIZATION.md).

## Hadamard conjecture: sparse cut certificates and compression

[Proof and audit](../results/hadamard-sparse-cut-certificates/PROOF.md). Rank-size weighted cut certificates give exact completion; a one-extra-cut certificate gives a row replacement under its total-weight hypothesis. Minimum residual type count gives compression to a divisor. The unrestricted conjecture remains open. Direct written self-audit only; no independent mathematical review or Lean verification.

## Friedgut–Kalai Fourier entropy–influence conjecture

[Fourier entropy is bounded by a constant times influence](../results/fei-gated-phase-extensions/incidence/BICLIQUES.md) when each fixed-size set of variables occurs in boundedly many monomials. The constant depends on the set size and the bound. The [gated phase theorem](../results/fei-gated-phase-extensions/PROOF.md) covers bounded interfaces and selectors under an influence budget. The general conjecture remains open. [Author checks and a second AI worker’s review](../results/fei-gated-phase-extensions/incidence/AUDIT.md) cover the incidence argument. No Lean verification.

## Černý’s conjecture for swaps and directed three-cycles

The [written proof](../results/cerny-two-positions/) uses a sharp bound for reaching two target states. The [review and finite checks](../results/cerny-two-positions/ROUTING-AUDIT.md) cover the routing argument. The [Lean formalization](../results/cerny-two-positions/FORMALIZATION.md) is complete.

## Sample compression and fractional Helly order

The [written proof](../results/sample-compression-votes/PROOF.md) gives sharp bounds for intersections and for first-representative votes. No Lean formalization. The [scope audit](../results/sample-compression-votes/AUDIT.md) explains why the message-size question remains open.

## Koiran’s real τ-conjecture for two products

The [superlinear construction](../results/koiran-real-tau/LOWER.md) and [sharp bound for divisibility chains](../results/koiran-real-tau/PROOF.md) are written partial results with no Lean formalization. The [exact checks](../results/koiran-real-tau/check.py) cover examples.

## Gilbreath’s conjecture: sieve bounds and lacunary prime windows

[Proof and audit](../results/gilbreath-prime-window-sieve/PROOF.md). A prime-tuple sieve bounds rare fixed-depth blocks at distinct endpoints; lacunary prime tuples give arbitrarily high local windows despite fixed modular constraints. The left-diagonal conjecture remains open. Direct written audit only; no independent review or formal verification.

## Stanley’s pure O-sequence conjecture

The [half-weight, large-cogirth and flat theorems](../results/stanley-pure-o-sequence/) are written partial results with [finite checks](verification.md#stanleys-pure-o-sequence-conjecture). Their status is recorded in the [written results table](lean-status-written.md).

## Bencs–Csikvári’s Tutte limit for regular graphs

The [Tutte growth theorem](../results/random-cluster-regular/) has a written proof and [finite checks](../results/random-cluster-regular/AUDIT.md). Its [status](lean-status-written.md) is not formalized.

## Realizable limit shapes in planar first-passage percolation

The [geometric criterion](../results/fpp-limit-shapes/) has a written proof. Its [status](lean-status-written.md) is not formalized.

## Féray’s cycle limits for positive non-power words

Lean proves the [general cycle limits](../results/feray-nonpower-words/FORMALIZATION.md), including convergence in the sum norm. The [specific word στσ²τ²](../results/feray-conjugate-power-word/) has additional mixing and rate theorems. The [joint free-group extension](../results/feray-nonpower-words/JOINT-CYCLES.md) has a [Lean proof](../results/feray-nonpower-words/JOINT-LEAN.md) for fixed finite families of nonidentity words, including inverses, powers and shared generators.

## Abelian planar difference sets

The [partial theorems](../results/abelian-planar-difference-sets/) are written proofs without Lean verification. The [audit](../results/abelian-planar-difference-sets/AUDIT.md) describes the finite arithmetic checks and the remaining cyclic case.

## Gyárfás–Sumner for caterpillars

The [caterpillar supplement](../results/gyarfas-sumner-set-defined/combs/README.md) has a written proof, internal review and finite checks. It has no Lean verification. The general conjecture remains open.

## Conforti–Cornuéjols replication in rank three

The [rank-three reduction](../results/conforti-cornuejols-rank-three/) and the three sufficient conditions have a written proof only. See the [written status table](lean-status-written.md).

## Tuza’s conjecture: single-spine triangles

[Proof and audit](../results/tuza-single-spine-triangles/PROOF.md). The factor-two bound holds when each triangle contains at most one edge of triangle multiplicity at least three, with no bound on book sizes or graph degree. Unrestricted conjecture open. Direct written audit only; no independent review or formal verification.

## Mixing profiles from a prescribed vertex of a regular expander

The [profile classification and cover transfer](../results/transitive-expander-cutoff/) have written proofs and an [internal review](../results/transitive-expander-cutoff/AUDIT.md). There is no Lean formalization.

## Ramsey growth, balanced colourings and stability

The [covering and stability theorems](../results/erdos-77-ramsey-limit/) have written proofs and an [internal review](../results/erdos-77-ramsey-limit/audit.md). There is no Lean formalization.

## Shannon capacity and the limits of finite product tests

The [reduction and finite test bounds](../results/shannon-capacity/) have written proofs and an [internal review](../results/shannon-capacity/AUDIT.md). There is no Lean formalization.

## Relay channels, initial slope and exponential converse

The [slope classification](../results/relay-initial-slope/) and [finite-length converse](../results/relay-initial-slope/TWO-AUXILIARIES.md) have no Lean formalization. The [scope audit](../results/relay-initial-slope/AUDIT.md) distinguishes the slope criterion from the general relay capacity problem.

## Five-cycle double cover conjectures: exact cubic boundary replacements

[Ordinary boundary proof](../results/five-cycle-double-cover-universal-boundary/PROOF.md) and [orientable boundary proof](../results/five-cycle-double-cover-universal-boundary/ORIENTABLE-BOUNDARY.md). Exact cubic replacements preserve every prescribed exterior cover. The signed topology works for every palette of at least five members. Both unrestricted conjectures remain open. Direct written audit only; no independent review or formal verification.

## Markov uniqueness and large prime powers

The [power bounds](../results/markov-uniqueness/power-bounds.md) have a written proof and [internal review](../results/markov-uniqueness/power-audit.md). The arithmetic checks cover identities and constants. The [Lean formalization](../results/markov-uniqueness/FORMALIZATION.md) proves both power bounds. Unrestricted uniqueness remains open.

## Ryser–Brualdi–Stein near-transversals

The [last binary extension theorem](../results/ryser-brualdi-stein/README.md#last-binary-extension) is [formalized in Lean](../results/ryser-brualdi-stein/FORMALIZATION.md): exactly $`2^{m+1}`$ block near-transversals for each omitted cell of a connected 2-plex, four disjoint ones, at least $`2m\cdot 2^{m+1}`$ near-transversals in all, and the cyclic example of prime order. The affine transfer theorem, the Hamiltonian lifts and the towers remain written. The [checks](../results/ryser-brualdi-stein/AUDIT.md) cover small instances and the four witnesses in the [Hamiltonian extension](../results/ryser-brualdi-stein/CYCLES.md). No independent review.

## Rota’s basis conjecture: common-reference exchange distance

[Proof and audit](../results/rota-basis-common-reference-distance/PROOF.md). Latin completion and a rank-two repair handle total exchange distance at most n; the local lemma extends to superlinear defects and gives universal last rows under explicit sparsity hypotheses. Direct written audit only; no independent review or formal verification.

## Erdős–Nešetřil conjecture

The [component and extension theorems](../results/erdos-nesetril/) have written proofs. See the [written status table](lean-status-written.md). No Lean verification.

## Harary’s edge reconstruction conjecture

The [Lean formalization](../results/edge-reconstruction/FORMALIZATION.md) proves the minimum-degree layers and the four-vertex path conditions, including the stripping of isolated vertices. The [spectral conditions](../results/edge-reconstruction/RESOLVENT.md) have written proofs only.

## GNRS conjecture for edge sums

The [partial theorem](../results/gnrs-edge-sums/) has a written proof and [finite checks](../results/gnrs-edge-sums/audit.md). Its [status](lean-status-written.md) is not formalized.

## Tutte’s 5-flow conjecture: prescribed short-factor half-flow pairs

[Proof and audit](../results/tutte-five-flow-short-cycle-factors/PROOF.md). Exact local matching-flow criterion, the pentagon-quotient equivalence, and strand and Hall-slot constructions, sharp pentagon thresholds, and odd-cycle routing. Direct written audit only; no independent review or formal verification.

## Erdős–Gyárfás conjecture: mixed triangle blow-ups and fractional cycle double covers

[Proof and audit](../results/erdos-gyarfas-mixed-cycle-double-covers/PROOF.md). No fractional double cover of weight greater than 27n/65 is possible in a cubic skeleton whose mixed blow-up avoids lengths 4, 8 and 16. A claw-free surface theorem removes all facial and width conditions, and a separate turn-core criterion covers arbitrary mixed expansions. Direct audit only; no independent review or formal verification.

## Square-lattice hard-core model

The [two tests for a return to uniqueness](../results/hard-core-square/) have written proofs and finite checks. The [written status table](lean-status-written.md) records the scope. There is no Lean verification.

## Periodic De Gregorio regularity

The [necessary conditions for blowup](../results/de-gregorio-circle/) have written proofs only. The [written status table](lean-status-written.md) records the remaining global question.

## Local stability of the Gaussian tetrahedron

[Written four-cell theorem](../results/standard-simplex/). The proof has no Lean verification or external review. The [written-results table](lean-status-written.md) records its local scope.

## Frankl’s conjecture: conditional occupancy along induced paths

[Proof and audit](../results/frankl-conditional-path-occupancy/PROOF.md). Conditional bounds, uniform weighted limits and repeated bipartite strips with arbitrary within-color interfaces, plus an explicit counterexample to a claimed auxiliary heavy-column theorem. The unconditioned rare-vertex existence in this class is already known. Direct written audit only; no formal or independent verification.

## Stanley’s tree-isomorphism conjecture: joint core reconstruction

[Proof and audit](../results/stanley-joint-core-reconstruction/PROOF.md). Joint component weight/order recovery, colored degree and edge-sum recovery, and wedge tests for repeated internal weights. Direct audit, no independent review or formalization.

## Ryser’s Latin square conjecture

The [approximate character theorem](../results/ryser-latin-square/) is a written partial result at odd orders. [Checks and limits](../results/ryser-latin-square/many-audit.md). A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2497#issuecomment-7718494722) reviewed the argument on 15 December 2026. No external refereeing or Lean verification.

## Erdős Matching Conjecture: matroid basis families

[Matroid bases and covers](../results/erdos-matching-matroid-bases/). The written proofs cover matroid bases, thresholds of bounded total cost, Schubert matroid nonbases and unions of two tests. The unrestricted conjecture remains open. A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2470#issuecomment-7718646157) reviewed the arguments. No external refereeing or Lean verification.

## Alon–Tarsi conjecture: fixed autotopism strata

[Proof and audit](../results/alon-tarsi-autotopism-signed-strata/PROOF.md). Structural parity and exact quotient counts for labeled symmetry strata only. No independent review or formalization.

## Kelly–Ulam reconstruction conjecture: non-main spectral width

[Proof and audit](../results/kelly-ulam-nonmain-spectral-width/PROOF.md). Spectral-width and walk-profile constraints turn balanced changes into isomorphic switches. Restricted without independent review or formalization.

## Linear arboricity conjecture: anchored independent blow-ups

[Proof and audit](../results/linear-arboricity-anchored-blowups/PROOF.md). Odd and even fiber constructions with a shared spare forest; restricted anchored templates only, with direct audit and no independent review or formalization.

## Berge’s strong path-partition conjecture: directed cographs

[Proof and audit](../results/berge-strong-directed-cographs/PROOF.md). An orthogonal coloring for each prescribed optimum on directed cographs. Direct written audit only; no independent review or formalization.

## Linial’s path-partition conjecture: joins and substitutions

[Proofs and audit](../results/linial-path-partition-join-closure/README.md). Exact bidirected joins and packing profiles; directed cographs and profile-based module replacement. Restricted partial proofs only, with direct written audit and no independent review or formalization.

## Gallai’s path decomposition conjecture: signed endpoint absorption

[Proof and audit](../results/gallai-uniform-independent-blowups/ENDPOINT-ABSORPTION.md). Exact signed slot allocation for fixed lifts and simultaneous Euler-tour sign balance. Restricted partial result only; no independent review or Lean work.

## Loebl–Komlós–Sós conjecture: high-degree cores

[Proofs and audit](../results/loebl-komlos-sos-high-degree-cores/README.md). Multiple rounds of leaf absorption, exact high-core boundary via Erdős–Sós rigidity, and a long-arm nonedge relay. Partial only; no independent mathematical review, Lean formalization, or priority claim.

## Gallai’s path decomposition conjecture: uniform independent blow-ups

[Proof and audit](../results/gallai-uniform-independent-blowups/PROOF.md). No Lean formalization or independent review. Restricted result only.

## Erdős–Lovász Property B problem

The [internal codegree and exact intersection theorems](../results/erdos-901-property-b/) have written proofs and small exact checks. The [supplementary audit](../results/erdos-901-property-b/CONTACT-AUDIT.md) includes a colorable example. There is no Lean verification.

## Erdős similarity for two summands

The [written theorem](../results/erdos-120-similarity/) permits arbitrary decay of one summand. The [exact checks](../results/erdos-120-similarity/check_sumsets.py) illustrate the argument. No independent review or Lean verification. Erdős 120 remains open.

## Online bipartite matching in random vertex order

The [upper bound](../results/random-order-online-matching/) and [perfect-matching theorem](../results/random-order-online-matching/perfect.md) have written proofs with [integer certificates](../results/random-order-online-matching/audit.md). The optimal competitive ratio remains open. A second AI worker reviewed the argument. No Lean verification.

## Erdős–Turán additive basis conjecture

The [numeral-language and prescribed-subset results](../results/erdos-turan-additive-basis/) have written proofs. The example checks cover grammar substitutions and read-once paths. The [Lean proof](../results/erdos-turan-additive-basis/FORMALIZATION.md) covers reflected patterns.

## Erdős–Szekeres convex polygon conjecture: ordered cluster profiles

[Proof and audit](../results/erdos-szekeres-ordered-cluster-profiles/PROOF.md). No independent review. The gluing formulas are [proved in Lean](../results/erdos-szekeres-ordered-cluster-profiles/FORMALIZATION.md). Restricted cluster result only.

[Recursive sharp joint profile](../results/erdos-szekeres-ordered-cluster-profiles/RECURSIVE-SHARP-JOINT-PROFILE.md). No Lean formalization or independent review.

[Quota bounds and equality](../results/erdos-szekeres-ordered-cluster-profiles/QUOTA-RIGIDITY.md). Sharp total and maximizing block profiles for supported convex quotients with minimum outward-chain sizes. Direct written audit only; no independent review or formal verification.

[Arbitrary slopes and weighted obstructions](../results/erdos-szekeres-ordered-cluster-profiles/SLOPE-AUDIT.md) have an internal review. The finite checks illustrate a geometric example and paired inequalities. No Lean verification.

## Strict illumination from a nearly cubical projection

[Strict illumination from a nearly cubical projection](../results/illumination-smooth-planar-products/CUBICAL-PROJECTIONS.md). The projection theorem and its qualitative stability corollary are written proofs. No external review or Lean formalization. The unrestricted conjecture remains open.

## Illumination conjecture: mixed smooth products

[Proof and audit](../results/illumination-smooth-planar-products/PROOF.md). No Lean formalization or independent review. Restricted product result only.

[Fractional product rates and angle-scheme limits](../results/illumination-smooth-planar-products/FRACTIONAL-PRODUCT-RATES.md). No Lean formalization or independent review.

## Gyárfás–Lehel tree packing conjecture: nested-label recognition

[Proof and audit](../results/gyarfas-lehel-nested-label-packing/PROOF.md). No Lean formalization or independent review. Structural result only.

[Double brooms, spiders, and rooted switches](../results/gyarfas-lehel-nested-label-packing/LARGEST-DOUBLE-BROOMS-AND-SPIDERS.md). No Lean formalization or independent review.

## Woodall’s conjecture: balanced single-sink interfaces

[Proof and audit](../results/woodall-balanced-sink-interfaces/PROOF.md). No Lean formalization or independent review. Exact structural reduction; the unrestricted conjecture remains open.

## Cereceda’s conjecture: weighted recoloring fibers

[Proof and audit](../results/cereceda-weighted-recoloring-fibers/PROOF.md). No Lean formalization or independent review. Unrestricted Cereceda remains open.

[Chordal substitution theorem](../results/cereceda-weighted-recoloring-fibers/CHORDAL-SUBSTITUTION.md). No Lean formalization or independent review.

## Vizing’s domination conjecture: representative-cross projections

[Written proof and audit](../results/vizing-representative-projections/PROOF.md). No Lean formalization or independent review. Exact restricted theorem, not an unrestricted resolution.

## Reed’s ω, Δ, χ conjecture: substitution surplus

The [earlier substitution comparison](../results/reed-chromatic-substitution-surplus/PROOF.md), [eventual inheritance theorem](../results/reed-chromatic-substitution-surplus/modules.md), [stability theorem](../results/reed-chromatic-substitution-surplus/exceptional.md) and [effective cutoff](../results/reed-chromatic-substitution-surplus/cutoff.md) are written partial results without formalization. See the [review and scope](../results/reed-chromatic-substitution-surplus/SUBSTITUTION-AUDIT.md) for the supporting lemmas and finite checks.

## Lovász’s Hamiltonian path conjecture: alternating endpoint lifts

[Written proof and audit](../results/lovasz-alternating-endpoint-lifts/PROOF.md). No Lean formalization or independent review; restricted transfers only. The [voltage interface criterion](../results/lovasz-alternating-endpoint-lifts/VOLTAGE-INTERFACE-CAPACITY.md) gives the exact slot budget for merging a fixed abelian quotient-cycle lift by stock switches. The [two-stage lift](../results/lovasz-alternating-endpoint-lifts/TWO-STAGE-LIFT.md) uses repeated interfaces to repair zero voltage after passing to the subgroup of shared directions. The [odd-controller obstruction](../results/lovasz-alternating-endpoint-lifts/ODD-CONTROLLER-OBSTRUCTION.md) gives infinite Hamiltonian vertex-transitive families where the all-spoke path or monotone stock-switch method fails. The [one-cut phase criterion](../results/lovasz-alternating-endpoint-lifts/ONE-CUT-PHASE-PATH.md) supplies a separate path strategy and characterizes exactly when it can use a fixed stock 2-factor. The [large neighbor orbit theorem](../results/lovasz-alternating-endpoint-lifts/LARGE-SUBORBITS.md) is a written proof with an [author audit](../results/lovasz-alternating-endpoint-lifts/SUBORBIT-AUDIT.md). A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2496#issuecomment-7718640068) reviewed the argument on 15 December 2026. No external refereeing or Lean verification.

## Self-avoiding walks on the square lattice

The [finite box bounds](../results/square-lattice-saw/) and [locality comparison](../results/square-lattice-saw/LOCALITY.md) have written proofs with small exact checks. A [second worker](https://github.com/1337isnot1337/solved-conjectures/pull/2480#issuecomment-7718594878) reviewed the proof and corrected the long-piece estimate. No Lean formalization or external review. The exact connective constant remains open.

## Aharoni–Berger conjecture: two-pattern cycle blocks

[Written proof and audit](../results/aharoni-berger-cycle-blocks/PROOF.md). No Lean formalization or independent mathematical review. This is a restricted theorem on an open conjecture. The [one-hole theorem](../results/aharoni-berger-cycle-blocks/ONE-HOLE-PATTERNS.md) allows a missing edge in each offered alternating pattern. The [cactus-pivot theorem](../results/aharoni-berger-cycle-blocks/CACTUS-PIVOT-BUDGETS.md) handles arbitrary cycle slices under explicit loss budgets, and the [feedback-edge certificate](../results/aharoni-berger-cycle-blocks/FEEDBACK-THREAT-MATCHINGS.md) applies to general supports but fails on a positive dense family. [Certificate recognition](../results/aharoni-berger-cycle-blocks/PIVOT-RECOGNITION.md) is NP-complete on disjoint 6-cycles and reduces to 2-SAT on disjoint 4-cycles. The [modular Hall reduction](../results/aharoni-berger-cycle-blocks/MODULAR-NEAR-PERFECT.md) assembles verified near-perfect local packings across arbitrarily many cycle blocks.

## Rota’s basis conjecture (flag-block transfer)

[Written proof](../results/rota-flag-block-tilings/PROOF.md), no independent review. The prescribed-block criterion and the flag transfer are [proved in Lean](../results/rota-flag-block-tilings/FORMALIZATION.md). This is a restricted transfer, not a resolution. [Irregular block factors](../results/rota-flag-block-tilings/IRREGULAR-BLOCKS.md) remove rank divisibility in the stated local setting, and [multiplicity transfer](../results/rota-flag-block-tilings/MULTIPLICITY-TRANSFER.md) combines exact local repeated-copy arrangements. The [last-row cofactor transfer](../results/rota-flag-block-tilings/UNRESTRICTED-LAST-ROW.md) and the [matroid witness transfer](../results/rota-flag-block-tilings/MATROID-WITNESSES.md) cover noncoset schedules with stated local completion data. [Grade switches](../results/rota-flag-block-tilings/GRADE-SWITCH-CYCLES.md), the [two-row cycle coefficient](../results/rota-flag-block-tilings/TWO-LATE-CYCLE-COEFFICIENT.md), the [one-sided sign formula](../results/rota-flag-block-tilings/ONE-SIDED-SIGNED-COEFFICIENT.md), and [paired-factor tests](../results/rota-flag-block-tilings/PAIRED-FACTOR-SIGNS.md) characterize aspects of the frozen alternating certificate. The [small-cut formula](../results/rota-flag-block-tilings/SIGNED-SMALL-CUTS.md) gives odd-shore cancellation, exact two-edge splicing, and connected nonzero masks at the stated already-known block-sum ranks.

The [supplement](../results/rota-flag-block-tilings/REPAIR-AUDIT.md) gives a quantitative repetition threshold for arbitrary matroids and two-row completion results with a prescribed prefix. It has an internal written review and finite checks. No Lean verification.

## 1/3–2/3 conjecture (method theorem)

[Written proof and audit](../results/one-third-two-thirds/PROOF.md); no Lean formalization or independent review, including the written [rank-one](../results/one-third-two-thirds/RANK-ONE-BOUNDARY.md) and [one-sided limit](../results/one-third-two-thirds/ONE-SIDED-LIMIT.md) follow-ups. The [chain-star theorem](../results/one-third-two-thirds/CHAIN-STAR-SEAM.md) is likewise written only, as are the [golden partition](../results/one-third-two-thirds/GOLDEN-CHAIN-STAR.md) and [seam chain](../results/one-third-two-thirds/SEAM-CHAINS.md) refinements and the [two-chain transfer](../results/one-third-two-thirds/TWO-CHAIN-INTERFACE.md), [interface associations](../results/one-third-two-thirds/INTERFACE-FKG.md), and [crossing obstruction](../results/one-third-two-thirds/CROSSING-OBSTRUCTION.md). The conjecture remains open. The [interface threshold criteria](../results/one-third-two-thirds/INTERFACE-THRESHOLD-GOLD.md) are also written only. The [survival-weighted sweep](../results/one-third-two-thirds/SURVIVAL-WEIGHTED-SWEEP.md) bounds late jumps, the [exact reinsertion count](../results/one-third-two-thirds/INTERFACE-EXACT-JUMP.md) gives a two-sided test, and [survival log-concavity](../results/one-third-two-thirds/SURVIVAL-LOG-CONCAVITY.md) constrains realizable weights. A [rank sweep](../results/one-third-two-thirds/INTERFACE-RANK-SWEEP.md) bounds the pooled no-crossing tail.

## Szymanski endpoint-switch certificate (method boundary)

[Written proof and audit](../results/szymanski-almost-all/ENDPOINT-SWITCH.md); no Lean formalization. The [residual rematching theorem](../results/szymanski-almost-all/RESIDUAL-REMATCHING.md) is also written only, as is its [exchange-distance follow-up](../results/szymanski-almost-all/EXCHANGE-DISTORTION.md). The [antipodal repair construction and obstruction](../results/szymanski-almost-all/ANTIPODAL-REPAIR.md) also have no Lean formalization. The [four-start result](../results/szymanski-almost-all/FOUR-START.md) uses a written lift and exact finite certificates; it is not formalized. The [repetition-coset extension](../results/szymanski-almost-all/REPETITION-COSETS.md) is a written result only. Unrestricted routing remains open.

## List Edge-Coloring (method barrier)

[Written proof and audit](../results/list-edge-coloring/PROOF.md); no Lean formalization. The [absorbing-bands theorem](../results/list-edge-coloring/ABSORBING-BANDS.md) and [prefix-slack theorem](../results/list-edge-coloring/PREFIX-SLACK.md) are written only as well. The full conjecture remains open.

## Hajós cycle decomposition (partial theorem)

[Written proof and audit](../results/hajos-cycle-decomposition/PROOF.md); no Lean formalization. The full conjecture remains open.

## Tutte 3-flow terminal pairing (partial theorem)

[Written proof and audit](../results/tutte-three-flow/PROOF.md); no Lean formalization. This includes the forest-incidence transfer and girth barrier. [Fixed-routing hardness](../results/tutte-three-flow/ALIGNED-COMPLETION-HARDNESS.md) is also a written proof only. The unrestricted conjecture remains open. The [one-sided saturation theorem](../results/vizing-representative-projections/ONE-SIDED-SATURATION.md) gives a separate weighted bound and attains factor one when just one factor has fibers at least as large as the other factor’s domination number. The [neighborhood-block theorem](../results/vizing-representative-projections/NEIGHBORHOOD-BLOCK-PACKING.md) gives exact factor-one cases via envelope packing, including twofold expansions against unbounded families of toroidal partners. The [multifactor transfer and rook-graph boundary](../results/vizing-representative-projections/MULTIFACTOR-AND-ROOK-BOUNDARY.md) extend representative projections and delimit the fixed-width block certificate.

## Berge–Fulkerson parity-switch forests (partial theorem)

The [forest criterion](../results/berge-fulkerson/PROOF.md) now has a [Lean proof](../results/berge-fulkerson/FORMALIZATION.md). The original conjecture remains open. [Port matching](../results/berge-fulkerson/PORT-MATCHING.md) handles alternative rectangles.

[Universal boundary replacement](../results/berge-fulkerson/UNIVERSAL-BOUNDARY.md). An eight-vertex four-port network gives exact parity-preserving cubic replacements at arbitrary arity. Direct written audit only; no independent review or formal verification.

The [prescribed-pair theorem](../results/berge-fulkerson/PRESCRIBED-PAIR.md) has an [internal written review](../results/berge-fulkerson/PRESCRIBED-PAIR-AUDIT.md) and no Lean formalization. Unrestricted covers exist by construction on its output graphs.

## Tuza's shared-edge interface criterion (partial theorem)

[Written proof and audit](../results/tuza-conjecture/PROOF.md); no Lean formalization. Unrestricted Tuza remains open.

## Caccetta–Häggkvist deficient-vertex equality (partial theorem)

[Written proof and audit](../results/caccetta-haggkvist/PROOF.md). The [headline theorem and its extension](../results/caccetta-haggkvist/FORMALIZATION.md) are formalized in Lean, with Seymour’s second-neighbourhood theorem as an explicit hypothesis, as in the written proof. The supplements remain written. The original conjecture remains open.

[Abelian cyclic layers](../results/caccetta-haggkvist/ABELIAN-CYCLIC-LAYERS.md). No Lean formalization or independent mathematical review.

[Nonabelian layers and equality cases](../results/caccetta-haggkvist/NONABELIAN-LAYERS-AND-EQUALITY.md). No Lean formalization or independent review.

The [in-neighborhood criterion](../results/caccetta-haggkvist/deficient-in-neighborhoods.md) and [conditional cyclic descent](../results/caccetta-haggkvist/cyclic-support-descent.md) have an [internal written review and finite checks](../results/caccetta-haggkvist/INCOMING-AUDIT.md). No Lean formalization.

## Bressoud–Goulden’s unimodality conjecture

[Read the full verification receipt](lean-status-selected-receipts.md#receipt-1).

## Fu–Tang–Han–Zeng’s gamma-positivity conjecture for 123-avoiding derangements

[Read the full verification receipt](lean-status-selected-receipts.md#receipt-2).

## Erdős–Selfridge least-common-multiple exceptions

[Read checkpoint](lean-checkpoints-3.md#erdősselfridge-least-common-multiple-exceptions).

## Shapiro’s separated generators

[Read checkpoint](lean-checkpoints-3.md#shapiros-separated-generators).

## Erdős–Hajnal conjecture

The [purity equivalence](../results/erdos-hajnal-lifts/) has a written argument only. See the [written status table](lean-status-written.md). No Lean verification.

## Erdős–Hajnal local triangles and global cliques (partial theorem)

[Read checkpoint](lean-checkpoints-3.md#erdőshajnal-local-triangles-and-global-cliques-partial-theorem).

## Blázsik–Lemons one-intersection conjecture

[Read the full verification receipt](lean-status-selected-receipts.md#receipt-3).

## Erdős’s triangle-free bipartization conjecture (three-colour, domination, independent set and Vega partial theorems)

[Read the full verification receipt](lean-status-selected-receipts.md#receipt-4).

## Erdős’s triangle threshold at six colors

[Read the full verification receipt](lean-status-selected-receipts.md#receipt-5).

## Tree chromatic Ramsey numbers (partial)

[Read the full verification receipt](lean-status-companion-receipts.md#receipt-1).

## Erdős–Szekeres on the least binomial gcd

[Read checkpoint](lean-checkpoints-4.md#erdősszekeres-on-the-least-binomial-gcd).

## Mubayi’s non-jump interval question

[Read checkpoint](lean-checkpoints-3.md#mubayis-non-jump-interval-question).

## Heinig’s Andrásfai bipartification conjecture

[Read the full verification receipt](lean-status-selected-receipts.md#receipt-6).

## Erdős’s arbitrary-cardinal bipartization conjecture

[Read checkpoint](lean-checkpoints-3.md#erdőss-arbitrary-cardinal-bipartization-conjecture).

## Tree reconstruction after long subdivisions

[Read checkpoint](lean-checkpoints-2.md#tree-reconstruction-after-long-subdivisions).

## Cioba–Savvas shutout number conjecture

[Read the full verification receipt](lean-status-selected-receipts.md#receipt-7).

## Universal Gaussian cold spots of dual type A

[Read checkpoint](lean-checkpoints-3.md#universal-gaussian-cold-spots-of-dual-type-a).

## Gaussian cold spots of type-A root lattices

[Read the full verification receipt](lean-status-selected-receipts.md#receipt-8).

## Leech lattice cold-spot limit

[Read the full verification receipt](lean-status-selected-receipts.md#receipt-9).

## Erdős’s edge-distance problem

[Read the full verification receipt](lean-status-selected-receipts.md#receipt-10).

## Pattern packing and four-cycle partial results

[Read the full verification receipt](lean-status-selected-receipts.md#receipt-11).

## Transversals of maximum independent sets

[Read checkpoint](lean-checkpoints-4.md#transversals-of-maximum-independent-sets).

## Book domination roots and monophonic circulants

[Read checkpoint](lean-checkpoints-3.md#book-domination-roots-and-monophonic-circulants).

## Erdős–Sauer decomposition conjecture

[Read checkpoint](lean-checkpoints-3.md#erdőssauer-decomposition-conjecture).

## Written results from the November 26 group

[Read checkpoint](lean-checkpoints-4.md#written-results-from-the-november-26-group).

## Wang–Yang's Fuss–Narayana conjecture

[Read checkpoint](lean-checkpoints-3.md#wangyangs-fussnarayana-conjecture).

## Circular-index certificates within the package memory limit

[Read checkpoint](lean-checkpoints-3.md#circular-index-certificates-within-the-package-memory-limit).

## Burstein’s A218225 enumeration conjecture

[Read checkpoint](lean-checkpoints-3.md#bursteins-a218225-enumeration-conjecture).

## Pomerance–Sárközy’s fluctuation conjecture

[Read checkpoint](lean-checkpoints-3.md#pomerancesárközys-fluctuation-conjecture).

## Novelli–Thibon's conjecture

[Read checkpoint](lean-checkpoints-3.md#novellithibons-conjecture).

## Gamma moments, log-concavity and real zeros for weighted complete graphs

[Read checkpoint](lean-checkpoints-3.md#gamma-moments-log-concavity-and-real-zeros-for-weighted-complete-graphs).

## Defant–Engen–Miller’s Lassalle refinement conjecture

[Read checkpoint](lean-checkpoints-3.md#defantengenmillers-lassalle-refinement-conjecture).

## Sobolewski–Ulas’s binary-partition exception regularity conjecture

[Read checkpoint](lean-checkpoints-3.md#sobolewskiulass-binary-partition-exception-regularity-conjecture).

## McNamara–Steingrímsson’s interval rank-unimodality conjecture

[Read checkpoint](lean-checkpoints-3.md#mcnamarasteingrímssons-interval-rank-unimodality-conjecture).

## Seven upper-half circular chromatic index certificates

[Read checkpoint](lean-checkpoints-3.md#seven-upper-half-circular-chromatic-index-certificates).

## Revised Tan–Zhou conjecture

[Read checkpoint](lean-checkpoints-3.md#revised-tanzhou-conjecture).

## Nuttall's conjecture

[Read checkpoint](lean-checkpoints-3.md#nuttalls-conjecture).

## Németh–Seberry–Shu conjecture

[Read checkpoint](lean-checkpoints-3.md#némethseberryshu-conjecture).

## Burstein’s descent-top shape-Wilf conjecture

[Read checkpoint](lean-checkpoints-3.md#bursteins-descent-top-shape-wilf-conjecture).

## Benfield–Lippard’s stable Waring-gap parity conjecture

[Read checkpoint](lean-checkpoints-3.md#benfieldlippards-stable-waring-gap-parity-conjecture).

## Ćurgus–Mascioni’s Fréchet root-matching extremizer question

[Read checkpoint](lean-checkpoints-3.md#ćurgusmascionis-fréchet-root-matching-extremizer-question).

## Ferroni–Morales–Panova’s cylindric Ehrhart-positivity conjecture

[Read checkpoint](lean-checkpoints-3.md#ferronimoralespanovas-cylindric-ehrhart-positivity-conjecture).

## Csordas–Vishnyakova conjecture

[Read checkpoint](lean-checkpoints-3.md#csordasvishnyakova-conjecture).

## Ma–Tang’s random subset-sum threshold conjecture

[Read checkpoint](lean-checkpoints-3.md#matangs-random-subset-sum-threshold-conjecture).

## Gravgaard–Lee’s Lüroth diameter question

[Read checkpoint](lean-checkpoints-3.md#gravgaardlees-lüroth-diameter-question).

## Ulas’s disjoint-block square-product conjecture

[Read checkpoint](lean-checkpoints-3.md#ulass-disjoint-block-square-product-conjecture).

## Braun–Bruegge’s minimum facet conjecture

[Read checkpoint](lean-checkpoints-3.md#braunbruegges-minimum-facet-conjecture).

## Feldheim–Feldheim’s weighted tail conjecture

[Read checkpoint](lean-checkpoints-3.md#feldheimfeldheims-weighted-tail-conjecture).

## Hajdu–Sárközy’s shifted-product total primitivity conjecture

[Read checkpoint](lean-checkpoints-3.md#hajdusárközys-shifted-product-total-primitivity-conjecture).

## Fractional powers of geometric sums and sharp coefficient-segment bounds

[Read checkpoint](lean-checkpoints-3.md#fractional-powers-of-geometric-sums-and-sharp-coefficient-segment-bounds).

## Gravgaard–Lee’s mixed upper/lower Lüroth conjecture

[Read checkpoint](lean-checkpoints-3.md#gravgaardlees-mixed-upperlower-lüroth-conjecture).

## Coulangeon–Lazzarini’s two-shell conjecture

[Read checkpoint](lean-checkpoints-3.md#coulangeonlazzarinis-two-shell-conjecture).

## Gravgaard–Lee’s mixed Lüroth sumset

[Read checkpoint](lean-checkpoints-3.md#gravgaardlees-mixed-lüroth-sumset).

## Gravgaard–Lee’s large-digit Lüroth sumset

[Read checkpoint](lean-checkpoints-3.md#gravgaardlees-large-digit-lüroth-sumset).

## Hajdu–Sárközy’s shifted-power perturbation conjecture

[Read checkpoint](lean-checkpoints-3.md#hajdusárközys-shifted-power-perturbation-conjecture).

## Parking-function excedance certificate

[Read checkpoint](lean-checkpoints-3.md#parking-function-excedance-certificate).

## Steinke–Zakynthinou’s agnostic VC learning conjecture

[Read checkpoint](lean-checkpoints-2.md#steinkezakynthinous-agnostic-vc-learning-conjecture).

## Steinke–Zakynthinou threshold theorem

[Lean proves the proper real-threshold case of Conjecture 6](../lean/Conjectures/SteinkeZakynthinou.lean). For every positive sample size the same measurable learner works for every iid labeled distribution and every fixed sample. Its outputs are finite closed thresholds. Lean bounds original paired-pool CMI by 3.83 nats or 6 bits and expected empirical excess by $`512/\sqrt n`$, including arbitrary ties and label noise. The source statement in bits with the infimum over all thresholds is `SteinkeZakynthinou.properThresholdTheorem_bits`. The written proof supplies separate efficiency and determinism extensions. The original formalization passed pinned kernel replay and a standalone audit of 806 declarations against the standard axiom whitelist. The sharpened source theorem is `SteinkeZakynthinou.properThresholdTheorem_source_sharp`.

Gröchenig’s upper-density result is excluded after a [checked earlier resolution](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/bounty-continuation-2026-11-21/grochenig-prior-resolution/). Its independent proof and verification receipts remain in [immutable Git history](https://github.com/1337isnot1337/solved-conjectures/blob/628270dc5e07d7924de265d2ac1beee4b5634b80/docs/verification/lean-grochenig-20261121/receipt.json). The reused KVZ results remain active.

The shared package is in [`lean`](../lean/).
It uses Lean **4.35.0** and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`, as pinned in the existing manifest.
The campaign has incorporated the source collection and layout through commit
`daad0edf918f12cd57f6b30d3f16b28e7a12d2c5`. Earlier receipts below retain their
original checked scope.

Unregistered proofs and their separate hosted checks are tracked in
[`lean-candidates.md`](lean-candidates.md). Their presence in the repository
does not expand the accepted scope in the table below.

At candidate snapshot `75df6294`, the six-speed classification-to-bound
adapter passed its 21-module closure and 284-theorem axiom audit. The
hyperplane residue and endpoint-component closures also passed, covering
26 modules/463 theorems and 29 modules/490 theorems respectively. Each job
rebuilt sources, checked the standard axiom whitelist, independently replayed
every project kernel object, and confirmed unchanged sources. These older receipts retain their original scope; the table below records
subsequent registrations. In particular, the adapter retains its five-speed
bound and primitive six-speed classification hypotheses. Exact job links and
scopes are in [`loneliness-75df-component-receipts.json`](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/loneliness-75df-component-receipts.json).

A complete formalization here means that Lean checks the mathematical conclusion
from the definitions in the indicated files. The correspondence between those
definitions and an external publication remains subject to mathematical review.
Published mathematical theorems that have not been formalized are hypotheses,
never additional Lean axioms.

The README uses ✅ for complete formalization of the stated result, 🟢 for
partial formalization with a computer-assisted proof, 🟡 for partial
formalization, and ⬜ when a result has no Lean verification. Essential computer-assisted
proofs are documented separately in the catalogue and result package.

The [Searles counterexample](../results/searles-counterexample/) uses an exact integer certificate. The [two checks](../results/searles-counterexample/PUBLICATION-REVIEW.md) are separate from the contributor's external formal work. This package has no shared Lean proof.

Results without Lean formalization are listed in [Written results without Lean formalization](lean-status-written.md).

| Note | Status | Checked scope and remaining gap |
| --- | --- | --- |
| Ulam decompositions of two odd-uniform hypergraphs | Complete | The [odd-uniform bounds](../lean/Conjectures/UlamOddResult.lean) give the partition and common-piece orders for two systems of each fixed odd uniformity at least five. [Scope](../results/ulam-odd-decompositions/README.md) |
| Ulam decompositions of triple systems | Complete | The [triple-system bounds](../lean/Conjectures/UlamUniversal.lean) give the worst-case order for every fixed number of systems at least two. For two systems the [common-piece estimate](../lean/Conjectures/UlamCommon.lean) is also proved. [Scope](../results/ulam-triple-decompositions/README.md) |
| Kostrykin–Makarov–Motovilov subspace perturbation conjectures | Complete | Lean proves [both strict angle bounds](../lean/Conjectures/KMMResult.lean) for possibly unbounded self-adjoint operators, existence and uniqueness of the spectral projections, and [sharpness](../lean/Conjectures/KMMSharp.lean) in dimension two. The best pointwise angle bound is a separate question. [Scope](../results/kmm-subspace-perturbation/README.md#verification) |
| Perron root of permanental compounds | Complete | The [finite-tape algorithm](../lean/Conjectures/CompoundTraceFpras.lean) includes a matching sampler, exact zero detection and a polynomial bound on binary and indexed operations for every tape. [Scope](../results/perron-root-permanental-compounds/README.md) |
| Grinshpan’s coefficient conjecture | Complete | Lean proves the [polynomial, determinant and several-variable inequalities](../lean/Conjectures/GrinshpanUnconditional.lean) and sharpness. Goodman’s unrestricted multivalent conjecture remains open. [Scope](../results/goodman-multivalent/README.md) |
| Fox–Sudakov’s eight-cycle exponent question | Complete | Lean proves the [ordinary and incident thresholds](../lean/Conjectures/EightCycleThreshold.lean), including Li’s positive result, and the [sparse order](../lean/Conjectures/EightCycleSparseFinal.lean). The sharp order between 1/3 and 2/3 remains open. [Scope](../results/fox-sudakov-eight-cycles/README.md) |
| Erdős’s minimum-degree problem for four-critical graphs | Complete | The [two bounds](../lean/Conjectures/Erdos1032Result.lean) give order n/log n for the maximum minimum degree of four-critical graphs at all large orders. The upper bound is due to Ethan Yang. [Scope](../results/erdos-1032-order/README.md) |
| Eze–Jajcay’s cage questions and the fixed-degree Moore bounds | Partial | The [exponential gap](../lean/Conjectures/CageMassResult.lean) holds on multiples of 257 at fixed degree and [disproves BB2](../lean/Conjectures/CageMassEnd.lean). The arbitrary-girth and arbitrary-diameter statements, including BB3, remain written. [Scope](../results/bermond-bollobas-cages/README.md) |
| Alon–Bucić–Sudakov’s fixed-power conjecture for locally Ramsey graphs | Complete | Lean proves the [lower bound and both negative answers](../lean/Conjectures/LocRamLower.lean), the [upper coefficient $`65/24`$ and the order of the global homogeneous sets](../lean/Conjectures/LocRamUpper.lean). The lower bound rests on [Methuku’s proof](https://github.com/methuku-git-hub/locally-ramsey-lean/blob/8b73c26e8647dc9347a6f5165e4deb59e7c8128d/Consequences.lean#L38-L54) of a stronger estimate, ported with credit. The [argument written here](../results/erdos-805-local-ramsey/LOWER.md) is different and is not formalized. [Scope](../results/erdos-805-local-ramsey/README.md#verification) |
| Malen’s five-colour sphere question | Complete | Lean proves that the measurable chromatic number is [exactly five](../lean/Conjectures/SphereFiveMain.lean) at radius $`1/\sqrt3`$ and on an interval below it. It also proves that four measurable colours leave positive area uncovered at every radius from $`1/\sqrt3`$ on except $`1/\sqrt2`$. [Scope](../results/malen-five-sphere/README.md#verification) |
| Biggs and Ito’s even-girth question and fixed-radius Moore bounds | Complete | The [uniform bounds](../lean/Conjectures/MooreUniformResult.lean) cover odd girth and diameter. For even girth and bipartite diameter the logarithmic bounds require a positive gap at h = 4 and 6. The [diameter-three bound](../lean/Conjectures/MooreNormResult.lean) has exponent 4/5. [Scope](../results/moore-fixed-radius/README.md) |
| Erdős’s additive irreducibility conjecture for perturbed squares | Complete | Lean proves the sharp lower limit 1, the attaining example, the sparse subsequence estimate for two infinite summands, and total primitivity with either convention for zero. [Proof](../lean/Conjectures/PerturbedSquaresSharp.lean) · [Details](verification/shared-lean-20261218.md#perturbedsquaressharp) |
| Chung–Erdős–Graham’s covering product problem | Complete | Lean proves both extrema and the tests for equality at all orders n ≥ r ≥ 3, including ties. The additional large-order classification and count remain written. [Proof](../lean/Conjectures/CoverProductMain.lean) · [Details](verification/shared-lean-20261218.md#coverproductmain) |
| Rohrbach’s two-stamp problem (Erdős 791) | Complete | Lean proves both limits, the maximum over probability measures, the bound above 0.40316 and the contradiction to the proposed value π/8. It also proves the finite brackets and the rounding error for every positive denominator. [Proof](../lean/Conjectures/RohrbachMain.lean) · [Details](verification/shared-lean-20261218.md#rohrbachbrackets) |
| Erdős–Freud sumsets and quasi-Sidon sets | Complete | Lean verifies the leading coefficient in Erdős 819, the sharp quasi-Sidon coefficient in 840 and the entire sumset curve in Pikhurko’s Problem 11. The numerical value of the autoconvolution constant is open. [819](../lean/Conjectures/Erdos819Final.lean) · [840 and Problem 11](../lean/Conjectures/SumCurveMain.lean) · [Details](verification/shared-lean-20261218.md#sumcurvemain) |
| Erdős’s logarithmic representation problem | Complete | For every prescribed positive constant, a single positive-integer set realizes that logarithmic limit along all integers, with the ordered and unordered conventions checked. The ordered ratio can approach from either prescribed side, using a separate infinite set for each direction. [Proof](../lean/Conjectures/LogBasisOneSided.lean) · [Details](verification/shared-lean-20261218.md#logbasisonesided) |
| Bollobás–Erdős–Tuza conjecture (Erdős 611) | Complete | For every fixed c strictly between zero and one some graphs require a linear number of vertices to meet their maximal cliques even when each such clique has size at least c times the graph order. The construction works for every sufficiently large order. The threshold has linear order, with its leading constant open. The earlier bounds for special graph classes remain separate. [Proof](../lean/Conjectures/Erdos611AllCliques.lean) · [Details](verification/shared-lean-20261218.md#erdos611allcliques) |
| Erdős’s nine-color critical graph conjecture | Complete | For every k at least seven, all sufficiently large orders admit edge-critical graphs with the stated quadratic lower coefficient and an explicit error of order three halves. At nine colors this gives 2/5 and disproves the predicted limit 1/3. A separate sequence realizes the coefficient with every proper subgraph colorable in fewer colors. The optimum and the six-color problem remain open. [Proof](../lean/Conjectures/Erdos917Critical.lean) · [Details](verification/shared-lean-20261218.md#erdos917critical) |
| Erdős–Graham’s proportional discrepancy question (Erdős 176) | Complete | For every positive discrepancy proportion, one signing of all integers works for every sufficiently large length, all starting points and all positive steps up to the stated exponential bound. At each fixed interior proportion the forcing length eventually exceeds every fixed exponential. [Proof](../lean/Conjectures/Erdos176Simultaneous.lean) · [Details](verification/shared-lean-20261218.md#erdos176simultaneous) |
| Unrestricted fast Johnson–Lindenstrauss embeddings | Complete | A finite distribution chosen before the data preserves every pair of distances and squared distances with probability at least 5/6. Lean checks the dimension and arithmetic cost, the submatrix bound and restricted isometry at every sparsity. [Proof](../lean/Conjectures/FastJLEmbeddings.lean) · [Details](verification/shared-lean-20261218.md#fastjlmain) |
| Costello–Elvin’s interval Ramsey multiplicity limit | Complete | For every homogeneous integer equation, the minimum monochromatic proportion for two colors converges. The template formula and the result on joint distributions for systems remain written proofs. [Proof](../lean/Conjectures/CostelloMain.lean) · [Details](verification/shared-lean-20261218.md#costellomain) |
| Dong–Mani–Pham–Tidor’s odd-length conjecture | Complete | One balanced coloring beats the random benchmark for every equation on a finite list. The proof covers every odd length from three upward, every fixed number of colors from two upward and the exact two-color perturbation formula. [Proof](../lean/Conjectures/OddEquationMain.lean) · [Details](verification/shared-lean-20261218.md#oddequationmain) |
| Saxton–Yu’s permanent conjecture | Complete | The weighted squarefree coefficient, nonzero permanent and exact essential-cover bound hold over every field of characteristic zero. Lean also proves the block and doubling results and the sharp term-rank bound. [Proof](../lean/Conjectures/SaxtonMain.lean) · [Details](verification/shared-lean-20261218.md#saxtonmain) |
| Faust–Tait’s fixed-order postage stamp limit | Complete | Lean proves Conjecture 1.5 for every fixed order at least two with integer or nonnegative denominations. The formulas for the constants, the iterated limit and the restricted problem remain in the written proof. [Proof](../lean/Conjectures/PostageMain.lean) · [Details](verification/shared-lean-20261218.md#postagemain) |
| The logarithmic gap in Fourier dimension | Complete | The [dimension bound](../lean/Conjectures/FourierSignDimension.lean) holds for all Boolean signs, and the [address examples](../lean/Conjectures/FourierSignSharp.lean) attain its order. The [adaptive tree](../lean/Conjectures/FourierSignDepth.lean) has depth exponent 0.49975. [Scope](../results/fourier-sparsity-dimension/README.md) |
| Allen–Böttcher–Skokan–Sudakov’s triangle-free packing question (all orders) | Complete | The [all-orders theorem](../lean/Conjectures/ABSSResult.lean) gives packing at n ≥ C Dd/log(2 + min(D,d)) with the first graph triangle-free, the explicit large-order estimate and the [balanced bound](../lean/Conjectures/ABSSOuterEstimate.lean). [Scope](../results/abss-triangle-free-packing/README.md) |
| Asymptotic degree conjecture for path-pairable graphs | Complete | The [two limits](../lean/Conjectures/PathPairResult.lean) give minimum maximum degree asymptotic to log n / log log n for even n and log f(k) asymptotic to k log k. [Scope](../results/path-pairable-degree/README.md) |
| Proper h-conflict-free coloring conjectures | Complete | The [list bounds](../lean/Conjectures/PCFResult.lean) prove both conjectures by taking equal lists. The separate random quartic result has a written proof. [Scope](../results/proper-conflict-free-coloring/README.md) |
| Triangle-free correspondence packing conjecture | Complete | For every C > 1 the [cover theorem](../lean/Conjectures/CliqueFreePackingSharpTriangle.lean) gives independent transversals partitioning a triangle-free cover of maximum degree at most d with part size ⌈Cd/log d⌉ for large d. The [specializations](../lean/Conjectures/CliqueFreePackingSharpResult.lean) give correspondence and list packings. [Scope](../results/triangle-free-correspondence-packing/README.md) |
| Clique-free correspondence packing conjecture | Complete | [Conjecture 15](../lean/Conjectures/CliqueFreePackingGeneral.lean) for every fixed forbidden clique size from three on. The [scope note](../results/clique-free-correspondence-packing/README.md#lean-verification) distinguishes the stronger triangle-free constant. |
| Kitaev’s half-order bound | Complete | [Half-order theorem](../lean/Conjectures/KitaevSharp.lean) for every order from four on. The [odd-order witness](../results/kitaev-word-representation/README.md#lean-verification) uses a separate lower bound from the literature. |
| Duke–Erdős–Rödl’s strong six-cycle problem | Complete | [Theorem](../lean/Conjectures/StrongSixAsymptotic.lean) for each fixed 0 &lt; β &lt; 1/2 and every sufficiently large order. The [cycle condition](../results/erdos-584-strong-c6/README.md#lean-verification) requires a four-cycle for incident edges and uses only retained edges. |
| Unavoidable hypergraphs in the dense range | Complete | [Theorem](../lean/Conjectures/UnavoidableDense.lean) for Conjecture 6.2 in every fixed uniformity at least two. Both bounds hold uniformly over the stated range of edge counts. The [other density ranges](../results/unavoidable-hypergraphs/README.md#lean-verification) in Question 6.1 remain outside this check. |
| Nuttall's conjecture | Complete | Literal cumulants are strictly sign-reverse regular on all ordered nonnegative grids through any prescribed finite order for all sufficiently large cumulant indices; the least index exists. |
| Plagne’s exact-order bound for additive bases | Partial | `PlagneExactOrder.conjecture28_of_ge_48` proves Plagne’s [Conjecture 28](../results/plagne-exact-order/README.md) for every $`h\ge48`$ with no hypotheses: periodicity of $`N\cdot A`$ and at least two representations of each of its elements, where $`N=h(h+1)/2+1`$. Kneser’s addition theorem is proved in the module as `kneser_general`. The orders $`3\le h\le47`$, the exact enumeration and the transfer to Conjecture 2 are not formalized. [Scope](../results/plagne-exact-order/FORMALIZATION.md) |
| Alexandersson’s graphical dist conjecture | Partial | Lean verifies the 71-vertex graph and its 310 edges, the triangle insertion law, exactly two nonreal roots of the computed coefficient polynomial, and every limiting root for each positive even order. The full orientation-count identity and convergence to the graph family remain in the written proof. [Formal scope and receipt](../results/alexandersson-graphical-dist/FORMALIZATION.md). |
| Alexandersson’s transportation polytope conjecture | Complete | Lean proves the full-support counterexample and the square-root-logarithmic growth of nonreal roots, counted with multiplicity, for the Ehrhart numerators of the actual lattice polytopes. [Lean theorems and verification receipt](../results/alexandersson-transportation/FORMALIZATION.md). |
| Kempton–Zaitzeff–Muthuprakash’s normalized Nordhaus–Gaddum conjecture | Complete | `NormalizedNordhausGaddum.normalized_nordhaus_gaddum` proves the [theorem](../results/normalized-nordhaus-gaddum/README.md): there is a constant $`c>0`$ such that every simple graph on $`n\ge3`$ vertices satisfies $`\lambda_2(\mathcal L(G))+\lambda_2(\mathcal L(\overline G))\le2-c/\sqrt n`$. The normalized Laplacian and its second-smallest eigenvalue are defined from Mathlib’s Hermitian spectrum. Sharpness of the rate is not formalized. [Scope](../results/normalized-nordhaus-gaddum/FORMALIZATION.md) |
| Wang–Yang's Fuss–Narayana conjecture | Complete | All six matrices of Conjecture 4.1 for every integer parameter `m ≥ 2` and every finite minor: TN for `[B(n, k)]`, `[A(n, k)]`, `[B(n, n - k)]`, `[A(n, n - k)]`, and STP for `[B(n + k, k)]`, `[A(n + k, k)]`, including self-contained Lean proofs of Krattenthaler Lemma 3, Cauchy–Binet, and Galvin–Pacurar Theorem 1.2. Five-module strict build, 322-declaration all-owned axiom audit (270 theorems), and stock-kernel replay passed. [Lean scope and receipt](../results/wang-yang-fuss-narayana/FORMALIZATION.md). |
| Xie–Xu for two successive matroid quotients | Partial | `XieXuMatroidQuotients.xie_xu_quotient_chain` proves the [weighted inequality](../results/xie-xu-matroid-quotients/README.md) for quotient chains without the extra matroid constraint, with its binomial form and the grouped-pair case. Two published Lorentzian-polynomial facts enter as the explicit hypotheses `IndepPolyLorentzian` and `ComplPolyLorentzian`. `feasible_isAdditive2Matroid` is unconditional. The extra constraint and the covering of all rank-drop-two quotients are not formalized. [Scope](../results/xie-xu-matroid-quotients/FORMALIZATION.md) |
| Pantone–Bóna’s second-largest-terminal asymptotic conjecture | Partial | Lean verifies the literal four-pattern class, its canonical split by a unique marker gap, the binomial interleaving count, and the block-deletion lemma for tableau walks. The exact leading amplitude follows in Lean from explicit counting and gap estimates. [Lean scope](../results/pantone-bona-second-largest-terminal/FORMALIZATION.md) |
| Hartke–Stolee–West–Yancey matching-excess conjecture | Complete | Original Conjecture 9.15 for actual finite simple graphs, with exact extremal stabilization and quantitative bounds for both constants and tail minima. All 22 strict sources, the all-owned/private audit and exact stock replay passed. [Scope](../results/hartke-stolee-west-yancey-matching-excess/FORMALIZATION.md) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-hartke-matching-excess-complete-20261124-162051/receipt.json). |
| Distinct products at even orders | Partial | `Erdos425EvenProducts.erdos425_even_products` proves the [bound](../results/erdos-425-even-products/README.md) $`\lvert A\rvert\le\pi(n)+C_r n^{1/2+2/(3r)}/(\log n)^{3/2+2/r}`$ for every even $`r\ge4`$ and $`n\ge2`$. Janzer’s rainbow cycle theorem and the Naor–Verstraëte bound enter as the explicit hypotheses `JanzerRainbowCycleBound` and `NaorVerstraeteBound`. The square-product variant is not formalized. [Scope](../results/erdos-425-even-products/FORMALIZATION.md) |
| Chappelon–Ramírez Alfonsín–Stamate’s leaf-type conjecture | Complete: original Conjecture 4.4 refuted | Lean verifies the genus-66 leaf of type 33 using actual numerical-semigroup leaf and pseudo-Frobenius definitions. The separate family and sharp asymptotic remain written only. [Scope and source](../results/chappelon-ramirez-stamate-leaf-type/LEAN.md). |
| Feldheim–Feldheim’s weighted tail conjecture | Complete original Conjecture 1 | Every positive weight below one and arbitrary independent nonnegative noncompact laws, including atoms; literal infinite limsup. Norm and finite-threshold supplements remain unformalized. [Scope](../results/feldheim-weighted-tail/FORMALIZATION.md) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/feldheim-weighted-tail/verification/receipt.json). |
| Hajdu–Sárközy’s shifted-power perturbation conjecture | Complete original conjecture and general-shift symmetric-difference theorem | All exponents at least two, actual little-o counts, arbitrary nontrivial positive factor sets, and every finite modification. Eleven modules passed strict compilation, complete declaration/axiom audit, and stock replay. The weaker retained-limsup supplement remains unformalized. [Scope](../results/hajdu-sarkozy-shifted-power-perturbations/FORMALIZATION.md). |
| Hajdu–Sárközy’s shifted-product total primitivity conjecture | Complete original conjecture, summable-family theorem and two-variable perturbations | Every exponent pair, every nonzero shift, actual real-threshold counts and every finite modification. Twenty-four modules passed strict compilation, complete axiom audit and stock replay; thirteen modules are new. The optional extension to more than two variables is not separately formalized. [Scope](../results/hajdu-sarkozy-shifted-products/FORMALIZATION.md). |
| Ruzsa’s question on progressions in uniform sets | Complete | [Both theorems and Problem 3.2](../lean/Conjectures/RuzsaUniform.lean), including exact cardinalities, the simultaneous limit superior and the nonzero Fourier fourth moment. [Proof and audit](../results/ruzsa-uniform-progressions/audit.md) · [Receipt](verification/ruzsa-uniform-20261213/receipt.json). |
| Erdős–Galvin–Hajnal’s link-path partition problem | Partial | `EGHLinkPathPartition.pair_coloring_lemma` proves the new ZFC [lemma](../results/erdos-galvin-hajnal-link-path-partition/README.md) with no hypotheses: every triple system on any vertex set that avoids the three-edge tight path has a three-bounded pair coloring in which every edge has two equally colored pairs. `aleph1_arrow_T4_of_rainbowR` derives the positive partition relation on $`\omega_1`$ from the rainbow partition statement, the explicit hypothesis `RainbowR`. The consistency of that statement, the negative relation under CH and the independence conclusion are not formalized. [Scope](../results/erdos-galvin-hajnal-link-path-partition/FORMALIZATION.md) |
| Erdős–Galvin–Hajnal’s Shelah-graph avoidance problem | Partial | `EGHShelahGraphAvoidance.exists_shelahFree_aleph1Chromatic_iff` proves the ZFC [reduction](../results/erdos-galvin-hajnal-shelah-graph-avoidance/README.md) with no hypotheses: a Shelah-free $`\aleph_1`$-chromatic graph on $`\omega_1`$ exists if and only if an uncountably chromatic graph of Hajnal–Máté type on $`\omega_1`$ exists. The model theorems for $`V=L`$ and the Avraham–Devlin–Shelah model, and hence the independence conclusion, are not formalized. [Scope](../results/erdos-galvin-hajnal-shelah-graph-avoidance/FORMALIZATION.md) |
| Ma–Tang’s random subset-sum threshold conjecture | Complete for the original conjecture | Exact real-log limsup, the written third-log correction and convergence on the mixed orders. The separate bounded-remainder refinements remain unformalized. [Lean scope](../results/ma-tang-random-subset-sums/FORMALIZATION.md) · [Exact receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/ma-tang-random-subset-sums/verification/limsup-receipt.json). |
| Féray’s cycle limits for positive non-power words | Complete | Lean proves the uniform marked-cycle limit and the ranked Poisson–Dirichlet limit for every fixed positive non-power word. [Checked statements](../results/feray-nonpower-words/FORMALIZATION.md#the-checked-statements) and [reproduction](../results/feray-nonpower-words/FORMALIZATION.md#reproduction). Lean also proves the [three joint-supplement conclusions](../results/feray-nonpower-words/JOINT-LEAN.md#scope-and-reproduction). |
| Féray’s conjugate-power word-measure conjectures | Complete | Lean proves total-variation mixing for the exact word, the uniform limit for the marked cycle, the ranked Poisson–Dirichlet limit and the sharp leading term with a quadratic remainder. The proof bounds intermediate characters by counting marked subsets along cycles. [Theorems and verification](../results/feray-conjugate-power-word/MIXING-REDUCTION.md#unconditional-conclusions). |
| Guy’s Sylver Coinage Question 11 | Complete | `SylverCoinageGrundyFour.every_nat_is_grundy_of_option_of_four` proves the [coverage theorem](../results/sylver-coinage-grundy-four/README.md) with no hypotheses: every natural number is the Grundy value of a position one move after 4. `omega_add_one_le_grundy_four` gives $`G(\{4\})\ge\omega+1`$. The game, its well-foundedness and ordinal Grundy values are defined in the module. The finite-state certificates and the open upper bound are separate and not formalized. [Scope](../results/sylver-coinage-grundy-four/FORMALIZATION.md) |
| Larsson–Saha–Yokoo’s Figure 17 question | Complete | `LSYFigure17.figure_17` identifies the losing positions of every scaled game with the three families, and `LSYFigure17Grundy.complete_value` gives the unique Sprague–Grundy function. [Port record](../results/lsy-figure-17-arithmetic-additive/AUDIT.md#lean-port). |
| Hofstadter’s consecutive-sum sequence | Partial | `Erdos423Hofstadter.omission_lower_bound_of_shortIntervalPrimes` proves the [omission theorem](../results/erdos-423-hofstadter/omissions.md): a set in which every large element is a sum of at least two consecutive smaller elements omits at least $`\log X/(600\log\log X)`$ integers up to $`X`$. `hofstadter_sub_self_lower_bound_of_shortIntervalPrimes` gives $`a_n-n\ge\log n/(600\log\log n)`$. A count of primes in short intervals, a consequence of the prime number theorem with the de la Vallée Poussin error term, enters as the explicit hypothesis `ShortIntervalPrimes 23`. The growth theorem is not formalized. [Scope](../results/erdos-423-hofstadter/FORMALIZATION.md) |
| Fernandes et al.’s two-token chromatic conjecture | Complete for Conjecture A.1 | [Lean](../lean/Conjectures/FernandesTwoTokenChromatic.lean) builds the eleven-vertex graph from the five cycle factors and proves it is connected and not complete, with `χ(G) = 6` and `χ(F₂(G)) = 5`. It refutes both the only-if direction and the two-sided classification over all finite graphs. The supplementary [join family](../results/fernandes-two-token-chromatic/JOINS.md) is not formalized. |
| Bevan’s two-coin asymptotic (OEIS A165885) | Complete | [Lean](../lean/Conjectures/BevanTwoCoin.lean) defines $`a(n)`$ as the least sum of a finite set of positive integers paying every amount up to $`n`$ with at most two coins, and proves $`a(n)/n^{4/3}\to\frac34\sqrt[3]{2}`$. NHLOCAL’s Lean 4.19 original was ported with the renamings recorded in the [audit](../results/bevan-two-coin-asymptotic/AUDIT.md). |
| Erdős–Galvin–Hajnal’s repeated-pair partition problem | Partial | `EGHRepeatedPairPartition.pairRainbow_implies_arrowT6` proves the [positive direction](../results/erdos-galvin-hajnal-repeated-pair-partition/README.md) $`\aleph_1\to(\aleph_1,T_6)^3`$ from the two-bounded pair-rainbow relation, the explicit hypothesis `PairRainbow`. The combinatorics of the new forcing are proved as plain poset theorems with no hypotheses: free amalgamation keeps the canonical property and omits $`T_5`$ and $`T_6`$, the Δ-system lemma, the Knaster and ccc properties on $`\omega_1`$, and the density step. Forcing metatheory, the consistency of the rainbow relation and the independence conclusion are not formalized. [Scope](../results/erdos-galvin-hajnal-repeated-pair-partition/FORMALIZATION.md) |
| Xu–Zhou’s diameter–Laplacian conjecture | Complete for Conjecture 1.1 | Lean proves the original all-parameter bound for the actual connected simple graph and the closed interval, with eigenvalue multiplicity. It also proves attainment for unbounded `c` using `4*t+1` layers and `t` doubled layers. [Lean scope](../results/xu-zhou-laplacian-diameter/FORMALIZATION.md). |
| Pomerance–Sárközy’s fluctuation conjecture | Partial | The quarter-root Gaussian law and the square-root convergence in probability hold for the original count on the full uniform sample. The written proof supplies the single density-one set and the second-moment asymptotic. [Lean scope](../results/pomerance-sarkozy-fluctuations/FORMALIZATION.md#headline-arithmetic-limits). |
| Ulas’s disjoint-block square-product conjecture | Complete | Original Conjecture 4 and the stronger common-length theorem at every positive length. The nine-module strict build, owned-declaration axiom audit, and kernel replay passed. [Scope](../results/ulas-disjoint-square-blocks/FORMALIZATION.md) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/ulas-disjoint-square-blocks/verification/receipt.json). |
| Mobile general position complexity | Partial | `MobileGPComplexity.mobAtLeast_iff_reconf` and its three companions prove the correctness of the [reduction](../results/mobile-general-position-complexity/README.md) for finite graphs with two proper four-colourings. A proper four-colouring reachability instance is a yes-instance if and only if the host graph meets the mobile general position threshold, also with a supplied initial set and for complete mobility. For a nonempty source graph, `host_structure` proves that the host is connected, has diameter two and has a majority of universal vertices. PSPACE membership and hardness, the polynomial size of the reduction and the cited Bonsma–Cereceda theorem are not formalized. [Scope](../results/mobile-general-position-complexity/FORMALIZATION.md) |
| Revised Tan–Zhou conjecture | Complete | Exact Hausdorff dimension with unreduced Lüroth denominators and every lower order, including zero and infinity. Strict compilation, all-owned axiom audit, and stock-kernel replay passed. [Lean formalization](../results/revised-tan-zhou-luroth/FORMALIZATION.md) · [local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/revised-tan-zhou-luroth/verification/receipt.json). |
| Erdős–Pomerance distinct multiples | Complete | `Erdos711DistinctMultiples.main_bounds` proves the [prime reduction](../results/erdos-711-distinct-multiples/README.md) with no hypotheses: with $`L=\lceil P(12n)/(4n)\rceil`$, $`H(n)\ll nL^2\log n`$ and $`f(n)\ll L^3\log n`$. `equivalence` shows that $`P(n)=n^{1+o(1)}`$, $`H(n)=n^{1+o(1)}`$ and $`f(n)=n^{o(1)}`$ are equivalent. The prime count in fixed-ratio intervals is proved from Mathlib’s Chebyshev bounds. [Scope](../results/erdos-711-distinct-multiples/FORMALIZATION.md) |
| Gravgaard–Lee’s mixed Lüroth sumset conjecture | Complete | Proves that the mixed bounded-digit Lüroth sum represents every residue modulo one, with an explicit ordinary interval in the sum. |
| Erdős–Sárközy squarefree sumsets | Partial | `Erdos1109SquarefreeSumsets.energy_bound` proves the [energy bound](../results/erdos-1109-squarefree-sumsets/README.md) $`E(A)\le\lvert A\rvert^{3-c/\log\log N}`$ with no hypotheses. `size_bound_of_supEstimate_of_yuLemma4` gives $`\lvert A\rvert\le N^{11/15-c'/\log\log N}`$ from a large-sieve sup estimate and Yu’s four-fraction count, the explicit hypotheses `SupEstimate` and `YuLemma4`. [Scope](../results/erdos-1109-squarefree-sumsets/FORMALIZATION.md) |
| Gravgaard–Lee’s large-digit Lüroth sumset conjecture | Complete | Gives a positive-length ordinary sum interval for every lower digit threshold, using two expansions whose combined digits strictly increase. |
| Kotrbčík et al.’s double-torus coloring question | Partial | `GrunbaumEvenDoubleTorus.exists_even_double_torus_triangulation_without_grunbaum_coloring` proves with no hypotheses that the [explicit example](../results/grunbaum-even-double-torus/README.md) is an even, loopless triangulation, given as a rotation system with 7 vertices, 27 edges and 18 faces. It has Euler characteristic $`-2`$, a nonseparating digon and no Grünbaum coloring. The non-colorability is a kernel-checked search. Minimality, uniqueness, the other surfaces and the topological reading of the combinatorial conditions are not formalized. [Scope](../results/grunbaum-even-double-torus/FORMALIZATION.md) |
| Gravgaard–Lee’s Lüroth diameter question | Complete | Exact positive sum hull for actual infinite expansions and the exact threshold for coverage modulo one. The strict build, owned-declaration axiom audit, and stock-kernel replay passed. [Lean formalization](../results/gravgaard-lee-diameter-condition/FORMALIZATION.md) · [local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/gravgaard-lee-diameter-condition/verification/receipt.json). |
| Prescribed dice tournaments and recurring ties | Partial | `JeffriesDiceTournaments.exists_dice_sign_pattern` proves the [finite construction](../results/jeffries-dice-tournaments/proof.md) with no hypotheses. For every antisymmetric prescription of wins and ties at roll counts 1 through $`m`$, some fair dice with positive integer labels realize it, and a prescribed win has probability above one half. `exists_dice_exact_margins` realizes every sufficiently small antisymmetric array of rational margins exactly. The [recurrence theorem](../results/jeffries-dice-tournaments/ties.md) is not formalized. [Scope](../results/jeffries-dice-tournaments/FORMALIZATION.md) |
| Gravgaard–Lee’s mixed upper/lower Lüroth conjecture | Complete | Exact interval equality and original modulo-one conclusion for every k≥2, with actual infinite upper/lower expansions. All 12 strict sources, the complete axiom audit and exact stock replay passed. [Scope](../results/gravgaard-lee-upper-lower-luroth/FORMALIZATION.md) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-gravgaard-lee-upper-lower-complete-20261124-162051/receipt.json). |
| Erdős–Pomerance’s mean matching conjecture | Partial | `ErdosPomeranceMeanMatching.mean_upper_bound_of_BFT_Mertens` proves the [upper bound](../results/erdos-pomerance-mean-matching/PROOF.md) $`\frac1L\sum_{m\le L}f(n,m)\ll n(\log n)^2\log\log n/\log\log\log n`$, and `upper_tail_of_BFT_Mertens` the tail estimate. Both assume two explicit hypotheses: `BFTSieveHypothesis`, a sieve consequence of Banks–Ford–Tao that includes the proof’s choice of parameters, and `MertensProductHypothesis`, a Mertens product bound. The encoding, CRT uniformity, late-prime induction and union bound are proved. The lower bound and the prime asymptotic are not formalized. [Scope](../results/erdos-pomerance-mean-matching/FORMALIZATION.md) |
| Dougherty-Bliss–Galván–Polley–Shuster’s separable derangement conjecture | Partial | Lean checks the actual direct and skew displacement shifts, diagonal fiber counts, and the separation of distinct children at skew nodes. Lean constructs the alternating tree permutations and verifies the finite spine-record counts. Lean checks the exact tree enumeration, critical weights, and conditional transfer from finite record probabilities. The asymptotic and almost-sure hit arguments remain. [Scope and receipt](../results/separable-derangements-limit/FORMALIZATION.md). |
| McNamara–Steingrímsson’s interval rank-unimodality conjecture | Complete | Original Conjecture 9.4, with the exact three literal rank counts and strict dip. [Lean proof and receipt](../results/mcnamara-steingrimsson-rank-unimodality/FORMALIZATION.md). |
| Strict growth for rectangular density | Partial | `BulinskiRectangularDensity.finite_growth` and `infinite_growth` prove the [quantitative strict growth](../results/bulinski-rectangular-density/PROOF.md) $`d_R(A+rB)\ge\alpha+\frac{\beta-\alpha}{\beta-s}(s^{1-q}\beta^q-s)\gt\alpha`$ for finite and growing boxes with $`0\in B`$, $`0\lt r\lt k`$ and $`0\lt\alpha\lt\beta`$, from Bulinski’s truncated Plünnecke inequality, the explicit hypothesis `TruncatedPlunnecke`. `finite_comparison` and `infinite_comparison` prove $`d_R\le H(d_T)`$ with no hypotheses. Sharpness of the comparison, the case $`\beta\le\alpha`$ and the [row estimates](../results/bulinski-rectangular-density/ROWS.md) are not formalized. [Scope](../results/bulinski-rectangular-density/FORMALIZATION.md) |
| Shumyatsky’s conjugate prime-spectrum conjecture | Partial | Lean proves the exact finite-group statement under four explicit finite-simple-group automorphism and generation inputs. It checks the abelian and nonabelian reductions, actual factor actions, local lifts under those hypotheses, and Gaschütz’s lifting lemma. [Scope and receipts](../results/shumyatsky-conjugate-prime-spectrum/FORMALIZATION.md). |
| Dukes’s revstack interlacing conjecture | Partial | Lean proves the literal Eulerian enumeration for every order at least three and the first strict root interlacing transition. The uniform root estimates remain in the written proof. [Lean scope](../results/dukes-revstack/FORMALIZATION.md). |
| Almirón–Moyano-Fernández’s Wilf-module questions | Complete | Lean proves the threshold-two counterexample family, all six normalized module clauses, the gap-antichain classification and the exact thresholds over every two-generated semigroup. [Scope and receipt](../results/almiron-moyano-wilf-module-questions/LEAN.md). |
| Aistleitner–Blomer–Radziwiłł on bounded gaps with Poissonian correlations | Partial | `PoissonCorrelationsBoundedGaps.main_theorem` proves the [main theorem](../results/poisson-correlations-bounded-gaps/PROOF.md) with no hypotheses for the explicit sequence. It is strictly increasing with $`\gamma_N/N\to1`$, every gap is less than 3 and the limsup of the gaps is 3. The ordered pair and triple correlations converge to the Poisson values for all bounded intervals. The finite-order bounds on $`G_k`$ and the interpolation note are not formalized. [Scope](../results/poisson-correlations-bounded-gaps/FORMALIZATION.md) |
| Defant–Engen–Miller’s Lassalle refinement conjecture | Partial | Lean checks all 53 base rows, the eventual interval and error bounds, and the Bessel root bracket. The exact permutation conjecture follows conditionally on the count bridge and classical Bessel product data. [Lean scope](../results/defant-engen-miller-lassalle/FORMALIZATION.md). · [External Lean](verification/prior-art-audit-20261214/lean-credit.md) |
| Sagan–Wilson’s plactic coefficient-mode conjecture | Partial | Lean disproves Conjecture 7.3(d) from the insertion tableaux of actual centralizing words. For length ten the fifth and sixth binomial coefficients are 75,095 and 88,704. The asymptotic mode theorem remains in the written proof. [Lean scope](../results/sagan-wilson-plactic-mode/FORMALIZATION.md) |
| Juhnke’s arbitrary-step lattice-path log-concavity conjecture | Complete | Log-concavity and unimodality of the literal original path counts for every dimension `d ≥ 2` and every step count. All 18 modules passed strict compilation, the all-owned audit (577 declarations, 502 theorems), and stock-kernel replay. [Scope and receipt](../results/juhnke-lattice-paths/LEAN-AUDIT.md). |
| Brown–Cameron’s independence-root sector and stability problems | Complete | `BrownCameronStability.brown_cameron_stability` proves the [theorem](../results/brown-cameron-stability/PROOF.md) using only the standard axioms. For every fixed $`0\lt p\lt1`$ the limsup over $`n`$ of the probability that the independence polynomial of $`G(n,p)`$ has a root with positive real part is at least $`1-e^{-(1-p)^2}`$. The limsup of the probability that its coefficients are not log-concave is at least $`1-e^{-(1-p)}`$. The root obstruction, second-moment concentration and avoidance estimate are all proved. [Scope](../results/brown-cameron-stability/FORMALIZATION.md) |
| Athanasiadis–Chapoton’s polar preorder duality conjecture | Complete | Lean proves Conjecture 6.2 for every finite preorder. The actual polar dilates have equivalent lattice-point sets, hence equal Ehrhart series and numerators. The real transfer is a positively homogeneous homeomorphism. [Lean scope](../results/athanasiadis-chapoton-polar-duality/FORMALIZATION.md) |
| Gawron–Miska–Ulas’s Thue–Morse valuation conjecture | Complete | Lean proves the literal disproof of Conjecture 5.2 using exponent 17 and verifies the aligned family for every k ≥ 11. All three modules passed strict compilation, the all-owned axiom audit and stock-kernel replay. [Lean](../lean/Conjectures/ThueMorseValuation.lean) · [Local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-thue-morse-valuation-20261124/receipt.json). |
| Sobolewski–Ulas’s binary-partition exception regularity conjecture | Partial | Lean proves the exact source-layer power-of-two obstruction, all actual partition congruences, and inclusion in the exception set. The converse of Legendre’s criterion and the Cobham–Durand implication remain external. [Lean scope](../results/sobolewski-ulas-exception-regularity/FORMALIZATION.md). |
| Gawron–Ulas’s partition-sign nonperiodicity conjecture | Complete for the original conjecture | Lean proves non-eventual periodicity of the signs for parts congruent to 1 modulo 3. The stronger sign assertions on every index progression and for other part moduli remain in the written proof. [Lean scope and receipt](../results/gawron-ulas-partition-signs/FORMALIZATION.md). |
| Steinerberger’s greedy-energy Fourier conjecture | Complete | An actual infinite van der Corput sequence satisfies the greedy rule and violates every eventual logarithmic bound for the stated weighted absolute Fourier sum. Four modules, complete owned/private axiom audit and stock-kernel replay; sharp-constant and all-tie-breaking supplements remain unformalized. |
| Ćurgus–Mascioni’s Fréchet root-matching extremizer question | Partial: nonuniqueness counterexample | Every quadratic has a matching of cost at most one and a continuum of pairwise inequivalent quadratics attain it. General attainment and the cubic comparison are not formalized. [Lean scope](../results/curgus-mascioni-frechet/FORMALIZATION.md). |
| Chern–Fu–Lin’s three-statistic equidistribution conjecture | Complete | For every length and prescribed set of left-to-right minimum positions, Lean equates the fibres of the right-to-left maximum count and inverse descent count on the two literal classes. [Theorem and verification](../results/chern-fu-lin-three-statistic/FORMALIZATION.md). |
| Gawron–Miska–Ulas’s Thue–Morse sign-density conjecture | Complete disproof of original Conjecture 5.8 | Stabilized coefficients of the actual infinite formal product, nonvanishing, signed-block identities, both cardinality bounds for every finite prefix, infinitude and nonzero lower density. Strict compilation, all-owned audit (250 declarations, 212 theorems, 119 private declarations), and independent replay of all three modules passed. The stronger exact-density theorem is separate. [Scope and receipt](../results/gawron-miska-ulas-thue-morse-sign-density/LEAN.md). |
| Fan–Tringali’s power-monoid length-set conjecture | Complete original 2018 conjecture | Both power monoids of every Dedekind-finite monoid with infinitely many distinct positive powers, and the exact reduced natural-number system. All 18 modules passed strict source builds, the complete declaration/axiom audit and stock kernel replay. Survey irreducibles, multiplicities and relative cancellativity remain unformalized. [Scope](../results/fan-tringali-power-monoid-lengths/LEAN.md). |
| Sokal’s Apéry moment threshold | Partial | Lean excludes every parameter with 0 < x ≤ 1/40 and an open neighborhood of one quarter. It checks the moment continuation and the lower-endpoint obstruction under the torus transform identity. The identity and the saddle cusp remain unformalized. [Lean scope](../results/sokal-apery-moment-threshold/FORMALIZATION.md) |
| Burstein’s descent-top shape-Wilf conjecture | Complete | Both original conjectures fail on one valid Ferrers board with suffix 1. The stronger every-suffix construction is written only. |
| Burstein’s A218225 enumeration conjecture | Complete | Both previously unresolved avoidance classes `X = Av(2134, 42153, 24153)` and `Y = Av(2143, 42135, 24135)` are proved literally equinumerous for every `n : ℕ`, with common nonempty generating series uniquely satisfying `P = (1 + P)(x + (1 - x)P^2)`. Six-module strict build, 815-declaration all-owned axiom audit, and stock-kernel replay passed. [Lean scope and receipt](../results/burstein-a218225-enumeration/FORMALIZATION.md). |
| Steinerberger’s quantitative Feldheim-tail conjecture | Complete for both original conjectures | The actual absolutely continuous unbounded nonnegative law violates both proposed ratio bounds for every positive threshold, with its actual expectation and median. All four modules passed strict compilation, the audit of 103 owned declarations (92 theorems), and stock-kernel replay. The smoothing, all-parameter, strict log-concavity, and rate supplements remain unformalized. [Scope and receipt](../results/steinerberger-feldheim-tail/LEAN-AUDIT.md). |
| Benfield–Lippard’s stable Waring-gap symmetry conjecture | Complete | Lean proves a single cutoff at each exponent 64 and 128, together with the largest gap, a reflected pair and the strict cardinality defect. [Lean scope and receipts](../results/benfield-lippard-waring-gap-symmetry/LEAN.md). |
| Benfield–Lippard’s stable Waring-gap parity conjecture | Partial for the source formulation | Both parities for the pointwise gap set for every exponent at least two. The written proof connects the set to uniform stabilization. |
| Heim–Neuhauser–Tröger’s plane-partition polynomial Turán conjecture | Complete | Lean proves strict Turán for every real parameter at least 1 and every index at least 12. The finite coefficient check ends at 250 and the uniform Fourier proof starts at 251. [Lean scope](../results/heim-neuhauser-troeger-plane-partition-turan/FORMALIZATION.md). |
| Heim–Neuhauser’s plane-partition polynomization conjecture | Complete | Lean proves strict consecutive-root decrease for every positive index when the parameter exceeds 5 and from index 6 for every real parameter at least 1. At index 1 the threshold 5 is sharp. [Lean scope](../results/heim-neuhauser-plane-partition-polynomization/FORMALIZATION.md). |
| Heim–Neuhauser’s ordinary D’Arcais root conjecture | Partial | Lean proves the root comparison for indices 6–50 at every real parameter at least one. It constructs the unique positive saddle, proves Fourier inversion for the ordinary coefficients, and reduces strict log-concavity at every index from 501 onward to two explicit inequalities. [Lean scope](../results/heim-neuhauser-ordinary-darcais-root/FORMALIZATION.md) |
| Meylender–Thalmaier’s truncated-square conjecture | Partial | Lean proves the exact Lebesgue areas and maximal four-shape covering scales of the parallelogram and rational pentagon, and the strict comparisons with the source’s trapezoid formula. The first comparison also holds near the boundary for every first truncation leg. Identifying this scale with symplectic capacity and proving the full strict bound for every convex body remain open in Lean. [Scope and receipt](../results/meylender-thalmaier-truncated-square/FORMALIZATION.md). |
| Rossi’s permutohedron characteristic-polynomial conjecture | Complete for Conjecture 6.16 | Lean proves the all-length original equivalent rank enumerator, counting every ordered face, and the exact positive characteristic root split for Rossi’s signed face sum. The q-deformation and a separate re-proof of the evaluated Möbius formula are outside scope. [Proof and receipt](../results/rossi-permutohedron-roots/FORMALIZATION.md). |
| Ferroni–Higashitani’s first-three interior Ehrhart question | Complete for Question 5.12(a) | The actual dimension-170 IDP lattice polytope has strict failure at the three negative evaluations of its unique Ehrhart polynomial. [Lean scope](../results/ferroni-higashitani-early-interior-ehrhart/FORMALIZATION.md). |
| Ferroni–Morales–Panova’s cylindric Ehrhart-positivity conjecture | Partial: relaxed-seam counterexamples | Both unpinned vertical-edge conventions contradict positivity. Standard-boundary positivity remains written only. [Lean scope](../results/fmp-cylindric/FORMALIZATION.md). |
| Braun–Bruegge’s bicyclic facet conjectures | Complete | Lean proves the geometric facet maximum for every bicyclic order at least four, and the exact theta optimizer for every order at least ten, including uniqueness up to permuting paths. [Formalization and receipt](../results/braun-bruegge-bicyclic-facets/FORMALIZATION.md). |
| Braun–Bruegge’s minimum facet conjecture | Complete for Conjecture 2(3)–(4) | Actual geometric facets, exact even and odd minimum counts, attainment and uniqueness up to graph isomorphism. The 19-module scoped build, all-owned axiom audit and pinned replay passed. The fixed-matching-number refinement remains a written supplement. [Lean scope](../results/braun-bruegge-minimum-facets/FORMALIZATION.md) |
| Cyrusian–Kaplan’s ordinarization quasipolynomial question | Complete | Lean proves exact degree `2r` in every residue on all positive genera and eventual strict increase for each fixed positive ordinarization number. [Scope and receipts](../results/cyrusian-kaplan-ordinarization/FORMALIZATION.md). |
| Coulangeon–Lazzarini’s two-shell conjecture | Complete | The real dimension-ten counterexample and the elementary arbitrary-delay family. Orthogonal indecomposability and height extensions remain open in Lean. |
| Alexandersson’s parking-function excedance conjecture | Complete | Lean proves the marked counting recurrence and its bijection with actual parking words, identifies the exact length-17 coefficient row, and proves the existence of a nonreal root. [Lean scope](../results/alexandersson-parking-excedance/FORMALIZATION.md) |
| Tom–Vailaya’s weighted trace conjecture | Partial | Lean verifies the finite-color trace under literal endpoint closure with directed arc multiplicity, loop vanishing, the matrix product for endpoint gluing, the edge transfer, independence of the weighted path test rows, the path action, symbolic color-basis invertibility, the conditional trace comparison, and endpoint reflection. The general forest-triple matrix identification remains written. [Lean scope](../results/tom-vailaya-weighted-trace/FORMALIZATION.md). |
| Csordas–Vishnyakova conjecture | Complete | Original Conjecture 3.6, including all real arguments and all Taylor orders, with the actual approximation definition. [Lean scope](../results/csordas-vishnyakova/FORMALIZATION.md) · [Exact receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/csordas-vishnyakova/verification/lean-receipt.json). |
| Cardon–Forgács–Piotrowski–Sorensen–White conjecture | Complete: Question 6.1 and uniform small-damping obstruction | Lean checks the exact cubic at p = 3 and proves failure throughout a small positive-damping interval for each real p > 2. [Scope and source](../results/cardon-zero-sector/LEAN.md). |
| Byrne–Tait’s odd-length Sidon-set question | Complete | The [Lean proof](../lean/Conjectures/ByrneTaitOddSidon.lean) gives the explicit density estimate and the uniform gap for finite groups with an abelian subgroup of bounded index, for every word length at least two. [Kernel replay and axiom audit](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/byrne-tait-odd-sidon/verification/receipt.json). |
| Abreu–Brondani–de Lima–Oliveira’s adjacency Nordhaus–Gaddum conjecture | Partial | `AbreuBrondaniAdjacencyNG.lambda2_add_lambda2_compl_le` proves the [conjectured bound](../results/abreu-brondani-adjacency-nordhaus-gaddum/README.md) $`\lambda_2(G)+\lambda_2(\overline G)\le-1+\sqrt{n^2/2-n+1}`$ for every simple graph on $`n\ge2`$ vertices, with no hypothesis. The sharp Seidel spread bound, its attainment at every order and equality for the balanced four-block path are proved too. Of the converse, only that equality forces $`n`$ to be even is formalized. [Scope](../results/abreu-brondani-adjacency-nordhaus-gaddum/FORMALIZATION.md) |
| Nathanson’s linear-form Sidon systems conjecture | Complete | Lean proves all three original questions, the lower bound from the two largest absolute coefficients, the finite upper bound with the common coefficient divisor, and the exact bilinear limit for every choice of nonzero signed coefficients. [Lean scope](../results/nathanson-sidon-systems/FORMALIZATION.md). |
| Fiscus–Hurlbert–Myzelev–Pence grid conjecture | Complete | Lean proves that Player 1 wins on the 14-vertex ladder, verifies all 16,384 positions and identifies all four winning openings. [Lean scope](../results/fiscus-grid-game/FORMALIZATION.md). |
| The Steiner triple system sail problem | Complete | Lean proves the uniform count, existence from order 84, the limiting lower density of 1/49, the one-color disjoint packing with limiting lower rate 1/4802, and the fixed disjoint-union Ramsey consequence. [Lean theorems and verification receipt](../results/steiner-triple-system-sail/FORMALIZATION.md). |
| Erdős’s one-third pinned-distance conjecture | Complete | Lean proves that, for every sufficiently large planar set with no three collinear or no four cocircular, the average and the maximum number of distinct positive distances from a site both exceed one third of the set size by a fixed positive proportion. The same constants work under either hypothesis. [Proof correspondence](../results/erdos-general-position-pinned-distances/FORMALIZATION.md). [First proof](../results/erdos-general-position-pinned-distances/PROOF.md) · [Arbitrary-collinearity proof](../results/erdos-general-position-pinned-distances/ARBITRARY-COLLINEARITIES.md) · [Review and finite checks](../results/erdos-general-position-pinned-distances/UNRESTRICTED-REVIEW.md). The [site-centered partial results](../results/erdos-general-position-pinned-distances/README.md#circles-centered-at-sites) include [active bisector concentration and a rate for the sampled hull](../results/erdos-general-position-pinned-distances/CONE-EXPANSION.md). The linked page gives the written arguments, reviews and finite checks. These site-centered results have no Lean verification. |
| Cioba–Savvas shutout number conjecture | Complete for the global degree bounds | Lean proves the exponential degree lower bounds for the immediate shutout and free-star games over arbitrary finite simple graphs. [Scope and replay](../results/cioba-savvas-shutout-number/FORMALIZATION.md). |
| Liang’s slice-period conjecture | Complete | Lean proves the fixed-heap-two slice formula, the period-five failure and the least periods 4 and 5. The all-three-heap supplement is not formalized. [Lean scope and receipt](../results/liang-slice-period/README.md#lean-verification). |
| Chandran–Di Stefano–Haritha–Thomas–Tuite monophonic product conjecture | Partial | Lean verifies the 45-vertex counterexample, the exact color counts 20 and 27, and the complement count for every prism length. The original graph’s all-order color formula remains in the written proof. [Formal proof and verification receipt](../results/monophonic-product-nordhaus-gaddum/FORMALIZATION.md). |
| Mallik–Diwan–Kothari degree-count conjecture | Complete | Lean constructs a minimal extendable bipartite counterexample for every stated even order and verifies its exact edge and degree counts. Explicit permutations identify the original 16-vertex search witness with the smallest family member. [Lean theorems and verification receipt](../results/mallik-diwan-kothari-degree-count/FORMALIZATION.md). |
| Asgarli–Ghioca–Yip blocking-pencil problem | Complete for the stated pencil and all-graph bounds | Lean proves `regularOrderingEstimate`, `missing_lines` and `pencil_bounds` with no geometric hypothesis. [Scope and replay](../results/asgarli-ghioca-yip-blocking-pencil/FORMALIZATION.md). |
| Erdős–Gyárfás point-degree spectrum conjecture | Complete | Lean bounds the degree spectrum in nontrivial finite linear spaces, rules out the proposed square-root deficit and proves the same bound for real planar sets of at least three points. [Lean scope](../results/erdos-gyarfas-point-degree-spectrum/FORMALIZATION.md). |
| Gyárfás’s planar degree-repetition problem | Complete | For every order from 16, Lean constructs noncollinear rational points in the real plane, proves optimal maximum degree multiplicity two and determines the entire interval of distinct degrees. [Lean scope](../results/gyarfas-planar-degree-repetition/FORMALIZATION.md). |
| Caiolo–Ferroni–Hoster conjecture | Complete | For every prime power q ≥ 17, Lean constructs the simple rank-five matroid, counts its flat flags, and proves both dual polynomials fail to split over the reals. The quartic is positive on the real line; the quintic has the single simple real root −1. [Theorem](../lean/Conjectures/CaioloFerroniHoster.lean) · [Review and replay](../results/caiolo-ferroni-hoster/LEAN_REVIEW.md) · Supplement: dual Chow real-rootedness holds exactly in ranks at most four ([theorem](../lean/Conjectures/CaioloFerroniHosterRanks.lean), [scope](../results/caiolo-ferroni-hoster/RANKS.md)). The [inverse-KL first-index supplement](../results/caiolo-ferroni-hoster/FIRST-INDEX.md) has independent written review and exact arithmetic checks. Its inverse-polynomial assertions have no Lean formalization. · [External Lean](verification/prior-art-audit-20261214/lean-credit.md) |
| Higashitani–Kummer–Michałek conjecture | Complete for Conjecture 4.10 | Lean constructs the unique literal Ehrhart polynomial for the six-pair witness, establishes every natural-dilation count and the degree bound, and proves an off-line root. The independent Wronskian certificate and the stronger interlacing witness remain written. [Lean scope](../results/hkm-ehrhart/FORMALIZATION.md). |
| Steinke–Zakynthinou’s agnostic VC learning conjecture | Partial | Lean verifies the fixed-pool rate and empirical accuracy. The iid information and measurable learner results retain the hypotheses in the [scope audit](../results/steinke-zakynthinou-agnostic-vc/SCOPE.md). The [Borel selection supplement](../results/steinke-zakynthinou-agnostic-vc/BOREL-AUDIT.md) has a written proof only. |
| Steinke–Zakynthinou agnostic threshold problem | Complete | Lean proves the proper real-threshold prize statement, including measurability, original CMI for arbitrary iid labeled distributions, and empirical accuracy on every fixed sample. The exact source bounds follow with the common constant 1024. The [scope review](../results/steinke-zakynthinou-thresholds/LEAN_REVIEW.md) checks the constant-zero comparator, the Borel Markov kernel, and the KL of the selector and the actual cutoff. |
| Johnson's conjecture | Complete | The original finite-tuple statement holds for every even order, every positive nonincreasing log-convex kernel, and every perfect matching. The general circular interval-product theorem is also unconditional. All thirty project modules passed strict compilation, the all-owned audit (1,195 declarations, 1,006 theorems), and stock-kernel replay. [Statement audit and receipt](../results/johnson-pfaffian/LEAN-AUDIT.md). |
| Brown–Mol's conjecture | Complete | Lean proves the explicit 1001-vertex counterexample and that all sufficiently large members of the literal tree family have diameter four and a nonzero subtree root in the forbidden disk. It counts actual connected induced vertex sets and establishes the infinite family through local analytic inverses and logarithmic derivatives. The [exact threshold of 41 branches](../results/brown-mol/THRESHOLD.md) is a separate written supplement. Strict standalone compilation, all-owned axiom audit and stock-kernel replay passed; the combined repository gate is pending. |
| Ekhad–Zeilberger’s most unfair bet conjecture | Partial | Lean verifies the exact finite covariance identity and the unrestricted normalized overlap-score maximum with all equality cases. The winning-probability asymptotics and the full-alphabet restriction have a reviewed written proof. [Lean scope](../results/ekhad-zeilberger-unfair-bet/FORMALIZATION.md) · [Written review](../results/ekhad-zeilberger-unfair-bet/REVIEW.md). |
| Kauers–Koutschan recurrence conjecture | Complete | Lean proves Conjecture 10 for the actual A189281 permutation count and the published order-eight operator at every natural index. Lean also proves the order-thirteen supplement for that same count at every index. [Scope and receipts](../results/kauers-koutschan-recurrence/FORMALIZATION.md). |
| Bressoud–Goulden’s unimodality conjecture | Complete | Lean proves the negation of the formal conjecture: for every tournament on `Fin n` and every multiplicity vector, the generating polynomials of `INV_T` and `MAJ_T` over the words are unimodal, which fails for the explicit tournament on five vertices and $`a=(1,1,1,1,4)`$, and, symbolically, for $`a=(1,1,1,1,m)`$ with every $`m\ge4`$. The major-index polynomial alone is not settled. [Lean scope and receipt](../results/bressoud-goulden-unimodality/README.md#lean-verification). |
| Fu–Tang–Han–Zeng’s gamma-positivity conjecture for 123-avoiding derangements | Complete | Lean proves Conjecture 5.11 for the literal excedance polynomial of 123-avoiding derangements at every $`n`$: natural-number $`\gamma`$-coefficients and a positive central coefficient for even $`n\ge2`$, which is equivalent to the stated sign assertion. The Catalan lower bound remains a written result. [Lean scope and receipt](../results/fu-tang-han-zeng-gamma/README.md#lean-verification). |
| Jin–Nebel’s unimodality conjecture | Complete | `JinNebel.main` proves both parity cases with kernel-checked finite computations. [Scope and receipt](../results/jin-nebel-unimodality/README.md#lean-verification). |
| Kovalev's conjecture | Partial | Lean proves the pointwise transfer inequality, the dimension threshold, the fourth-moment calculation and the exact rational separation. The Gaussian expectations and spherical Hardy-norm identities remain to be formalized. [Lean scope and receipt](../results/kovalev-hardy-duality/FORMALIZATION.md). |
| Dospolova–Germanskov–Zaporozhets's conjecture | Partial | Lean checks the positive factorial family, exact ultra-log-concavity and scaled ratios, countable-limit step, and strict expected sample range for an actual Gaussian process under almost-sure boundedness and deterministic local-range-limit assumptions. Intrinsic volumes, determinism of those local limits, and Vitale's limiting theorem remain unformalized. Strict source compilation, isolated kernel replay and endpoint axiom checks passed; full repository gate pending. |
| Chen–Khare–Sahi's conjecture | Partial: literal source convention unresolved | At q=1/10, t=9/10, Lean proves the complete stable Hall family over all eleven degree-six partitions, literal power-sum coordinates and polynomial injectivity, unique monic dominance-triangular orthogonality, three-variable specialization, positive normalization, and full Muirhead-semiring nonmembership. The degree-three finite-Hall source conflict is formal. All 19 modules passed strict sources, complete owned/private audits and exact stock replay. Broader families remain eigenfunction-characterized; the separate earlier 16-module compatibility replay and the combined repository gate remain pending. |
| Chen–Khare–Sahi’s Jack semiring conjecture | Complete | Lean disproves Conjecture 4 with the rank-five literal Jack witness at source parameter 1 and target parameter 3/2. The larger written family remains unformalized. [Arguments, credits and verification](../results/chen-khare-sahi-jack/SOURCE_BRIDGE.md). |
| Han–Sabag–Kostina–Hassibi's conjecture | Complete for the later direct disproof; merged-package gate pending | Lean checks the later direct two-mode matrix feasibility and rational witness, the exact sparse infimum and all four individual assignment infima, plus the uniform gap throughout the stated open gain interval. Standalone strict source compilation, all-owned axiom audit and stock-kernel replay passed; the merged-package gate is pending. |
| López Pouso–Segura's node conjecture | Partial | Lean checks the two Legendre roots, standard weight formula, exact cubic quadrature, and the two failed inequalities; the degree-two polynomial and its derivative are connected to mathlib’s shifted Legendre polynomial. Strict source compilation, one-module kernel replay and endpoint axiom checks passed. Lean also verifies the explicit perturbation functions, derivatives, differential equations final coefficient algebra, and the deduction of the scaled limit and eventual violation from three separate factor approximations with vanishing second-order remainders. Controlled ODE and root asymptotics, the gamma-ratio expansion, those factor approximations and the full repository gate remain pending. |
| Vishnyakova's conjecture | Complete | Lean proves the original sampled-sequence and weighted transform-class theorems for every positive degree and weight. The proof uses all finite ordered Toeplitz minors and proves both centered disks and attained exact radii. All 17 modules passed strict sources, the complete axiom audit, and stock-kernel replay. |
| Novelli–Thibon's conjecture | Partial | Lean verifies the finite commutative monomial product, the actual Jacobi–Trudi/bialternant bridge, and the hook coefficients from an explicit stable ordinary Schur expansion. Existence and stability of that expansion are not independently formalized. [Scope and receipts](../results/novelli-thibon/FORMALIZATION.md). |
| López Pouso–Segura's conjectures | Partial | Lean proves all three signs, strict monotonicity and exact limits conditionally on the stated finite mixture, phase ODE, endpoint, zero/weight asymptotics and two resolvent expansions. It also proves the reference kernel integral and the dominated-convergence and comparison steps linking those inputs to the limits. The Bessel identification, special-function inputs, reference Euler–Maclaurin remainder and full repository gate remain open. |
| Ferreira–Simon's diagonal Mittag–Leffler conjecture | Partial | Lean proves strict monotonicity of the explicit Pollard density integral and checks termwise differentiation of the Mittag–Leffler series. The diagonal inequality follows under the local Pollard representation hypothesis. [Lean scope](../results/ferreira-simon-diagonal/FORMALIZATION.md) |
| Chen–Kitaev–Zhang's record conjectures | Complete | Lean proves the original Conjectures 1 and 3 for actual separable-permutation classes and all four record statistics, with every stated length and singleton case. The credited source-pinned trureturing proof supplies the previously resolved Conjecture 2 tail and permutation decomposition; direct Pell certificates prove the remaining low-record comparisons. Strict standalone compilation, a 1,132-theorem axiom audit and isolated stock-kernel replay passed; the combined repository gate is pending. |
| Zhu's generalized Jacobi–Stirling conjecture | Complete source formalization; merged-package gate pending | Lean proves the original recurrence, the 3×3 determinant identity, the exact coefficient −4, the negation of coefficientwise positivity of all finite Hankel minors, and the stated counterexample region over every linearly ordered field. The standalone source passed strict compilation, an all-owned axiom audit, and stock-kernel replay. The combined repository gate has not yet passed for this registration. |
| Circulants with circular chromatic index in the upper half | Partial overall; main theorems and all stored positive examples complete | Lean proves the actual `4g`-regular and `4g`-connected graph with real circular index `4g+2/3` for every `g ≥ 2`, and the complete degree/connectivity/index statements for C25, C31 and C33. The real-colouring lower bound and atom/subgroup connectivity arguments are proved internally. Strict sources, an all-owned audit of 601 declarations/500 theorem declarations and 171 required endpoints, and exact stock-kernel replay passed. [Local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/circular-receipt.json). Lean also verifies all 17 nonregular positive examples in Section 7.3. The additional general structural and insertion lemmas and the complete set of Section 7.4 search exclusions remain outside these receipts. [Nonregular verification](../results/circular-index-upper-half-circulants/FORMALIZATION.md). |
| Graphs with circular chromatic index in the upper half for Δ ≡ 2 mod 4 | Complete | Lean proves Theorems 1 and 1′, Proposition 2 and Corollary 3, including every even maximum degree from 8 and every degree congruent to 1 modulo 4 from 21. It also verifies the base exclusions at parameters 3, 4 and 5. [Lean scope](../results/circular-index-upper-half-delta-2-mod-4/FORMALIZATION.md). |
| Graphs with circular chromatic index in the upper half for Δ ≡ 3 mod 4 | Complete | Lean proves Theorem A for every permitted packing, all nine graphs in Proposition B, Corollary C and the additional claims in Sections 3, 6 and 8. [Lean scope](../results/circular-index-upper-half-delta-3-mod-4/FORMALIZATION.md). |
| Mazák–Zrubák conjecture on complete graphs minus an edge | Partial | The actual order, run rigidity, special columns, first-position labels and all assertions of Lemma 5 are verified. The boundary comparisons and final lower bound remain unverified in Lean. [Scope and receipt](../results/circular-index-complete-minus-edge/FORMALIZATION.md). |
| Circular chromatic index of complete graphs minus a few edges | Partial | Lean checks all 32 labelled colourings, including 14 exact indices, six strict upper-half examples and the counterexample on 11 vertices. The other exclusions and the general single-edge theorem are separate. [Lean scope](../results/circular-index-complete-minus-edges/FORMALIZATION.md). |
| Baricz–Pogány's asymptotic-coefficient positivity conjecture | Complete | Original factorial products, formal division, all-degree strict positivity and the explicit lower bound are proved. The source coefficient recurrence uniquely determines the same sequence; its inequality is now an explicit endpoint. Strict compilation, an all-owned audit of 65 declarations/55 theorem declarations and all seven required endpoints, and stock-kernel replay passed. [Local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/baricz-receipt.json); combined repository gate pending. Source-access and priority limits are unchanged. |
| Oravcová–Soták conjecture for five to eight distances | Partial | The formalization uses the actual distance graph on the integers. Its unconditional results include the greedy upper bound, periodic-word transport, loop concatenation, integer base change, the four unbounded one-parameter coloring families, the full two-parameter family, and the exceptional chromatic numbers. Theorem A, the Oravcová–Soták clique conclusion, and the primitive triangle-free corollary retain the explicitly named propositions `R5`, `R6`, `R7`, and `R8` as hypotheses. Those four real-loneliness classifications are not proved by this closure. All nine new modules passed strict compilation with warnings treated as errors. The exact 28-module project closure passed an all-owned audit of 1239 declarations (1084 theorem declarations and 40 required endpoints) and independent stock-kernel replay. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/oravcova-receipt.json). Combined package gate remains pending. The [multiple-colouring supplement](../results/oravcova-sotak/PACKING.md) (global $`5\le k\le 8`$ application conditional on R5–R8; no independent review) is not Lean-formalized. |
| Johnson–Kaya–Matzke conjecture on Babai spectra of paths | Complete | Lean proves the exact spectrum interval for every `n ≥ 2` and `1 ≤ k < n`, using the actual `SimpleGraph.chromaticNumber` of the distance graph on `Fin n`. It proves the independence and coloring bounds, greedy coloring, and modular-coloring/clique realization of every allowed value. Strict compilation, an all-owned audit of 43 declarations/39 theorem declarations and all 12 required endpoints, and stock-kernel replay passed. No published input remains a hypothesis. [Local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/babai-receipt.json); the combined repository gate and hosted validation remain separate. |
| Ferreira–Simon's Wright log-concavity conjecture | Complete original-conjecture disproof | The actual infinite Wright series has a continuous beta-zero counterexample family, with admissible alpha approaching one. Strict compilation, the complete 25-declaration owned audit including eight private declarations, and independent stock-kernel replay passed. The positive-beta refinements in the written proof and the combined repository gate remain separate and pending. |
| Karp–Vishnyakova–Zhang's gamma-quotient conjecture | Complete | Lean proves the literal gamma quotient on every strictly ordered real grid with c>d and positive denominator arguments. Noninteger differences are strict at every order; integer m gives nonzero minors through order m+1 and zero larger minors. The exact signature and third-order correction are checked. All 15 modules passed strict sources, the complete owned/private audit, and stock-kernel replay. The combined repository gate remains pending. |
| Eriksson’s high-dimensional sparse-ruler conjecture | Partial | `ErikssonHighDimensionalRulers.card_sq_lower_bound` proves the [main lower bound](../results/eriksson-high-dimensional-rulers/PROOF.md) for $`N\ge1`$. If a finite $`A\subset\mathbb R^d`$ has every integer vector of the box $`[-N,N]^d`$ in $`A-A`$, then $`\lvert A\rvert^2\ge(2N+1)^d/(1/2+e^{-d/7682400})`$. `eriksson_conjecture_4_3_of_limits_exist` derives $`0\le\sqrt2-c_d/2^{d/2}\le\sqrt2e^{-d/7682400}`$ and the limit $`\sqrt2`$, assuming that the limits $`c_d`$ exist. Their existence and the planar inequality are not formalized. [Scope](../results/eriksson-high-dimensional-rulers/FORMALIZATION.md) |
| Alexandersson's Fuss–Catalan conjecture | Complete | Lean proves the literal Fuss–Dyck enumeration and closed formula, real-rootedness, the exact simple-negative-root count, and scalar reduction to the ordinary case. It proves that any ordinary-case relation between root multisets transfers; the cited ordinary-case interlacing theorems themselves are not re-proved. Strict standalone compilation, all-owned axiom audit and isolated stock-kernel replay passed; the combined repository gate is pending. |
| Erdős’s seven-summand problem | Partial | `Erdos866PairwiseSums.erdos866_seven_reduction` proves the [reduction](../results/erdos-866-pairwise-sums/README.md) $`F_5(\lceil N/2\rceil)+1\le T_7(N)\le F_5(\lceil N/2\rceil)+O(\log 2N)`$ for both summand conventions, from the published bound $`T_7(N)\gg N^{2/3}`$, the explicit hypothesis `hlower`. With no hypotheses, `F_add_one_le_T` gives $`F_s(\lceil N/2\rceil)+1\le T_{s+2}(N)`$, `T_le_F_add` the general upper comparison and `seven_dichotomy` the seven-summand dichotomy. The [rigidity results](../results/erdos-866-pairwise-sums/rigidity.md) are not formalized. [Scope](../results/erdos-866-pairwise-sums/FORMALIZATION.md) |
| Bernardi–Morales's delta-process conjecture | Complete | Lean proves published Conjectures 27–28 for all admissible parameters: the literal delta-map tree count for every fixed color map, and the complete marked interval-event count and source probability determinant for every fixed surjection. Full subsets, singleton complements and the singular averaging case are included. The 13-module closure passed strict compilation with warnings treated as errors, an all-owned audit of 269 declarations (205 theorem declarations and 23 required endpoints), and independent replay by the pinned stock kernel. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/bernardi-receipt.json). Combined package gate and hosted validation remain separate. |
| Berge–Fulkerson conjecture (partial) | Partial | `BergeFulkersonForest.berge_fulkerson_of_switch_forest` proves the [forest criterion](../results/berge-fulkerson/PROOF.md) from the stated matching and switch conditions. Take a loopless cubic multigraph with four disjoint perfect matchings of its doubled graph. Suppose some copy-disjoint alternating switches have an acyclic incidence graph whose every component contains an even number of odd residual cycles. Then the graph has a Berge–Fulkerson cover. The T-join certificate, the colour-repair system, the companion notes and the NP-completeness result are not formalized. [Scope](../results/berge-fulkerson/FORMALIZATION.md) |
| Gilmore's crossing–nesting conjecture | Complete | Lean proves the full crossing–nesting identity for the stabilized product-defined matrix, with alignment and size refinements, over every commutative ring. Canonical matching lists enumerate exactly the literal perfect matchings; their weights count the actual crossing, nesting and alignment inequalities. Fresh strict compilation, the all-owned audit of 449 declarations (346 theorem declarations, including private declarations) and all 20 required endpoints, and stock-kernel replay passed. [Local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/gilmore-receipt.json). The combined repository gate and hosted validation are separate. |
| Erdős–Turán additive basis conjecture (partial) | Partial | `ErdosTuranReflectedPatterns.reflected_patterns_self_cap_four` proves the [reflected-patterns theorem](../results/erdos-turan-additive-basis/REFLECTED-PATTERNS.md) with no hypotheses. There is an infinite set $`D`$ with $`r_{D,D}\le4`$ such that $`r_{D,U}\le k`$ forces $`\lvert U\cap[x,x+2^d)\rvert\le8(d+1)^3\sum_{i\lt k}\binom di`$. No basis of order two with bounded representation function contains $`D`$ or a translate of $`D`$ up to finitely many elements. `reflected_patterns_self_cap_six` proves the exact binomial variant. The grammar and branching-program theorems are not formalized. [Scope](../results/erdos-turan-additive-basis/FORMALIZATION.md) |
| Strict consecutive interlacing of type-D Eulerian polynomials | Complete | For the ordinary, unweighted even-signed permutation enumerators, Lean proves weak interlacing from rank two and strict interlacing from rank three. The 11-module proof derives the refinement recurrence and root inequalities internally and passed strict compilation, the declaration audit and stock-kernel replay. The weighted extension has only a written proof. |
| Kusner’s conjecture in Manhattan space | Partial | `KusnerL1Symmetry.kusner_l1_commuting_symmetry` proves the [commuting-symmetry theorem](../results/kusner-l1/symmetry.md) for sets at pairwise distance one. Let a group of signed coordinate permutations act transitively on an equilateral set of $`m`$ points in $`\ell_1^d`$, with commuting invariant matrices. Then $`m\le2d`$, with equality only for $`\{\pm e_j/2\}`$ up to translation. For unsigned permutations, $`m\le d`$. Transitive abelian actions and pairwise interchanges satisfy the hypothesis. The general upper bound and the axis-pairs theorem are not formalized. [Scope](../results/kusner-l1/FORMALIZATION.md) |
| Németh–Seberry–Shu conjecture | Complete | Unconditional prime-order limit, quadratic total count, and linear per-row counts in both the near-full and middle-density intervals. [Scope](../results/nemeth-seberry-shu/FORMALIZATION.md). |
| Bermond–Thomassen conjecture (partial) | Partial | `BermondThomassenDigons.digon_packing` proves the [near-minimum-order theorem](../results/bermond-thomassen-digons/PROOF.md) with no hypotheses. Take a finite loopless digraph of order $`d+r`$ with minimum out-degree at least $`d=2k-1`$. If $`r(r-1)\lt2d`$, it has $`k`$ vertex-disjoint digons. `digon_range_sharp` gives the sharpness construction for every $`r`$ with $`r(r-1)\ge2d`$. `triangle_rescue` proves that if $`d\ge9`$ and $`r(r-1)\lt4d-6`$, there are $`k`$ disjoint digons or one directed triangle and $`k-1`$ digons, all vertex-disjoint. The Tutte–Berge barrier is derived from Mathlib's Tutte theorem. The companion notes are not formalized. [Scope](../results/bermond-thomassen-digons/FORMALIZATION.md) |
| Sonntag–Teichert conjecture | Complete source formalization; merged-package gate pending | Lean proves the tournament theorem, the forward classification of separated oriented-graph cases as two stars, and an explicit realization for every pair of stars with arbitrary additional isolated vertices. The standalone strict source check, all-owned axiom audit and stock-kernel replay passed; the combined repository gate is pending. |
| Horňák–Woźniak conjecture | Partial | Lean proves arbitrary vertex decomposability for tripods with a positive short arm of length at most two, conditional on source tests 1 and 5. For all positive short-arm lengths it proves partitions containing a larger part under those tests, realizes partitions with a sublist summing to the short arm unconditionally, and reduces the remainder to partitions with no mergeable noncentral pair. The general all-small case, four-arm reduction, existence constructions and combined gate remain. Strict compilation, a 958-theorem full-chain axiom audit and isolated kernel replay passed. |
| L-solitaire | Complete for both the counterexample and corrected theorem | Actual moves for arbitrary layer sets containing 1; all recurrent states; classification and maximality of stable references; one-column interlacing; the explicit uniform profile bound and convergence for every diverging scale. The separate fixed-scale counterexample remains checked. |
| Three-player War | Complete for all three explicit cycling deals | Distinct ranks and round-robin deal sizes; exact transition rules; returns after 90, 180, and 19,320 turns; no earlier positive return; all three players active at every nonnegative time. |
| Pham denominator degree | Complete | Both exact rational identities follow from actual Bulgarian-solitaire cycles and coefficientwise stabilization of their first-entry levels. The primitive period-10 words have reduced denominator degrees 5 and 10, with coprimality and minimality against every nonzero alternative denominator. No published rationality or degree-bound theorem is assumed. |
| Primitivity of generalized doubly nonnegative matrices | Partial | `GdnPrimitivityWalks.theorem1_general` proves the [walk theorem](../results/gdn-primitivity/walks.md) with no hypotheses beyond its setting. Let $`A`$ be an entrywise nonnegative, irreducible real matrix of order $`n\ge2`$ with nonnegative real spectrum. If its support has a walk from $`u`$ to $`v`$ of length $`d`$ visiting $`s`$ vertices, then $`(A^m)_{uv}\gt0`$ for all $`m\ge d+2(n-s)`$. The cycle refinements are also proved. `theorem2_index` proves the bound $`\lfloor3(n-1)/2\rfloor`$ for the support-defined class, with its corollaries. Diagonalizability is not assumed. The arbitrary-order bound and the computer-assisted maxima are not formalized. [Scope](../results/gdn-primitivity/FORMALIZATION.md) |
| Batista Egyptian fractions | Complete | An ordered lexicographically first solution uniquely maximizes the last denominator for every admissible positive `k` outside residue class 1. The proof uses the elementary global comparison and a kernel-reduced exhaustive certificate below 100, with proved denominator bounds; no published comparison theorem is a hypothesis. |
| Rota’s basis conjecture (flag-block transfer) | Partial | `RotaFlagBlockTilings.prescribed_factor_threshold_iff` proves the [prescribed-block criterion](../results/rota-flag-block-tilings/PROOF.md). Fix a partition of $`n`$ rows into blocks of size $`s`$ with $`n\gt0`$. Every $`n\times n`$ bipartite graph in which each vertex misses at most $`K`$ opposite vertices admits a factor of complete $`K_{s,s}`$ blocks respecting that partition if and only if $`n\ge2sK`$. `prescribed_factor_budgets_iff` proves the sharp separate-budget criterion $`\min(K_L,m)+\min(K_R,m)\le m`$ with $`m=n/s`$. `flag_transfer` lifts the square Rota statement for each nonunit quotient layer, taken as an explicit hypothesis as in the source, to a Rota transversal decomposition. The irregular-block, multiplicity and repair notes are not formalized. [Scope](../results/rota-flag-block-tilings/FORMALIZATION.md) |
| CUT Family B | Complete | The actual well-founded mex games have identical values at every positive pile size iff `3x < y`, including infinite cut sets. The six-block base formula, preservation under all even cuts, and discrepancy by `4x` are proved internally. |
| Meyniel’s conjecture (partial) | Partial | `MeynielGuardedTerritory.capture_two_turns` proves the [two-turn staging bound](../results/meyniel-cop-number/PROOF.md) for a robber confined to the territory. If every vertex of each part $`R_i`$ of the robber’s territory is within distance two of a stage vertex $`z_i`$, then $`\sum_i\lfloor\sqrt{2\lvert R_i\rvert}\rfloor`$ additional cops suffice after setup for capture within two cop turns. `capture_two_turns_fractional` proves the fractional version, and `capture_two_turns_radius_two` the radius-two corollary. The guards are modelled by confining the robber to the territory. The horizon extension, the mobile endgames and the obstruction notes are not formalized. [Scope](../results/meyniel-cop-number/FORMALIZATION.md) |
| CUT arithmetic periodicity | Complete for the supplied-candidate test and examples | The Boolean test terminates for every finite cut set and supplied prefix and tail. Bounded enumeration finds every valid candidate once the bound is large enough. The unbounded search halts when a valid candidate exists. Compact quotient/residue certificates identify both actual example games at every pile size and prove least eventual period 12, saltus 8, and earliest start 7, hence positive-pile preperiod 6. |
| Loneliness on a fixed hyperplane | Complete | Original ordered positive distinct sample; deterministic maximum and velocity bound; uniform O(1/N) error over all shifts; fixed and independent Haar-shift laws; exact finite-subspace and positive-N quasipolynomial counts with degree bound; full-support endpoint formula including k=2; sharp (1,2,3) example. The complete 72-module closure passed strict sources, all-owned/private audit and exact stock replay. |
| Erdős’s edge-distance problem | Partial | `Erdos934LimitSup.m_div_pow_tendsto_sSup` proves the [limit theorem](../results/erdos-934-line-diameter/LIMIT.md): for $`t\ge2`$, $`m_t(d)/d^t`$ converges to $`\sup_b m_t(b)/b^t`$, and `M_div_pow_tendsto_sSup` proves the same for the marked-edge count $`M_t`$. The only hypothesis is the order half of [Cames van Batenburg–Korsky, Theorem 1.1](https://arxiv.org/abs/2608.03965) for diameter $`t-1`$, as cited in the written proof; for $`t=2`$ it is proved, so that case is unconditional. The strict $`3/2`$ saving and the distance-regular results are not formalized. [Scope](../results/erdos-934-line-diameter/FORMALIZATION.md) |
| Graffiti.pc Conjecture 318 ([@JesterInABarrel](https://x.com/JesterInABarrel/status/2123233964827812334)) | Complete | The all-order theorem uses actual graph distances and undirected complement-edge counts. Every total dominating set contains an adjacent total dominating pair; every minimal set has size two. The stated five-vertex graph proves sharpness of a one-unit relaxation. |
| Hadamard order-2396 partial results | Partial overall; automorphism, fixed-border construction and symmetry, and length-598 obstruction complete | The full signed-automorphism group excludes order 479, with both norm proofs checked. The fixed-border common multiplier group is cyclic of order dividing four and every preserving subgroup leaves at least 151 sign orbits. On any finite abelian group with a subgroup of index four, the original four sign rows and raw correlation equations yield an actual bordered Hadamard matrix; normalization, the literal finite border, and all fourteen size-149 baseline patterns are proved. The length-598 order-eleven obstruction is complete. The actual two-row Hadamard construction and quotient transport are checked. For length 1197, the actual common multiplier order is proved to divide 27; exclusion of order 27 and the finite quotient/no-lift certificates remain candidates. |
| Lonely-runner two insertions | Complete | Every `p ≥ 3` and arbitrary positive integer speeds have a common witness in `[1/(p+2),1/p]` with clearance at least `1/(p+2)`. The unbounded branch, all small cases, interval-good base insertion, Goddyn–Wong acceleration criterion, common-dilation value bound, and literal three-insertion obstruction are proved. The separate residue stability theorem and its finite consequence are unformalized. |
| Buys–van den Heuvel–Kang’s average-degree occupancy conjecture | Partial | `BuysOccupancyLambert.conjecture12_redux` proves the [pointwise theorem](../results/buys-van-den-heuvel-kang-occupancy/POINTWISE.md) (Conjecture 12 redux) with no hypotheses beyond the defining property of the Lambert function. For every finite nonempty triangle-free graph of average degree $`d`$ and $`0\lt t\le1`$, the hard-core occupancy fraction is at least $`(W(td)-W(2t))/(d-2)`$, with the continuous value at $`d=2`$. `conjecture12_redux_lambertW` gives the same for a constructed Lambert function. The asymptotic deduction of Conjecture 12 at $`t=1`$ and the free-energy proof are not formalized. [Scope](../results/buys-van-den-heuvel-kang-occupancy/FORMALIZATION.md) |
| Zhang's Question 8.4: deletion values of the lonely runner | Complete theorem; full gate pending | Lean proves the exact values in both ranges for every n≥3, 1≤r≤n−1, and the strict inequality for n≥4, using actual real distances and speeds. The small-deletion upper bound is proved internally via rational maximizers and the modular certificate; Liu's theorem is not assumed. The seven-module closure passed local kernel replay, and the theorem endpoints use only allowed axioms. Full repository gate pending. · [Current scoped replay](../results/zhang-deletion-values/FORMALIZATION.md). |
| Seven upper-half circular chromatic index certificates | Complete | Lean checks the seven literal examples and proves the combined upper-half existence theorem for every maximum degree from eight. At degree 15 it establishes the stated bracket. [Complete scope](../results/circular-index-upper-half-remaining-deltas/FORMALIZATION.md). |
| Shifted lonely runner minimizers and strict covers | Partial | [Lean](../results/shifted-lonely-runner-counterexamples/FORMALIZATION.md) verifies exact maxima and attainment at 18–57. The [minimizer theorems and covers at 81 and 84](../results/shifted-lonely-runner-counterexamples/) and the [phase perturbation supplement](../results/shifted-lonely-runner-counterexamples/MA_PROFILE.md) for Ma’s 64- and 66-runner covers have no Lean verification. |
| Erdős–Gyárfás abelian covers | Complete for the voltage-cover theorem and sharpness | Lean verifies the bound 32, arbitrary abelian normalization, the 64-node certificate and the sharp 95-vertex example. Other results, including the cut and matching-block proofs, are written only. [Scope and proof index](../results/erdos-gyarfas-abelian-covers/). One-block reduction is written. The conjecture remains open. |
| Li coefficient sign | Complete for the explicit counterexample | Full coefficients +29 and −6304, all 6,842 partition types, exact count eight, and `2^30` genuine connected partitions. All 44 source checks, 25 literal contracts, owned and raw-occurrence audits, and 44 exact stock replays passed. Alternative Python proof implementations remain outside this Lean scope. |
| Frankl generating families | Partial: both frequency bounds complete; cyclic span-four pending | The all-point high-girth bound is checked for every `k ≥ 3`: incidence girth at least 16 and exactly three generators through each point imply frequency at least `518208/1000000` among distinct unions. The `k ≥ 15` linear-family bound is also checked with frequency `657/1000`. Both include the empty union. The complete Vaughan shortcut, small-cycle cases, local checker semantics, and conditional all-period assembly are checked. The remaining cyclic span-four graph/transport certificates and unconditional assembly are still being verified. |
| Erdős 607 line sizes | Complete | Lean proves the exact realizability and geometric counting identity for every natural point count, the coefficientwise and analytic generating functions, Fourier extraction, the actual finite-product limit and domination, and the sharp asymptotic for the actual record count with prefactor 3/(16√(6π)A^(1/4)), where A=π²/12+(log 2)²/2. No unproved local-limit, tail, or coefficient-transfer premise remains. |
| Erdős–Szekeres convex polygon conjecture (partial) | Partial | `ErdosSzekeresClusterProfiles.OrderedCluster.maxConv_eq`, `maxCap_eq` and `maxCup_eq` prove the exact [gluing formulas](../results/erdos-szekeres-ordered-cluster-profiles/PROOF.md) with no hypotheses: in an ordered cluster in general position, the maximum convex-position, cap and cup sizes are determined by the representative quotient, the block profiles and the neighbour tests. `conv_exact` and `chain_exact` give upper bounds and show attainment for each feasible index set. `threshold_of_profile_bound` derives the threshold bound, taking the per-block Baek–Balko bound (Theorem 8) as an explicit hypothesis. The recursive profile, quota and arbitrary-slope notes are not formalized. [Scope](../results/erdos-szekeres-ordered-cluster-profiles/FORMALIZATION.md) |
| Lê–Qiu’s order ratio for cyclic groups | Partial | `LeQiuOrderRatio.le_g` proves the [lower bound](../results/le-qiu-order-ratio/README.md) $`g(\mathbb{Z}/n\mathbb{Z})\ge\sqrt{n/3}-7n^{1/4}`$ for $`n\ge100000`$ unconditionally. `g_le`, `g_asymptotic` and `g_isBigO` give the matching upper bound and the asymptotic $`\sqrt{n/3}+O(n^{1/4})`$ from Kneser’s addition theorem, the explicit hypothesis `KneserHypothesis`. The classification from order ten onwards, the noncyclic comparison and the finite check are not formalized. [Scope](../results/le-qiu-order-ratio/FORMALIZATION.md) |
| Growing rectangles | Complete for the growing-side logarithmic asymptotic | The ratio of the logarithm of the count to the explicit leading term tends to one uniformly for every `w ≥ h` as `h → ∞`. The count uses literal integer-sided real-position tilings counted by block multiset. The real-to-grid bridge, cumulative partition asymptotic, both packing reservations, and exact leading constant are checked. |
| Distance graphs with three missing differences | Complete | The actual extremal densities and circle maxima for `{1,k,k+5}` and `{1,k,k+7}` are classified for every positive `k`, including every small exception. Explicit periodic optima, the exact Conjecture 39 discrepancy, and infinitely many strict counterexamples are proved. |
| Two-difference Motzkin theorem | Complete | The exact compact-group character formula, exhaustive relation-basis trichotomy, all-modulus cyclic formulas, gcd scaling, odd-cycle criterion, and stated example are checked. The literal fixed character window and rational interval unions attain the stated bounds. The exact floor-sum evaluator, Hermite independence number, attaining character, and explicit arithmetic-operation and integer-size bounds are checked and registered. |
| Gyárfás–Sumner for edge-stable graphs and shift subgraphs | Partial | `GyarfasSumnerSetDefined.gyarfas_sumner_set_defined` proves the [theorem for arbitrary set-defined classes](../results/gyarfas-sumner-set-defined/PROOF.md) with no hypotheses. For every $`d`$ and finite forest $`F`$ there is $`C`$ such that every finite graph whose vertices are distinct $`d`$-tuples, with adjacency decided by a common test of the cross-equality pattern, and with no induced $`F`$, satisfies $`\chi(G)\le C\,\omega(G)^{2^d-1}`$. The directed-test variant is also proved. The edge-stable theorem, the algebraic applications, the comb-or-ladder theorem and the caterpillar supplement are not formalized. [Scope](../results/gyarfas-sumner-set-defined/FORMALIZATION.md) |
| Tight six speeds and critical planes | Partial | The consecutive six-speed set has global value `1/7`. The complete split certificate for the prime-257 minimum-pair-20 probe is checked and registered, including its original normalized-support exclusion without a certificate premise. Full prime coverage, uniqueness, unconditional plane classification, and the large-norm consequence remain open. |
| Six-speed spectrum | Partial; complete realization direction | Every proposed value `(P−1)/(6P)` for `P ≥ 7`, `P % 6 = 1 or 5`, is attained by six distinct positive primitive speeds. The consecutive and progression families, the `P=11` boundary and displayed finite examples have checked exact global values. The universal family and off-family classification remains incomplete. |
| Eight-runner equality cases | Partial | All three displayed sets have global value `1/8`. Exhaustiveness remains open. |
| Nine-runner equality case | Partial | The consecutive set has global value `1/9`. Uniqueness remains open. |
| Symmetric four-point density | Complete | Exact real packing and covering densities for every literal translated symmetric four-point integer set, including common-divisor normalization. Both periodic constructions and the two sharp local interval lengths are proved. |
| Mauldin’s circle subgroup problem | Complete | `MauldinCircleOrigami.exists_circle_subgroup` proves the full [theorem](../results/mauldin-circle-origami/PROOF.md) with no assumed theorem, and `mauldin_problem_4_8` answers the question. The closing consequence, which rests on published theorems, is not formalized. [Scope](../results/mauldin-circle-origami/FORMALIZATION.md) |
| Matijasevick’s odd-target conjecture | Partial | `Erdos361OddTarget.matijasevick_conjecture_9_4_of_freimanSparse` proves [Conjecture 9.4](../results/erdos-361/README.md): for fixed $`0\lt c\lt 1`$ and all large odd $`t`$, the even numbers up to $`\lfloor ct\rfloor`$ form the unique largest set with no subset summing to $`t`$. Roth’s theorem comes from Mathlib; the sparse case of Freiman’s $`3k-3`$ lemma enters as the explicit hypothesis `FreimanSparseLemma`. The case $`c=1`$ is unconditional. The uniform exact theorem is not formalized. [Scope](../results/erdos-361/FORMALIZATION.md) |
| Packing with two nonmixed gaps | Complete | The exact three-case packing and real circle formula for every positive gap pair and arbitrary positive gap counts, including gcd normalization, literal tile semantics, periodic attainment, and the stated example. |
| Klotz’s logarithmic densities | Complete | `KlotzLogarithmicDensity.klotz_exact_range` proves the full [classification](../results/klotz-logarithmic-density/proof.md) with no assumed theorem: the attainable triples are exactly $`0\le a\le b\le c\lt1`$. [Scope](../results/klotz-logarithmic-density/FORMALIZATION.md) |
| Haralambis three-difference theorem | Complete | Exact equality of actual extremal density and real circle value for every positive triple, with no coprimality premise. An optimal periodic set has a pair-sum period. The proof includes finite balanced orientations, signed defects, odd periods, interval counting, and the explicit `{2,5,9}` example. |
| Erdős–Hajnal–Tuza local transversal problem | Complete | `Erdos616LocalTransversals.transversalNumber_le` proves the [partial theorem](../results/erdos-616-local-transversals/LINEAR-ERRORS.md) with constant $`5+10^{-8}`$ and no assumed theorem. The optimal bound remains open. [Scope](../results/erdos-616-local-transversals/FORMALIZATION.md) |
| Five-speed spectrum | Partial | All twelve example values and both critical-family reductions are checked. The unconditional four-speed gap theorem is proved: below `2/9`, precisely the two scaled critical directions occur, both with value `1/5`. This also proves the four-speed runner bound. The unconditional five-speed lower bound `L(v) ≥ 1/6` is also proved by Renault’s argument. All 122,880 indexed plane cases and the five-speed coordinate cutoff are checked, and their gap input is now available. The bounded five-speed classification remains open. |
| Tight nine-speed sets | Partial | The consecutive direction has exact global value `1/10`. The norm cutoff and prime selection are checked under explicit smaller-dimensional runner bounds. Those bounds, exhaustive modular classification and uniqueness remain open. |
| Seven-speed spectrum | Partial | Realization, the 27 displayed exceptional values, and sharp candidate bounds are checked. The critical-plane classification and large-norm family bridge are registered under explicit `LonelyRunnerBound 5` and primitive tight-six classification hypotheses. Unconditional tuple exhaustiveness remains open. |
| Eight-speed spectrum | Partial | All three displayed product families are classified and evaluated within those families, including both exceptional `s=1` values. All 17 displayed sporadic values are checked. The norm bound and exhaustive classification outside the families remain open. |
| Eleven-through-fourteen-runner equality | Partial | The displayed equality directions have their exact global values. Norm cutoffs and prime selection are checked under explicit smaller-dimensional runner bounds. Those bounds, modular exhaustiveness and uniqueness remain open. |
| Carlet’s linear structure question for APN maps | Complete | `CarletAPNLinearStructures.carlet_open_problem_1` answers Carlet’s question for every APN map on $`\mathbb F_2^n`$: the differential support has a linear structure exactly when $`n=2`$, and then exactly one. `theorem3` gives at least $`4\cdot 2^n`$ changed entries for every nonzero translation when $`n\ge3`$, with equality for the cube map on $`\mathbb F_8`$. `theorem2` gives the affine-spanning and bent-mask bounds in even dimension. Affine spanning is stated in its hyperplane form. [Scope](../results/carlet-apn-linear-structures/FORMALIZATION.md) · [Lean](../lean/Conjectures/CarletAPNLinearStructures.lean) |
| Letac’s dice conjecture with at most two representations per sum | Complete | `LetacUnfairDice.letac_unfair_dice_two_representations` proves the written partial theorem for arbitrary finite supports in $`\mathbb Z`$ and arbitrary real probabilities: if X + Y is uniform on its support and every integer has at most two representations, then X and Y are uniform and every attainable sum has exactly one representation. The unrestricted conjecture is not covered. [Scope](../results/letac-unfair-dice/FORMALIZATION.md) · [Lean](../lean/Conjectures/LetacUnfairDice.lean) |
| Ryser–Brualdi–Stein near-transversals | Partial | `RyserBrualdiSteinPartial.card_blockNearTransversals` counts exactly $`2^{m+1}`$ near-transversals of any binary extension that use one cell in each block over a connected 2-plex except a chosen one. `exists_four_disjoint_blockNearTransversals` gives four disjoint ones, `le_card_nearTransversals` gives at least $`2m\cdot 2^{m+1}`$ near-transversals, and `binaryExtension_cyclic_prime` treats the cyclic square of prime order. The affine transfer theorem, the Hamiltonian lifts and the towers are not formalized. [Scope](../results/ryser-brualdi-stein/FORMALIZATION.md) · [Lean](../lean/Conjectures/RyserBrualdiSteinPartial.lean) |
| Sharp Fourier rank for plateaued spectra and the dimension of bent families | Complete | `PlateauedFourierRank.affine_rank_add_le` proves $`\dim\mathop{\mathrm{aff}}(\mathop{\mathrm{supp}}\widehat f)+\lvert Q\widehat f(x)\rvert\le 2Q-1`$ for every Boolean sign, every power of two $`Q`$ clearing the denominators and every frequency $`x`$. `plateaued_affine_rank_le` and `plateaued_linear_rank_le` give the bounds $`2^{m+1}-2`$ and $`2^{m+1}-1`$ for plateaued spectra of size $`4^m`$, and `bent_affine_dim_le` bounds affine spaces of bent functions on $`2m`$ bits by $`2^{m+1}-1`$. `plateaued_sharp` and `bent_affine_dim_sharp` prove both bounds attained. [Scope](../results/plateaued-fourier-rank/FORMALIZATION.md) · [Lean](../lean/Conjectures/PlateauedFourierRank.lean) |
| Erdős–Graham dyadic irrationality problem | Partial | `Erdos263Dyadic.irrational_sum_floor` proves the smooth square-root example: for every real $`c\gt 0`$ the sum of $`1/\lfloor 2^{2^n}(1+c/\sqrt{n+1})\rfloor`$ is irrational. The proof replaces Ridout’s theorem by a self-contained Liouville bound via resultants. The error tolerance $`O(\exp(-n^\theta))`$, the power-logarithmic families, other algebraic bases, the recurrence criteria and the spacing and gap estimates remain written. [Scope](../results/erdos-263-dyadic/FORMALIZATION.md) · [Lean](../lean/Conjectures/Erdos263Dyadic.lean) |
| Caccetta–Häggkvist conjecture (partial) | Partial | `CaccettaHaggkvistPartial.caccetta_haggkvist_deficient_acyclic` proves that every $`r`$-outregular oriented graph on $`3r`$ vertices with indegree at least $`r-1`$ has a directed triangle when the vertices of indegree $`r-1`$ induce an acyclic digraph. `caccetta_haggkvist_minOutdeg_extension` proves the extension to positive minimum outdegree. Both take Seymour’s second-neighbourhood theorem, a cited preprint, as the explicit hypothesis `SecondNeighbourhoodTheorem`; `reverseWeighted_of_SNC` derives its weighted consequence in Lean. The cycle-core, layer and descent supplements are not formalized. [Scope](../results/caccetta-haggkvist/FORMALIZATION.md) · [Lean](../lean/Conjectures/CaccettaHaggkvistPartial.lean) |
| Davies–Jenssen–Perkins–Roberts independence ratio | Partial | `TriangleFreeIndependenceRatio.linear_bound_of_radziszowskiKreher` proves $`289m\lt n+208a`$ for every nonempty finite triangle-free graph, and `four_thirds_of_density_of_radziszowskiKreher` gives $`a\gt 4m/3`$ when $`a/n\ge 4/35`$. The published computer-assisted Radziszowski–Kreher edge bound $`e(3,k+1,n)\ge 6n-13k`$ is the explicit hypothesis `RadziszowskiKreherBound`; every other step is proved. The local extension at arbitrary activities and the large-girth limit are not formalized. [Scope](../results/triangle-free-independence-ratio/FORMALIZATION.md) · [Lean](../lean/Conjectures/TriangleFreeIndependenceRatio.lean) |
| Grekos’s typical order problem | Partial | `GrekosTypicalOrder.S_three_le_five` proves the upper bound $`S(3)\le 5`$ for bases in $`\mathbb N`$: by `bad_ncard_le_two`, at most two single deletions from a basis of order at most three destroy order five. The lower-bound construction is not formalized; `S_three_eq_five_of_lowerBoundBasis` derives $`S(3)=5`$ from the existence of such a basis as an explicit hypothesis. The reduction from integer sets bounded below to subsets of $`\mathbb N`$ is a paper argument. [Scope](../results/grekos-typical-order/FORMALIZATION.md) · [Lean](../lean/Conjectures/GrekosTypicalOrder.lean) |
| Davies–Kang occupancy conjecture | Complete | `DaviesKangOccupancy.davies_kang_occupancy` proves Conjecture A for every finite simple graph and every activity $`\lambda>0`$: the hard-core occupancy is at least $`\sum_v\lambda/(1+(d(v)+1)\lambda)`$, with equality exactly for disjoint unions of cliques. `davies_kang_weighted` proves the weighted form with arbitrary activities $`x_v\ge0`$ and its equality case. The positive-correlation step uses Mathlib's four functions theorem instead of the written coupling. [Scope](../results/davies-kang-occupancy/FORMALIZATION.md) |
| Shiu’s harmonic denominator counting conjecture | Partial | `ShiuHarmonicDenominators.harmonic_den_gap` proves the [gap theorem](../results/shiu-harmonic-denominators/README.md): for every real $`A>1`$ there are arbitrarily large $`x`$ such that every $`n`$ in $`[x,Ax]`$ has a harmonic denominator smaller than $`\mathop{\mathrm{lcm}}(1,\ldots,n)`$. `not_shiuConjecture` refutes the two-sided estimate. Kronecker’s theorem is proved in the module; Emsalem’s published hyperplane bound enters as the explicit hypothesis `EmsalemHyperplaneBound`. [Scope](../results/shiu-harmonic-denominators/FORMALIZATION.md) |
| Misère Domination Game | Complete | `MisereDominationGame.misere_domination_paths_and_cycles` proves the classification for every order: on Mathlib's `pathGraph n` the second player wins exactly for $`n=1`$, $`n=5`$ and $`n\equiv2\pmod 4`$; on `cycleGraph n` the first player wins exactly for $`n=4`$, $`n=8`$ and $`n\ge13`$ with $`n\equiv1\pmod4`$. The game is defined directly on the graph under the misère convention. `HA` and `HB` prove the outcome rule for all sums of octal 0.337 heaps in a summary-coordinate form. The periodicity disproof and the follow-up quotient and cycle-sum pages remain written. [Scope](../results/misere-domination-game/FORMALIZATION.md) |
| Eriksson’s quantum Schrijver and Bethe conjectures | Partial | `QuantumSchrijver.problem83_counterexample` and `problem83_unbounded` prove, with no extra hypothesis, that the proposed upper estimate of Problem 8.3 fails by an unbounded factor for two positive definite matrices of order two. `quantum_schrijver_bounds_of_AOG` proves both lower inequalities (7) and (8) in every order, assuming the published polynomial pairing theorem of Anari and Oveis Gharan as the explicit hypothesis `AOGPairing`. Orders at least three and the trace-one form of the counterexample, the order-three supplement and the cyclic construction are not formalized. [Scope](../results/quantum-schrijver/FORMALIZATION.md) |
| Induced cycles with short factors | Partial | `InducedCyclesShortFactors.square_factor_induced_cycles_half` proves that every finite simple cubic graph with a spanning square factor has an induced 2-regular subgraph on at least half its vertices. `joined_tight` and `joined_connected` prove that the joined examples on $`12t`$ vertices are connected and attain equality for every $`t\ge1`$. The mixed triangle-and-square theorem, its strict inequality and the necessity half of the equality classification remain written. [Scope](../results/induced-cycles-short-factors/FORMALIZATION.md) |
| Rank and affine obstructions for the Erdős box problem | Partial | `Erdos1158AffineBoxes.table_rank_ge_of_eight_le` and `table_rank_ge_of_odd` prove the four-part rank obstruction over every finite field for $`d\ge8`$, and for $`d\ge6`$ when $`q`$ is odd: a box-free table has rank at least $`d+1`$ after centering across each split into two pairs. `threePart_hasBox_of_odd` proves that the three-part construction always has a box in odd characteristic, and `rect_test_at` proves the rectangle test. Even $`q`$ with $`d\in\{6,7\}`$, the even-characteristic structure and classification, and the finite-difference line theorem remain written. [Scope](../results/erdos-1158-affine-boxes/FORMALIZATION.md) |
| Plagne’s asymptotic typical order problem | Complete | The [construction](../lean/Conjectures/GrekosGrowthEstimate.lean) prescribes the order after every subset of the marks is deleted. The two bounds imply that S(h)/h tends to 2. The [uniform bound](../lean/Conjectures/GrekosUniformBound.lean) controls exceptional deletions independently of the basis. [Scope](../results/grekos-order-growth/FORMALIZATION.md) |
| Klotz’s logarithmic density question for one linear equation | Partial | For every homogeneous equation, `KlotzLinearEquation.klotz_limit_exists_and_sup_le_limit` proves that $`L(N)/\log N`$ converges and that the supremum of lower densities is at most the supremum of upper densities, which is at most that limit. The full equality is proved for equations with zero coefficient sum, with coefficients of one sign, or with at most two nonzero coefficients. The main case of at least three nonzero coefficients of mixed signs remains written. [Scope](../results/klotz-linear-equation/FORMALIZATION.md) |
| Bienvenu–Girard–Lê’s typical order problem for translatable semigroups | Partial | `GrekosGroupOrders.S_le` proves $`S_G(h)\le 2h-1`$ for every infinite abelian group $`G`$ and $`h\ge2`$. `S_eq_of_dilFull` and `S_eq_of_exponent_two` prove $`S_G(h)=2h-1`$ when every dilate $`d\cdot G`$ with $`1\le d\le 2h-1`$ has the cardinality of $`G`$, or when $`G`$ has exponent two, by formalizing the symmetric construction transfinitely; corollaries cover torsion-free groups, divisible groups and $`\mathbb Z`$. The prime-field construction, the quotient lifting for the remaining groups and the semigroup bounds remain written. [Scope](../results/grekos-group-orders/FORMALIZATION.md) |
| Botsford’s interval-difference and cycle-spectrum conjectures | Partial | `BotsfordCycleSpectra.two_rpow_isBigO_d` proves the lower half $`2^{m/2}=O(d(m))`$. `d_isTheta_iff_spanBound` reduces the theorem to inputs with fixed endpoints, `avoid_card_mul` proves the matching estimate and `card_parityImg_le` proves the parity-case count $`\lvert\mathcal P_n\rvert\le1216\cdot2^{n/2}`$. The upper half is derived from the stability estimate and the interval-case count, which enter as the explicit hypotheses `StabilityEstimate` and `IntervalCountBound`; the graph statements are not formalized. [Scope](../results/botsford-cycle-spectra/FORMALIZATION.md) |
| Dyer–Payne–Shalaby–Wicks’s Skolem pivot questions | Partial | `RosaSkolemPivots.windmill_not_pivot_labelable` proves the negative answer to Question 2 for every windmill of order $`4m`$ with $`m\ge5`$. `hub_label_zero` and `disjoint_heavy_card_le` prove the deterministic core of Question 1, and `path_criterion_necessary` and `private_corner_necessary` prove that both coverage tests are necessary. `rosa_linear_hub` proves the linear bound for Rosa’s conjecture at a hub, with the published existence half of Simpson’s theorem as the explicit hypothesis `SimpsonExistence`. The exponential decay, the counting formula of Question 3, the sufficiency of the tests and the small-order supplement remain written. [Scope](../results/rosa-skolem-pivots/FORMALIZATION.md) |
| Draganić and Girão’s linear chord question | Complete | `LinearChordFraction.linear_chord_fraction` proves that for every $`d\ge1`$, $`\varepsilon\gt0`$ and $`g`$ there are arbitrarily large finite simple bipartite graphs, in Mathlib’s `SimpleGraph`, with minimum degree at least $`d`$, every cycle longer than $`g`$, and fewer than $`\varepsilon\ell`$ chords on every cycle of length $`\ell`$. The matching lemma, the deterministic estimate, the attachment construction and the cycle count are all proved; no external theorem enters as a hypothesis. [Scope](../results/linear-chord-fraction/FORMALIZATION.md) |
| Pereira–Plosker's trumping conjecture at a boundary zero | Partial | `PereiraPloskerTrumping.countable_catalyst_iff` proves the [catalyst criterion](../results/pereira-plosker-trumping/PROOF.md). The counterexamples and Dini case are also proved. The catalyst entropy note is not. [Scope](../results/pereira-plosker-trumping/FORMALIZATION.md) |
| Cohen’s logarithmic question on monochromatic progressions | Complete | `Erdos187Cohen.exists_coloring_progression_bound` and `cohen_logarithmic_guarantee_false` prove the [bound and negative answer](../results/erdos-187-cohen/PROOF.md) with no assumed theorem. The optimal rate is open. [Scope](../results/erdos-187-cohen/FORMALIZATION.md) |
| Erdős and Graham’s factorial-sum divisibility problem | Partial | `Erdos404FactorialSums.fixed_start` proves the [fixed-start theorem](../results/erdos-404-factorial-sums/fixed-start.md) with no assumed theorem. The density theorem is not formalized. [Scope](../results/erdos-404-factorial-sums/FORMALIZATION.md) |
| Erdős–Harzheim distinct consecutive sums | Partial | `Erdos357Greedy.greedy_after_crossing` and `greedy_log_sum_bound` prove the [greedy-sequence theorem](../results/erdos-357-distinct-consecutive-sums/greedy.md) with no assumed theorem. The finite lower bound and the other notes are not formalized. [Scope](../results/erdos-357-distinct-consecutive-sums/FORMALIZATION.md) |
| Turán density on one more vertex than the uniformity | Partial | `TuranGrowingFacets.turanDensity_facets_bounds` proves the [density theorem](../results/turan-growing-facets/PROOF.md) for $`3\le k\le r+1`$ with no assumed theorem. The prime-multiple corollary (Erdős 538) is not formalized. [Scope](../results/turan-growing-facets/FORMALIZATION.md) |
| Opposite edges in Conway’s 99-graph problem | Partial | `ConwayNinetyNineTransport.edge_transport` and `dart_transport` prove the [transport theorems](../results/conway-99-transport/PROOF.md). The cycle-space, integral-rank and incidence results are not formalized. Existence of the graph remains open. [Scope](../results/conway-99-transport/FORMALIZATION.md) |
| Ge–Lê’s polynomial essential-component problem | Partial | `GeLeEssentialComponents.exists_set_density_unchanged_by_fg_semigroup_sums` proves the polynomial theorem in Ge and Lê’s truncated form over every finite field: one set of density $`\alpha`$ keeps density $`\alpha`$ after adding any nonempty subset of bounded sums from any finitely generated monoid. `geLe_F2_not_isEssentialComponent` gives the negative answer to their final Problem in $`\mathbb F_2[t]`$. The untruncated variant, the error rate and the integer and vector-space constructions remain written. [Scope](../results/ge-le-essential-components/FORMALIZATION.md) |
| Martins’s sharp counting question for minimal covering systems | Partial | `Erdos1188CoveringSystems.lower_bound` proves, with no hypotheses, that $`k(x)\ge(1-\log2-\varepsilon)x`$ and $`\log F(x)\ge(1-\log2-\varepsilon)x\log x`$ for all large $`x`$. This is the new construction, including the Mertens-type tail and smooth-part estimates it needs. `main_theorem` derives both limits from Martins’s published upper bounds, stated as the explicit hypothesis `MartinsUpper`. [Scope](../results/erdos-1188-covering-systems/FORMALIZATION.md) |
| Edel–Pott’s APN switching invariant problem | Partial | `InverseAPNSwitching.inverse_switch_isAPN_iff` proves Theorem 1 over `GaloisField 2 n` for every odd $`n\ge3`$ and $`u\ne0`$: $`I+uf`$ is APN exactly when $`f`$ is a constant plus $`\mathrm{Tr}(Ax+B/x)`$ with $`\mathrm{Tr}(Bu)=0`$. `inverse_switch_finrank` shows that the switches form a subspace of dimension $`2n`$, and `inverse_switch_EA` gives EA equivalence to inversion. The graph-symmetry invariant (Theorem 2) is not formalized. [Scope](../results/inverse-apn-switching/FORMALIZATION.md) |
| Chae–Lee’s vanishing exponent conjecture | Complete | `ChaeLeeLargeOrder.exponent_tends_to_zero` proves that for every $`\varepsilon\gt0`$ and all large $`k`$, every finite abelian group $`G`$ of large enough order has a set $`S`$ with at most $`\lvert G\rvert^{\varepsilon}`$ missing elements that is not a $`k`$-fold sumset. `main_theorem` gives the quantitative bound with exponent $`1/L+1-(1-1/b)^2`$, and `selection_lemma` the common-summand selection. No external theorem enters as a hypothesis. [Scope](../results/chae-lee-large-order/FORMALIZATION.md) |
| Trifference and the weighted fourth moment (partial) | Complete | `TrifferenceFourthMoment.weighted_fourth_moment` and `signed_triple_bound` prove the [written estimate](../results/trifference/MOMENT.md) with no assumed theorem. The growth rate remains open. [Scope](../results/trifference/FORMALIZATION.md) |
| Orientations of high-chromatic graphs | Partial | `Erdos761Orientations.fixed_palette_order_bound` and `set_defined_orientation_bound` prove the first two [bounds](../results/erdos-761-orientations/) with no assumed theorem. The limitation construction is not formalized. The Erdős–Neumann-Lara conjecture remains open. [Scope](../results/erdos-761-orientations/FORMALIZATION.md) |
| Erdős’s square-mean basis problem | Partial | `Erdos1192QuadraticEnergy.energy_lower_bound` and `graph_threshold_sharp` prove the [polynomial graph theorem](../results/erdos-1192-quadratic-energy/PROOF.md) with no assumed theorem. The [signed translates theorem](../results/erdos-1192-quadratic-energy/SIGNED.md) is not formalized. [Scope](../results/erdos-1192-quadratic-energy/FORMALIZATION.md) |
| Erdős–Graham odd-cycle Ramsey ratios | Complete | `Erdos554OddCycleRatios.oddCycle_ratio_tendsto_zero` proves the [limit](../results/erdos-554-odd-cycle-ratios/triangle.md) for every fixed odd cycle of length at least seven, with no assumed theorem. The five-cycle ratio remains open. [Scope](../results/erdos-554-odd-cycle-ratios/FORMALIZATION.md) |
| Binary Sidon spaces and cyclic orbit codes at half dimension | Partial | `BinarySidonSpaces.no_binary_sidon_space` proves that for every $`k\ge4`$ and every $`k`$-dimensional $`\mathbb F_2`$-subspace $`V`$ of `GaloisField 2 (2k)` some $`t\notin\{0,1\}`$ has $`\dim(V\cap tV)\ge2`$, so no binary Sidon space of dimension $`k`$ exists there. The cyclic orbit code consequences and the small-dimension examples are not formalized. [Scope](../results/binary-sidon-spaces/FORMALIZATION.md) |
| Dall’Ara–Dumitrescu’s higher-dimensional cube covering question | Complete | `DallaraDumitrescuCubeCovering.F_le` proves $`F(Q^d)\le2^{-d}-\frac1{1088}(2/7)^{d-2}`$ for every $`d\ge3`$, where $`F`$ is the infimum over finite families of axis-parallel closed cubes of the largest disjoint union volume divided by the union volume. `F_lt` gives the strict inequality $`F(Q^d)\lt2^{-d}`$. The planar gadget, the lifted families and the limit are all proved. [Scope](../results/dallara-dumitrescu-cube-covering/FORMALIZATION.md) |
| Pikhurko–Yang–Zhu’s augmented pentagon problem | Partial | `TuranAugmentedPentagon.main_theorem` proves that for all $`n\ge r\ge2`$ there is an $`r`$-uniform hypergraph on $`n`$ vertices with at least $`\binom nr/(728r)`$ edges in which every link of an $`(r-2)`$-set is bipartite, so it contains no augmentation of any non-bipartite graph. The passage to the Turán density limit and the cited upper bound $`1/r`$ are not formalized. [Scope](../results/turan-augmented-pentagon/FORMALIZATION.md) |
| Erdős’s jump conjecture for 4-graphs | Complete | `Erdos1075UniformityFour.not_isJump_three_thirtyseconds` proves that $`3/32`$ is not a jump for 4-uniform hypergraphs, with `IsJump` the Erdős–Frankl–Rödl definition. `main_theorem` gives the construction: for every $`\gamma\gt4^{-4}`$ there is $`\varepsilon\gt0`$ such that all large $`N`$ admit a 4-graph with at least $`(1+\varepsilon)(N/4)^4`$ edges in which every nonempty $`m`$-set spans fewer than $`\gamma m^4`$ edges. The Lagrangian bounds, the cycle gain and the blow-up are all proved. The classical fact that smaller thresholds are jumps is not formalized. [Scope](../results/erdos-1075-uniformity-four/FORMALIZATION.md) |
| Černý’s conjecture for swaps and directed three-cycles (partial) | Complete | `CernyTwoPositions.cerny_swaps_three_cycles` proves that if a set of letters on $`n`$ states contains swaps and directed three-cycles with connected supports and also a singular letter, then some reset word has length at most $`(n-1)^2`$. `two_positions` proves the routing theorem: with at least two occupied positions and $`r`$ holes, any two positions can be filled in at most $`2r`$ moves, and `path_two_positions_sharp_iff` shows this is sharp on the path. [Scope](../results/cerny-two-positions/FORMALIZATION.md) |
| Alon–Friedgut–Kalai–Kindler’s random independent-set conjecture | Partial | `AFKKRandomInducedSubgraphs.main_theorem` proves that for every $`0\lt p\le1`$ there are graphs $`G_j`$ with $`n_j\to\infty`$, independence number at least $`pn_j/4096`$, and probability at least $`1-2^{-(j+8)^3}`$ that a $`p`$-random vertex subset keeps the full independence number. `not_AFKKConjecture29` disproves Conjecture 2.9 of the source. Conjectures 2.8 and 5.1 and the regular version are not formalized. [Scope](../results/afkk-random-induced-subgraphs/FORMALIZATION.md) |
| Frankl–Füredi's zero-or-two problem | Partial | `FranklFurediZeroTwo.frankl_furedi_zero_two_lower_bound` proves that for all $`r\ge2`$ and $`n\ge r+1`$ some $`r`$-graph on $`n`$ vertices with at least $`\binom nr/(800r^2)`$ edges has exactly 0 or 2 edges in every $`(r+1)`$-set. `frankl_furedi_even_cap_lower_bound` gives the even-cap extension with an explicit bound of order $`r^{-1-1/k}`$. The asymptotic constant $`3/(2e)`$ is not formalized. [Scope](../results/frankl-furedi-zero-two/FORMALIZATION.md) |
| Blanco–Criado–Santos on cosimple zonotope containment | Partial | `CosimpleZonotopeContainment.question_1_17_negative` proves that the explicit 36-dimensional cosimple lattice zonotope with 38 generators (half-sides 3 and 5) contains no translate of any strong lonely runner zonotope with 37 generators. `contained_cosimple_eq_up_to_signs` shows that every spanning cosimple list of nonzero vectors with a translate inside equals its generators up to order and signs. The families for every generator excess at least two and arbitrarily large dimension are not formalized. [Scope](../results/cosimple-zonotope-containment/FORMALIZATION.md) |
| Jeffries’s hypertournament conjecture | Partial | `JeffriesHypertournaments.jeffries_conjecture_6_27` proves Conjecture 6.27: there is $`g`$ such that for all $`n`$ and $`r\ge2`$ and every prescription of weak orders on the groups of 2 to $`r`$ players, $`n`$ dice with $`g(r)\cdot n!`$ faces and distinct positive labels realize every prescribed order through their win counts. `exists_dice_exact` gives the exact score formula, so ties are exact. The polynomial alternative $`O_r(n^r)`$ for the number of faces is not formalized. [Scope](../results/jeffries-hypertournaments/FORMALIZATION.md) |
| EFX allocations for additive goods (partial) | Partial | `EFXAdditiveGoods.exists_complete_efx_weaklyImproving_of_no_obstruction` proves the [main completion theorem](../results/efx-additive-goods/README.md) for valuations on a line $`v_i=\mu_i((1-t_i)a+t_ib)`$: without a crossing obstruction, every partial EFX allocation extends to a complete EFX allocation that weakly improves every agent. The strong form, both corollaries, the [ordered-preference theorem](../results/efx-additive-goods/ORDER.md) and the main [layered results](../results/efx-additive-goods/LAYERS.md) are proved too, with no published result as a hypothesis. The reduction from rank two to the line form, the full-rank instances and the floor criterion for three types are not formalized. [Scope](../results/efx-additive-goods/FORMALIZATION.md) |
| Markov uniqueness conjecture (partial) | Complete | `MarkovUniquenessPowerBounds.markoff_collision_power_bounds` proves that if $`M`$ is the largest entry of two distinct sorted positive Markoff triples, the odd part of $`M`$ splits as $`EF`$ with coprime factors satisfying $`(3M)^{12}\lt256T^{41}`$ for $`T=E,F`$, and that $`M\le10^{12}(D/P)^{11}`$ for $`D=3M\pm2`$ and every odd prime power $`P`$ dividing $`D`$. The stated uniqueness consequences are proved as well. No external theorem enters as a hypothesis. [Scope](../results/markov-uniqueness/FORMALIZATION.md) |
| Johnson’s question on blocks in nearly Sidon sumsets | Partial | `JohnsonNearlySidonBlocks.nearly_sidon_long_blocks` proves the construction: for every $`h\ge2`$ and every $`f\to\infty`$ there are sets $`A_n`$ of $`n`$ positive integers such that, for all $`r+s=h`$ at once, $`rA_n-sA_n`$ has at most $`f(n)`$ blocks, every block has length at least $`n^h/f(n)`$, and $`\lvert rA_n-sA_n\rvert\sim n^h/(r!s!)`$. The divergence theorem (Part 1) and the location bound for order two are not formalized. [Scope](../results/johnson-nearly-sidon-blocks/FORMALIZATION.md) |
| Erdős–Graham short monochromatic odd cycles | Complete | `Erdos609ShortOddCycles.erdos609_short_odd_cycle` proves the [quadratic bound](../results/erdos-609-short-odd-cycles/README.md): for every $`k\ge1`$, every $`k`$-colouring of the edges of the complete graph on $`2^k+1`$ vertices has a monochromatic odd cycle of length at most $`16384k^2`$. No published result enters as a hypothesis. The growth order remains open. [Scope](../results/erdos-609-short-odd-cycles/FORMALIZATION.md) |
| Erdős’s square-modulus density question | Partial | `Erdos676SquareDensity.erdos676_density_criterion` proves Theorem 1: for widths $`0\le w_m\le m^2`$ and $`a_0\ge1`$, the integers with no representation $`n=am^2+b`$, $`a\ge a_0`$, $`0\le b\lt w_m`$ have a natural density, which is positive exactly when every $`w_m\lt m^2`$ and $`\sum w_m/m^2\lt\infty`$. `erdos676_almost_all_k_hits` gives the divergent case, and `erdos676_printed_criterion_all_widths` the form printed in the problem. The uniform concentration estimate (Theorem 2) and Corollaries 3 and 4 are not formalized. [Scope](../results/erdos-676-square-density/FORMALIZATION.md) |
| Hegyvári–Hennecart–Plagne bounded-gap threshold | Partial | `HHPRestrictedSumsetGaps.exists_basis_unbounded_gaps` and `exists_basis_exact_order_unbounded_gaps` prove the [lower-bound construction](../results/hhp-restricted-sumset-gaps/README.md) unconditionally: for $`h\ge5`$ a single basis of order $`h`$ has unbounded gaps in its exact distinct sums at every arity up to $`P/2`$. `kHHP_bounds` and `kHHP_tendsto` derive the upper bound and $`\log\log k(h)/h\to\log2`$ from two explicit hypotheses: the published Hegyvári–Hennecart–Plagne density theorem and Theorem 1 of Gao’s unrefereed manuscript. [Scope](../results/hhp-restricted-sumset-gaps/FORMALIZATION.md) |
| Harary’s edge reconstruction conjecture (partial) | Partial | `EdgeReconstructionMinDegree.layers_after_stripping` proves parts 1–3 of the written result for a hypothetical pair of nonisomorphic graphs with the same edge deck and at least four edges, after stripping isolated vertices: both graphs have the same minimum degree $`d`$, no two degree-$`d`$ vertices are adjacent, and two adjacent vertices of remaining degree $`d`$ force the induced four-vertex path with the stated external neighbourhoods (`four_path`). The Laplacian eigenvalue conditions and the five-position cancellation are not formalized. [Scope](../results/edge-reconstruction/FORMALIZATION.md) |
| Zhu’s vertex coloring game questions | Complete | `ZhuColoringGame.zhu_reversal` proves the theorem for all integers $`6\le k\lt L`$: a finite connected graph has chromatic number $`k`$ and game chromatic number $`k`$, yet Bob wins the coloring game with every palette size from $`k+1`$ through $`L`$. `gr_reversal` states the same for the explicit graph of the construction. The game is modelled with inductive winning strategies, and determinacy is proved (`bobWins_iff_not_aliceWins`). The vertex count and the optional endgame searches are not part of the statement. [Scope](../results/zhu-coloring-game/FORMALIZATION.md) |
| Chae–Lee’s dense sumset conjecture | Partial | `ChaeLeeThreefoldSumsets.chaeLee_conjecture_5_1_false` disproves [Conjecture 5.1](../results/chae-lee-threefold-sumsets/) through binary vector spaces and odd summand counts. Other groups and even counts are not covered. [Scope](../results/chae-lee-threefold-sumsets/FORMALIZATION.md) |
| Ferroni–Higashitani’s edge-polytope Ehrhart positivity conjecture | Complete | `EdgePolytopeEhrhart.ferroni_higashitani_conjecture_4_9_i_false` disproves Conjecture 4.9(i), with [both infinite families](../results/ferroni-higashitani-edge-polytope-ehrhart/PROOF.md). [Scope](../results/ferroni-higashitani-edge-polytope-ehrhart/FORMALIZATION.md) |
| Volkmann’s small Davenport conjecture | Partial | `ExtraspecialDavenport.volkmann_formula_false` proves the [disproof at rank 1,673](../results/extraspecial-davenport/PROOF.md) and `smallDavenport_lower_bound` the lower bound. The exact value takes Volkmann’s upper bound as a hypothesis. [Scope](../results/extraspecial-davenport/FORMALIZATION.md) |
| Erdős’s all-length unit-fraction problem | Partial | `Erdos301Density.erdos301_limsup` and `erdos301_summable_exceptional` prove the [density theorem](../results/erdos-301-density/proof.md) with no assumed theorem. The removal, transfer and numerical bounds are not formalized. The ordinary limit remains open. [Scope](../results/erdos-301-density/FORMALIZATION.md) |
| Simon's Tricomi determinant conjecture | Complete | `SimonTricomiWronskian.simon_tricomi_conjecture` proves the [full theorem](../results/simon-tricomi-wronskian/PROOF.md) for every order and all positive parameters above the staircase, with no assumed hypotheses. [Scope](../results/simon-tricomi-wronskian/FORMALIZATION.md) |
| Erdős’s minimum overlap problem | Complete | `ErdosMinimumOverlapMoments.moment_sandwich` proves the [partial theorem](../results/erdos-36-minimum-overlap/PROOF.md) for the constant defined by continuous densities. Its identification with the discrete problem is cited. The exact value remains open. [Scope](../results/erdos-36-minimum-overlap/FORMALIZATION.md) |
| Erdős’s subset-sum cardinality problem | Complete | `Erdos789SimultaneousCongruences.HasCertificate.isAdmissible` proves that simultaneous-congruence certificates certify admissibility, and `maxFailLen_order` proves that the greatest failing length for lists of nonzero integers of absolute value at most $`k^{2k}`$ has order $`k^2\log k/\log\log k`$, both directions, as in the [partial result](../results/erdos-789-simultaneous-congruences/README.md). The prime-sum estimates come from Mathlib’s Chebyshev bounds; no analytic fact is assumed. Elias disproved the general square-root lower bound. The formalization covers the certificate method. [Scope](../results/erdos-789-simultaneous-congruences/FORMALIZATION.md) |
| Bukh’s algebraically independent distance conjecture | Partial | `BukhIndependentDistances.bukh_question_false_dim` proves the negative answer in every dimension $`n\ge3`$: no bound depending only on the dimension colours every distance graph with $`k`$ positive distances algebraically independent over $`\mathbb Q`$. `exists_finite_not_colorable` gives finite point sets in $`\mathbb R^3`$ that are not $`q`$-colourable. The whole [finite proof](../results/bukh-independent-distances/finite.md) is formalized with no external hypothesis. The planar case, the transfer theorem and the exact rate $`m^{-k+o(k)}`$ are not formalized. [Scope](../results/bukh-independent-distances/FORMALIZATION.md) |
| Four-valued binary Niho decimations | Partial | `NihoFourValues.parity_test` proves the [necessary parity test](../results/niho-four-values/SIEVE.md) from the four-valued Walsh hypothesis, for every finite field of characteristic two with $`q^2`$ elements; `walsh_eq_lineCount` gives the line-count identity it rests on. The two infinite classification statements of the [entry](../results/niho-four-values/README.md) are not formalized, apart from a closing lemma of each, and neither is the bounded C++ sieve. [Scope](../results/niho-four-values/FORMALIZATION.md) |
| Mihaila–Thornburgh’s APN power exclude-multiplicity problem | Partial | `DobbertinExcludeMultiplicities.apn_power_exclude_multiplicity` proves the [all-powers theorem](../results/dobbertin-exclude-multiplicities/ALL-POWERS.md) on $`\mathrm{GF}(2^n)`$, $`n\ge3`$: every APN power graph is a maximal binary Sidon set, every off-graph point has positive exclude multiplicity, and the multiplicity is at least $`2^n/88-1/3`$ when the first coordinate is nonzero. `apn_power_vertical` gives the vertical bound outside nonzero cubes in even dimension, and `apn_power_distance` the distance bound $`\max\{2,\lceil 2^n/88+2/3\rceil\}`$. No character-sum bound enters as a hypothesis. The Dobbertin asymptotic, the effective Dobbertin bounds and the exact vertical count are not formalized. [Scope](../results/dobbertin-exclude-multiplicities/FORMALIZATION.md) |
| Liu–Mubayi’s conjecture on jumps below 4/9 | Complete | The [interval theorem](../lean/Conjectures/MubayiResult.lean) adds two closed intervals of positive length and a left neighborhood of 4/9 to the chain certificate below one third. The first non-jump for triples is still unknown. [Scope](../results/liu-mubayi-nonjump/FORMALIZATION.md) |
| Sample compression and fractional Helly order | Partial | `SampleCompressionVotes.intersection_inequality` and `fracHelly_order_sharp` prove the [sharp fractional Helly order](../results/sample-compression-votes/README.md) $`2^d`$ for classes of VC dimension $`d`$. `voting_lower` and `majority_lower` prove the voter lower bounds unconditionally. `voting_upper` and `majority_upper` prove the matching upper bounds, with the Haussler–Welzl $`\varepsilon`$-net theorem as the explicit hypothesis `EpsNetTheorem`. [Scope](../results/sample-compression-votes/FORMALIZATION.md) |
| Duke–Erdős–Rödl’s ten-cycle threshold | Complete | The [ten-cycle proof](../lean/Conjectures/TenCycleResult.lean) gives the quadratic guarantee through β = 1/2, matching clique examples and a power loss for 1/2 &lt; β &lt; 1. It handles both rounding conventions. [Scope](../results/duke-erdos-rodl-ten-cycles/FORMALIZATION.md) |
| Erdős’s reciprocal growth question for consecutive sums | Partial | `ErdosConsecutiveReciprocalGrowth.erdos_consecutive_reciprocal_growth` constructs the [sequence](../results/erdos-consecutive-reciprocal-growth/README.md): strictly increasing positive integers, none a sum of two or more consecutive terms, with reciprocal sum below $`x`$ of exact order $`(\log\log x)^2`$. `erdos_consecutive_reciprocal_growth_unbounded` shows the ratio to $`\log\log x`$ is unbounded. A weakened form of Ford’s divisor estimate enters as the explicit hypothesis `FordHypothesis`. [Scope](../results/erdos-consecutive-reciprocal-growth/FORMALIZATION.md) |
| Erdős–Faudree–Ordman’s clique-partition ratio | Complete | [The ratio theorem](../lean/Conjectures/ErdosFaudreeOrdmanFinal.lean) gives the limit 1/56, the finite lower bound at orders divisible by seven, and the sharp threshold for strict inequality infinitely often. [Proof and certificates](../results/erdos-faudree-ordman-clique-ratio/FORMALIZATION.md) |
| Mihaila–Thornburgh’s APN inverse-distance question | Partial | `APNInverseDistance.apn_inverse_distance` proves every explicit bound of the [written proof](../results/apn-inverse-distance/README.md) for fields of $`Q=2^n`$ elements, $`n\ge3`$ odd: an APN map $`G\ne I`$ has $`d(I,G)\ge\ell+2`$, so Theorem 1.3 is never attained, and $`d(I,G)\ge Q/3-9Q^{3/4}`$. The dimensions 3, 5, 7 and 9 are checked by kernel-evaluated certificates. Special cases of Weil’s bound and the Kloosterman bound enter as explicit hypotheses. [Scope](../results/apn-inverse-distance/FORMALIZATION.md) |
| Kohonen’s symmetry question for extremal two-stamp bases | Partial | `KohonenExtremalSymmetry.finite_upper_bound` proves the [finite upper bound](../results/kohonen-extremal-symmetry/README.md): if $`0\in A`$, $`K=\#A\ge100000`$, $`A+A`$ covers $`[0,N]`$ with $`N\ge\max A`$ and the end discrepancy is at most $`10^{-6}`$, then $`N\lt0.402995K^2`$. `symmetric_upper_bound` gives the symmetric case. `extremizer_not_symmetric` derives asymmetry of extremizers with the ordinary lower construction as an explicit hypothesis. The extension to restricted bases is not formalized. [Scope](../results/kohonen-extremal-symmetry/FORMALIZATION.md) |
| Heinig’s Andrásfai bipartification conjecture | Partial | `HeinigAndrasfaiBipartification.heinig_conjecture6_of_BCL` and `heinig_conjecture6_weighted_of_BCL` prove the [main theorem](../results/heinig-andrasfai-bipartification/README.md), unweighted and with arbitrary nonnegative real vertex weights: every finite graph homomorphic to an Andrásfai graph can be made bipartite by deleting edges of total weight at most $`(\sum p)^2/25`$. Both take Balogh–Clemen–Lidický’s published dense-tail theorem, a flag-algebra result, as the explicit hypothesis `BCLDenseTail`. `heinig_three_cut_alternative` is unconditional. [Scope](../results/heinig-andrasfai-bipartification/FORMALIZATION.md) |
| Green–Ruzsa’s prime sumset prediction | Partial | `GreenRuzsaPrimeSumsets.green_ruzsa_sumset_lower_bound` proves the [sumset theorem](../results/green-ruzsa-prime-sumsets/PROOF.md) with explicit quantifiers: there are $`c\gt0`$ and $`N_0`$ such that every prime $`p\ge N_0`$ has at least $`c\,p^{2+\alpha}(\log p)^{-2}2^{p/3}`$ distinct sumsets $`A+A`$, $`A\subseteq\mathbb Z_p`$, where $`\alpha=\tfrac7{12}\log_2(3/2)\gt1/3`$. `green_ruzsa_prediction_false` derives the disproof of the $`O(p^22^{p/3})`$ prediction. No prime-distribution theorem is assumed. The [difference companion](../results/green-ruzsa-prime-sumsets/DIFFERENCES.md) is not formalized. [Scope](../results/green-ruzsa-prime-sumsets/FORMALIZATION.md) |
| Chandran–Di Stefano–Haritha–Thomas–Tuite general-position conjecture | Complete | `GeneralPositionNordhausGaddum.igp_add_igp_compl_le` and `igp_mul_igp_compl_le` prove both [general-position assertions](../results/general-position-nordhaus-gaddum/README.md) for every finite simple graph on $`n`$ vertices: $`\chi_{gp,i}(G)+\chi_{gp,i}(\overline G)\le n+1`$ and $`\chi_{gp,i}(G)\,\chi_{gp,i}(\overline G)\le((n+1)/2)^2`$. The mixed inequality (1) and Gallai’s lower bound for critical graphs are proved too. No published result enters as a hypothesis. [Scope](../results/general-position-nordhaus-gaddum/FORMALIZATION.md) |
| Cames van Batenburg–Kang’s bounded-codegree graph packing problem | Complete | The [triple-codegree theorem](../lean/Conjectures/TripleResult.lean) covers all orders with no degree ratio restriction. The [pair-codegree theorem](../lean/Conjectures/PackingBoundedCodegree.lean) gives the constant 30000t. [Scope](../results/packing-bounded-codegree/FORMALIZATION.md) |
| Yan–Peng’s sparse hypergraph conjecture | Complete | Lean proves the [sparse bound](../lean/Conjectures/YanPengSparsePerfection.lean), [optimal exponent](../lean/Conjectures/YanPengSharpOptimal.lean), [second value](../lean/Conjectures/YanPengSecondExact.lean), [asymptotic gap](../lean/Conjectures/YanPengGapLimit.lean) and [exact Turán theorem](../lean/Conjectures/YanPengStableResult.lean). [Scope](../results/yan-peng-sparse-perfection/FORMALIZATION.md) |
| Yan–Peng disjoint-union conjecture | Complete | `YanPengDisjointUnions.disjoint_union_lagrangian_perfect` proves the [theorem](../results/yan-peng-disjoint-unions/PROOF.md) for all large total orders, with no assumed theorem. [Scope](../results/yan-peng-disjoint-unions/FORMALIZATION.md) |

The full verification receipts are collected in [Lean verification checkpoints, part 1](lean-checkpoints-1.md), [Lean verification checkpoints, part 2](lean-checkpoints-2.md).

## Complete gamma-quotient theorem

[Read checkpoint](lean-checkpoints-1.md#complete-gamma-quotient-theorem).

## Complete Chow interlacing theorem

[Read checkpoint](lean-checkpoints-1.md#complete-chow-interlacing-theorem).

## Complete root-radius theorems

[Read checkpoint](lean-checkpoints-1.md#complete-root-radius-theorems).

## Formalizations of previously resolved results

[Read checkpoint](lean-checkpoints-1.md#formalizations-of-previously-resolved-results).

## War

[Read checkpoint](lean-checkpoints-1.md#war).

## Exact denominator certificates

[Read checkpoint](lean-checkpoints-1.md#exact-denominator-certificates).

## Complete Egyptian-fraction theorem

[Read checkpoint](lean-checkpoints-1.md#complete-egyptian-fraction-theorem).

## CUT Family B

[Read checkpoint](lean-checkpoints-1.md#cut-family-b).

## Reverse-solitaire dynamics

[Read checkpoint](lean-checkpoints-1.md#reverse-solitaire-dynamics).

## Exact loneliness certificates

[Read checkpoint](lean-checkpoints-1.md#exact-loneliness-certificates).

## Reproduce

[Read checkpoint](lean-checkpoints-1.md#reproduce).

## Validation receipt, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#validation-receipt-18-november-2026).

## Completed Batista checkpoint, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#completed-batista-checkpoint-18-november-2026).

## CUT automata foundations

[Read checkpoint](lean-checkpoints-1.md#cut-automata-foundations).

## Binary-semantics checkpoint, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#binary-semantics-checkpoint-18-november-2026).

## Complete padding and lower-value semantics

[Read checkpoint](lean-checkpoints-1.md#complete-padding-and-lower-value-semantics).

## Complete two-pile certificate

[Read checkpoint](lean-checkpoints-1.md#complete-two-pile-certificate).

## Numerical error languages

[Read checkpoint](lean-checkpoints-1.md#numerical-error-languages).

## Finite decision tests and paused continuation

[Read checkpoint](lean-checkpoints-1.md#finite-decision-tests-and-paused-continuation).

## Resumed campaign, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#resumed-campaign-18-november-2026).

## Complete general CUT decision test

[Read checkpoint](lean-checkpoints-1.md#complete-general-cut-decision-test).

## Checked analytic solitaire transfer

[Read checkpoint](lean-checkpoints-1.md#checked-analytic-solitaire-transfer).

## Complete symmetric four-point densities

[Read checkpoint](lean-checkpoints-1.md#complete-symmetric-four-point-densities).

## General finite CUT decision theorem

[Read checkpoint](lean-checkpoints-1.md#general-finite-cut-decision-theorem).

## Checked five-speed components

[Read checkpoint](lean-checkpoints-1.md#checked-five-speed-components).

## Local extension validation, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#local-extension-validation-18-november-2026).

## Exact density theorems

[Read checkpoint](lean-checkpoints-1.md#exact-density-theorems).

## Common loneliness interface

[Read checkpoint](lean-checkpoints-1.md#common-loneliness-interface).

## Rectangle combinatorial inputs

[Read checkpoint](lean-checkpoints-1.md#rectangle-combinatorial-inputs).

## Gap-five and gap-seven character classification

[Read checkpoint](lean-checkpoints-1.md#gap-five-and-gap-seven-character-classification).

## Complete Haralambis theorem, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#complete-haralambis-theorem-18-november-2026).

## Combined verified checkpoint, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#combined-verified-checkpoint-18-november-2026).

## Additive integration, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#additive-integration-19-november-2026).

## Complete distance-graph classifications, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#complete-distance-graph-classifications-18-november-2026).

## Rectangle components, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#rectangle-components-18-november-2026).

## Two-direction plane reduction

[Read checkpoint](lean-checkpoints-1.md#two-direction-plane-reduction).

## Complete Pham denominator result, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#complete-pham-denominator-result-19-november-2026).

## Checked finite Motzkin theorem, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#checked-finite-motzkin-theorem-19-november-2026).

## Pham and finite Motzkin integration receipt

[Read checkpoint](lean-checkpoints-1.md#pham-and-finite-motzkin-integration-receipt).

## Complete rectangle asymptotic, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#complete-rectangle-asymptotic-19-november-2026).

## Finite planes and coordinate cutoffs, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#finite-planes-and-coordinate-cutoffs-19-november-2026).

## Combined rectangle and plane integration, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#combined-rectangle-and-plane-integration-19-november-2026).

## Complete concrete CUT games, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#complete-concrete-cut-games-19-november-2026).

## Erdős 607 checked foundations, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#erdős-607-checked-foundations-19-november-2026).

## Hosted verification of the Pham/finite-Motzkin checkpoint

[Read checkpoint](lean-checkpoints-1.md#hosted-verification-of-the-phamfinite-motzkin-checkpoint).

## CUT and line-size foundation integration, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#cut-and-line-size-foundation-integration-19-november-2026).

## Graph theorem, runner families, and deterministic hyperplane registration

[Read checkpoint](lean-checkpoints-1.md#graph-theorem-runner-families-and-deterministic-hyperplane-registration).

## Concurrent registration union

[Read checkpoint](lean-checkpoints-1.md#concurrent-registration-union).

## Erdős 607 geometry and analytic profile, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#erdős-607-geometry-and-analytic-profile-19-november-2026).

## Complete four-speed gap and runner bound

[Read checkpoint](lean-checkpoints-1.md#complete-four-speed-gap-and-runner-bound).

## General compact Motzkin equality, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#general-compact-motzkin-equality-19-november-2026).

## Relation formulas, Euler correction, and finite tuple reconstruction

[Read checkpoint](lean-checkpoints-1.md#relation-formulas-euler-correction-and-finite-tuple-reconstruction).

## Exact generating function and cyclic Motzkin formulas, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#exact-generating-function-and-cyclic-motzkin-formulas-19-november-2026).

## Full hosted verification of the 397-module checkpoint

[Read checkpoint](lean-checkpoints-1.md#full-hosted-verification-of-the-397-module-checkpoint).

## Hosted replay of the four-speed integration snapshot

[Read checkpoint](lean-checkpoints-1.md#hosted-replay-of-the-four-speed-integration-snapshot).

## Five-speed finite certificate checkpoint, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#five-speed-finite-certificate-checkpoint-19-november-2026).

## Five-speed root candidate and component gates, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#five-speed-root-candidate-and-component-gates-19-november-2026).

## Frankl counting components — 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#frankl-counting-components--19-november-2026).

## Frankl large-generator theorem — 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#frankl-large-generator-theorem--19-november-2026).

## Hadamard automorphism arithmetic

[Read checkpoint](lean-checkpoints-1.md#hadamard-automorphism-arithmetic).

## Hadamard automorphism Fourier component

[Read checkpoint](lean-checkpoints-1.md#hadamard-automorphism-fourier-component).

## Hadamard automorphism permutation component

[Read checkpoint](lean-checkpoints-1.md#hadamard-automorphism-permutation-component).

## Hadamard quadratic field and class-order component

[Read checkpoint](lean-checkpoints-1.md#hadamard-quadratic-field-and-class-order-component).

## Hadamard cyclotomic norm obstruction

[Read checkpoint](lean-checkpoints-1.md#hadamard-cyclotomic-norm-obstruction).

## Complete Hadamard order-479 automorphism obstruction

[Read checkpoint](lean-checkpoints-1.md#complete-hadamard-order-479-automorphism-obstruction).

## Complete independent ideal-class norm obstruction

[Read checkpoint](lean-checkpoints-1.md#complete-independent-ideal-class-norm-obstruction).

## Complete quadratic integer model

[Read checkpoint](lean-checkpoints-1.md#complete-quadratic-integer-model).

## Frankl local certificate checkers — 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#frankl-local-certificate-checkers--19-november-2026).

## Frankl FC and small cyclic components — 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#frankl-fc-and-small-cyclic-components--19-november-2026).

## Frankl mask checker and exact domains — 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#frankl-mask-checker-and-exact-domains--19-november-2026).

## Complete fixed-border multiplier and orbit bounds

[Read checkpoint](lean-checkpoints-1.md#complete-fixed-border-multiplier-and-orbit-bounds).

## Frankl cyclic assembly and weight helpers — 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#frankl-cyclic-assembly-and-weight-helpers--19-november-2026).

## Written bounded-defect shore theorem

The [bounded-defect unique-matching theorem](../results/erdos-gyarfas-abelian-covers/BOUNDED-DEFECT-UNIQUE-SHORES.md) and bounded-matching-count corollary are separate written partials, not Lean-formalized or independently reviewed.

[Two-mark determinant condensation](../results/erdos-gyarfas-abelian-covers/TWO-MARK-PORT-FREE-CONDENSATION.md) gives a port-free conformal cycle of length divisible by four at both separate contacts. This is a written unranked partial, not an exact power-of-two theorem and not independently reviewed. The [two-chain extension](../results/erdos-gyarfas-abelian-covers/TWO-CHAIN-PORT-FREE-CONDENSATION.md) includes a length-three and length-five pair; the [conditional three-mark theorem](../results/erdos-gyarfas-abelian-covers/THREE-MARK-AFFINE-COMPLETION.md) forces a nonzero third sign interaction under its additional hypotheses.

The [two-mark allowed-component chain](../results/erdos-gyarfas-abelian-covers/UNMARKED-MATCHING-COMPONENT-CHAIN.md), [three-mark planar classification](../results/erdos-gyarfas-abelian-covers/THREE-MARK-PLANAR-COMPONENTS.md), [minimal tight shores](../results/erdos-gyarfas-abelian-covers/MINIMAL-UNMARKED-TIGHT-SHORES.md), and [odd runs](../results/erdos-gyarfas-abelian-covers/ODD-RUNS-IN-UNMARKED-COMPONENTS.md) are written, unranked structural partials. In particular the planar classification forces a 4-, 8-, or 16-cycle except for the two stated allowed components, and nontrivial nonplanar survivors need odd degree-two runs. No independent review, Lean formalization, priority claim, or general resolution.

## Complete sharp 95-vertex example and arbitrary-voltage normalization

[Read checkpoint](lean-checkpoints-1.md#complete-sharp-95-vertex-example-and-arbitrary-voltage-normalization).

## Fixed-border certificate transport

[Read checkpoint](lean-checkpoints-1.md#fixed-border-certificate-transport).

## Actual row normalization from compression shapes

[Read checkpoint](lean-checkpoints-1.md#actual-row-normalization-from-compression-shapes).

## Exact fixed character-window witness

[Read checkpoint](lean-checkpoints-1.md#exact-fixed-character-window-witness).

## Exact Motzkin evaluator and explicit rational intervals

[Read checkpoint](lean-checkpoints-1.md#exact-motzkin-evaluator-and-explicit-rational-intervals).

## Prime-257 minimum-pair-20 support certificate

[Read checkpoint](lean-checkpoints-1.md#prime-257-minimum-pair-20-support-certificate).

## Checked order-11 fiber component

[Read checkpoint](lean-checkpoints-1.md#checked-order-11-fiber-component).

## Written stretched-rail corridor theorem

The [bounded-skew rail result](../results/erdos-gyarfas-abelian-covers/STRETCHED-RAIL-STRIP-CYCLES.md) is a written unranked structural partial with a physical-witness replay; it is separate from the Lean-verified abelian-cover theorem.

Port and center proofs are written only.

The [marked-edge and six-defect restrictions](../results/erdos-gyarfas-abelian-covers/README.md#marked-edges-and-six-defect-blocks) have written proofs and finite checks only.

## Complete universal abelian-cover cycle theorem

[Read checkpoint](lean-checkpoints-1.md#complete-universal-abelian-cover-cycle-theorem).

The [cuts, conformal cycles and rail results](../results/erdos-gyarfas-abelian-covers/README.md#cuts-conformal-cycles-and-rails) are written partial results with finite checks only.

## Complete literal finite-border certificate

[Read checkpoint](lean-checkpoints-1.md#complete-literal-finite-border-certificate).

## Complete length-598 order-eleven obstruction

[Read checkpoint](lean-checkpoints-1.md#complete-length-598-order-eleven-obstruction).

## Complete two-difference Motzkin theorem

[Read checkpoint](lean-checkpoints-1.md#complete-two-difference-motzkin-theorem).

## Complete conditional fixed-border construction and fourteen patterns

[Read checkpoint](lean-checkpoints-1.md#complete-conditional-fixed-border-construction-and-fourteen-patterns).

## Checked length-1197 reduction to order 27

[Read checkpoint](lean-checkpoints-1.md#checked-length-1197-reduction-to-order-27).

### Exact receipts and registration

[Read checkpoint](lean-checkpoints-1.md#exact-receipts-and-registration).

## Complete Frankl high-girth frequency theorem

[Read checkpoint](lean-checkpoints-2.md#complete-frankl-high-girth-frequency-theorem).

## Complete Erdős 607 line-size asymptotic

[Read checkpoint](lean-checkpoints-2.md#complete-erdős-607-line-size-asymptotic).

## Actual Legendre-pair matrix and quotient transport

[Read checkpoint](lean-checkpoints-2.md#actual-legendre-pair-matrix-and-quotient-transport).

## Complete unrestricted two-speed insertion theorem

[Read checkpoint](lean-checkpoints-2.md#complete-unrestricted-two-speed-insertion-theorem).

## Six-speed spectrum: complete realization

[Read checkpoint](lean-checkpoints-2.md#six-speed-spectrum-complete-realization).

## Complete fixed-hyperplane theorem

[Read checkpoint](lean-checkpoints-2.md#complete-fixed-hyperplane-theorem).

## Conditional nine-through-thirteen speed norm reduction

[Read checkpoint](lean-checkpoints-2.md#conditional-nine-through-thirteen-speed-norm-reduction).

## Six-speed spectrum reduced fraction arithmetic

[Read checkpoint](lean-checkpoints-2.md#six-speed-spectrum-reduced-fraction-arithmetic).

### Six-speed sporadic values and denominator bounds

[Read checkpoint](lean-checkpoints-2.md#six-speed-sporadic-values-and-denominator-bounds).

### Seven- and eight-speed spectrum realizations and exact candidate bounds

[Read checkpoint](lean-checkpoints-2.md#seven--and-eight-speed-spectrum-realizations-and-exact-candidate-bounds).

## Five-runner lower-bound candidate

[Read checkpoint](lean-checkpoints-2.md#five-runner-lower-bound-candidate).

### Higher-speed triangle consequences under primitive classification

[Read checkpoint](lean-checkpoints-2.md#higher-speed-triangle-consequences-under-primitive-classification).

## Renault foundations and six-speed prime pilot, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#renault-foundations-and-six-speed-prime-pilot-19-november-2026).

## Critical seven-coordinate planes and large-norm family

[Read checkpoint](lean-checkpoints-2.md#critical-seven-coordinate-planes-and-large-norm-family).

### Accepted seven-speed low-gap input for the eight-coordinate argument

[Read checkpoint](lean-checkpoints-2.md#accepted-seven-speed-low-gap-input-for-the-eight-coordinate-argument).

### Accepted six-plane direction coverage and certificate chunk joins

[Read checkpoint](lean-checkpoints-2.md#accepted-six-plane-direction-coverage-and-certificate-chunk-joins).

### Six-speed norm geometry from an explicit plane gap

[Read checkpoint](lean-checkpoints-2.md#six-speed-norm-geometry-from-an-explicit-plane-gap).

## Product-plane integer speed bridge (2026-11-19)

[Read checkpoint](lean-checkpoints-2.md#product-plane-integer-speed-bridge-2026-11-19).

## Five-speed norm and prime avoidance, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#five-speed-norm-and-prime-avoidance-19-november-2026).

## Six-coordinate plane semantics (19 November 2026)

[Read checkpoint](lean-checkpoints-2.md#six-coordinate-plane-semantics-19-november-2026).

## Unconditional five-speed bound and primitive transport, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#unconditional-five-speed-bound-and-primitive-transport-19-november-2026).

## Six-speed finite-field prime-product reduction (2026-11-19)

[Read checkpoint](lean-checkpoints-2.md#six-speed-finite-field-prime-product-reduction-2026-11-19).

## Conditional gcd shift test (19 November 2026)

[Read checkpoint](lean-checkpoints-2.md#conditional-gcd-shift-test-19-november-2026).

### Six-speed first-cover support reduction: accepted component

[Read checkpoint](lean-checkpoints-2.md#six-speed-first-cover-support-reduction-accepted-component).

### Accepted six-plane membership-to-family bridge

[Read checkpoint](lean-checkpoints-2.md#accepted-six-plane-membership-to-family-bridge).

## Complete tight-five classification and independent finite lower bound (19 November 2026)

[Read checkpoint](lean-checkpoints-2.md#complete-tight-five-classification-and-independent-finite-lower-bound-19-november-2026).

## Modular support, unit orbits and literal binary lifts, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#modular-support-unit-orbits-and-literal-binary-lifts-19-november-2026).

## Seven-speed norm and reduced prime sets, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#seven-speed-norm-and-reduced-prime-sets-19-november-2026).

## Order-nine automorphism subgroups and orbits

[Read checkpoint](lean-checkpoints-2.md#order-nine-automorphism-subgroups-and-orbits).

## Initial cut pilot and prime-251 binary lifts, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#initial-cut-pilot-and-prime-251-binary-lifts-19-november-2026).

## Rational integer-point lattices and six-speed norm components

[Read checkpoint](lean-checkpoints-2.md#rational-integer-point-lattices-and-six-speed-norm-components).

## Prime filtering and proved runner classes, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#prime-filtering-and-proved-runner-classes-19-november-2026).

## Conditional two-parameter radius estimate

[Read checkpoint](lean-checkpoints-2.md#conditional-two-parameter-radius-estimate).

## Six-speed norm bounds with the four-speed input discharged

[Read checkpoint](lean-checkpoints-2.md#six-speed-norm-bounds-with-the-four-speed-input-discharged).

## Seven-coordinate implications with the five-speed input discharged

[Read checkpoint](lean-checkpoints-2.md#seven-coordinate-implications-with-the-five-speed-input-discharged).

## Four-input prime filtering, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#four-input-prime-filtering-19-november-2026).

## Li coefficient-sign counterexample

[Read checkpoint](lean-checkpoints-2.md#li-coefficient-sign-counterexample).

## Actual rational-lattice quotient index

[Read checkpoint](lean-checkpoints-2.md#actual-rational-lattice-quotient-index).

## Complete Wright log-concavity disproof

[Read checkpoint](lean-checkpoints-2.md#complete-wright-log-concavity-disproof).

## Fan–Tringali’s power-monoid length-set conjecture

[Read checkpoint](lean-checkpoints-2.md#fantringalis-power-monoid-length-set-conjecture).

## Hartke–Stolee–West–Yancey matching-excess conjecture

[Read checkpoint](lean-checkpoints-2.md#hartkestoleewestyancey-matching-excess-conjecture).

## Simultaneous Ulam decompositions in higher uniformity (partial result)

Not formalized. The [written proofs](../results/ulam-multiple-decompositions/) include the [one-fewer-input case](../results/ulam-multiple-decompositions/one-less.md) and use the [dense unavoidable hypergraph theorem](https://github.com/1337isnot1337/solved-conjectures/issues/1731) with [supplemental finite checks](../results/ulam-multiple-decompositions/sources.md). The [growing-gap theorem](../results/ulam-multiple-decompositions/band.md) and its [extension](../results/ulam-multiple-decompositions/half.md) have analytic proofs. The [two-fewer-input case](../results/ulam-multiple-decompositions/two.md) includes computer-assisted ordering lemmas for [five-sets](../results/ulam-multiple-decompositions/five.md) and [six-sets](../results/ulam-multiple-decompositions/six.md).

## Turán numbers of generalized stars (partial result)

[Read checkpoint](lean-checkpoints-4.md#turán-numbers-of-generalized-stars-partial-result).

## Bollobás–Eldridge–Catlin matched clusters (partial results)

The [triangle density stability theorem](../results/bec-matched-triangle-factors/TRIANGLE-STABILITY.md) has a written proof and a finite check of the first round. No independent review or Lean verification. The general packing conjecture remains open.

Not formalized. The [written packing results](../results/bec-matched-triangle-factors/), [audit](../results/bec-matched-triangle-factors/AUDIT.md), and [chronology](../results/bec-matched-triangle-factors/RESEARCH-CHRONOLOGY.md) cover the structured subcases. No independent review or Lean. Unrestricted BEC remains open. The [cap-ratio-free moderate-population supplement](../results/bec-matched-triangle-factors/HALF-CAP-UNBALANCED-MODERATE.md) is written only. The [balanced source-row theorem](../results/bec-matched-triangle-factors/BALANCED-SOURCE-ROWS.md) is also written only. The [blue-buffer extension](../results/bec-matched-triangle-factors/UNIFORM-RED-RESERVE.md) has the same written-only status. The [mixed-interior buffer criterion](../results/bec-matched-triangle-factors/MIXED-BUFFER-INTERIORS.md) is also written only. The [asymmetric quota, mean-deficit and carrier extensions](../results/bec-matched-triangle-factors/#exact-asymmetric-mean-deficit-and-carrier-extensions) are written only; no independent review. The [fractional-interface all-counts theorem](../results/bec-matched-triangle-factors/FRACTIONAL-INTERFACE-ALL-COUNTS.md) is written, with no independent review. [Balanced red block palettes](../results/bec-matched-triangle-factors/BALANCED-BLOCK-PALETTES.md) is a written partial theorem only. [Residue-free red block palettes](../results/bec-matched-triangle-factors/RESIDUE-FREE-BLOCK-PALETTES.md) is a written partial theorem only. [Perturbed blue parts and balanced donors](../results/bec-matched-triangle-factors/PERTURBED-BLUE-BALANCED-DONORS.md) is a written partial theorem only. [Paired blue perturbations against arbitrary red](../results/bec-matched-triangle-factors/PAIRED-BLUE-PERTURBATIONS.md) is a written partial theorem only. The [filler pruning proofs](../results/bec-matched-triangle-factors/PREBOOKED-LAYOUT-PRUNING.md) extend the booked-clique model, with no change to verification status.

The [compatible-pair estimate](../results/bec-matched-triangle-factors/COMPATIBLE-PAIR-OVERLAP-RESERVE.md) has a written proof only.

The [hard placement-list supplement](../results/bec-matched-triangle-factors/CYCLE-LIST-COMPLEXITY.md) is directly audited in writing, without Lean or independent review. The [sharp local repair theorem](../results/bec-matched-triangle-factors/DENSE-FACTOR-SHARP-REPAIR.md) has the same verification status. So does the [higher-degree extension](../results/bec-matched-triangle-factors/DEGREE-LOAD-REPAIR.md).

[The red-side and interface supplements](../results/bec-matched-triangle-factors/#red-side-criteria-and-arbitrary-blue-interfaces) and [linear colour pools](../results/bec-matched-triangle-factors/COLOUR-POOLS.md) likewise have no Lean formalization or independent review. [The exceptional-red, weighted-layout, zero-slack, linked-piece, heavy-tree, quotient-gain, flexible-transition, quotient-completion, affine-path, palette-feasibility, cactus-completion, forest, coset-block and forest-resampling supplements](../results/bec-matched-triangle-factors/AUDIT.md) are written self-audits only, without independent review or Lean.

## Behzad–Vizing Total Colouring Conjecture (partial)

[Read checkpoint](lean-checkpoints-4.md#behzadvizing-total-colouring-conjecture-partial).

## Behzad–Vizing reserved edge palette supplement

[Read the full verification receipt](lean-status-companion-receipts.md#receipt-2).

## Behzad–Vizing reserved edge palette supplement

[Read the full verification receipt](lean-status-companion-receipts.md#receipt-3).

## Behzad–Vizing permuted palette supplement

[Read the full verification receipt](lean-status-companion-receipts.md#receipt-4).

## Behzad–Vizing typed clique crossing supplement

[Read the full verification receipt](lean-status-companion-receipts.md#receipt-5).

## Behzad–Vizing root-edge clique attachment supplement

[Read the full verification receipt](lean-status-companion-receipts.md#receipt-6).

## Behzad–Vizing saturated core port and omission supplement

[Read the full verification receipt](lean-status-companion-receipts.md#receipt-7).

## Behzad–Vizing clique-hole crossing supplement

[Read the full verification receipt](lean-status-companion-receipts.md#receipt-8).

## Behzad–Vizing logarithmic two-sided Hall supplement

[Read checkpoint](lean-checkpoints-4.md#behzadvizing-logarithmic-two-sided-hall-supplement).

## Holroyd–Talbot trace limits and signed lifts

The [near-extremal obstruction](../results/holroyd-talbot/NEAR-EXTREMAL-TRACE-OBSTRUCTION.md) and [recognition theorem](../results/holroyd-talbot/TRACE-RECOGNITION.md) are written only. The [signed-lift equality theorem](../results/holroyd-talbot/SIGNED-LIFT-RIGIDITY.md) classifies maximizers when the unsigned base is EKR. No Lean or independent mathematical review.
