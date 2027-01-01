# Lean verification checkpoints, part 4

[Lean verification status and checkpoint index](lean-status.md)

## Erdős–Szekeres on the least binomial gcd

The [exceptional-set, digit and divisor theorems](../results/erdos-700-binomial-gcd/) are written partial results with a [proof audit](../results/erdos-700-binomial-gcd/audit.md). There is no Lean formalization.

## Transversals of maximum independent sets

The [partial results](../results/bollobas-erdos-tuza-maximum-sets/) have written proofs and finite checks for the [construction](../results/bollobas-erdos-tuza-maximum-sets/network-review.md) and [degree threshold](../results/bollobas-erdos-tuza-maximum-sets/regular-review.md). There is no Lean formalization or independent review.

## Written results from the November 26 group

The original group includes written results on finite designs, independence ratios, convex subsets, blocking sets, odd cycles, hypergraph colorings, Steiner sails, projective rigidity and normed spaces. See the [partial-results catalogue](../CONTENTS.md#partial-results-on-open-problems) for the remaining cases and the [verification record](verification.md#written-results-from-the-november-26-group) for finite checks. The [independence-ratio problem](../results/erdos-hajnal-szemeredi-independence/) now has a written relative independence proof. The [45-color construction](../results/multicolor-steiner-sail/mixed-fields.md) and the [five-vertex theorem](../results/gyarfas-nearly-bipartite/) also have written proofs without Lean verification. The [45-color sail constructions and matching bounds](../results/multicolor-steiner-sail/) have written proofs and four finite cross-checks with no Lean formalization. The [Erdős–Hammer lower bound](../results/erdos-hammer-838/LOWER.md) and the [cluster theorem](../results/erdos-hammer-838/CLUSTERS.md) also have written proofs and finite checks only.

The [Erdős–Purdy supplement](../results/erdos-block-size-multiplicity/polynomial-layers.md) on polynomial families, including the [dense-set extension](../results/erdos-block-size-multiplicity/quadratic-subsets.md), also has a written proof and no formalization.

## Turán numbers of generalized stars (partial result)

Not formalized. The [proofs](../results/generalized-stars/) include [ordering checks](../results/generalized-stars/sources.md) in four and five.

## Behzad–Vizing Total Colouring Conjecture (partial)

The [odd-cycle matching certificate](../results/behzad-vizing-total-coloring/PROOF.md) originally had a written self-audit only. The [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/behzad-vizing-total-coloring/FORMALIZATION.md) proves the ordinary total colouring theorem by a different argument. The rank criterion remains outside Lean. No independent mathematical review or priority is claimed.

## Behzad–Vizing logarithmic two-sided Hall supplement

Not formalized. The [audit and immutable research receipt](../results/behzad-vizing-total-coloring/AUDIT.md#logarithmic-two-sided-hall) retain the full checkpoint.

## Erdős–Szekeres convex polygon conjecture: ordered cluster profiles

[Proof and audit](../results/erdos-szekeres-ordered-cluster-profiles/PROOF.md). No independent review. The gluing formulas are [proved in Lean](../results/erdos-szekeres-ordered-cluster-profiles/FORMALIZATION.md). Restricted cluster result only.

[Recursive sharp joint profile](../results/erdos-szekeres-ordered-cluster-profiles/RECURSIVE-SHARP-JOINT-PROFILE.md). No Lean formalization or independent review.

[Quota bounds and equality](../results/erdos-szekeres-ordered-cluster-profiles/QUOTA-RIGIDITY.md). Sharp total and maximizing block profiles for supported convex quotients with minimum outward-chain sizes. Direct written audit only; no independent review or formal verification.

[Arbitrary slopes and weighted obstructions](../results/erdos-szekeres-ordered-cluster-profiles/SLOPE-AUDIT.md) have an internal review. The finite checks illustrate a geometric example and paired inequalities. No Lean verification.

## Lovász’s Hamiltonian path conjecture: alternating endpoint lifts

The [written proof and audit](../results/lovasz-alternating-endpoint-lifts/PROOF.md) had no independent review. The [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/lovasz-alternating-endpoint-lifts/FORMALIZATION.md) checks the restricted transfer results and cyclic criterion. The general conjecture remains open. The following supplements remain outside this formalization. The [voltage interface criterion](../results/lovasz-alternating-endpoint-lifts/VOLTAGE-INTERFACE-CAPACITY.md) gives the exact slot budget for merging a fixed abelian quotient-cycle lift by stock switches. The [two-stage lift](../results/lovasz-alternating-endpoint-lifts/TWO-STAGE-LIFT.md) uses repeated interfaces to repair zero voltage after passing to the subgroup of shared directions. The [odd-controller obstruction](../results/lovasz-alternating-endpoint-lifts/ODD-CONTROLLER-OBSTRUCTION.md) gives infinite Hamiltonian vertex-transitive families where the all-spoke path or monotone stock-switch method fails. The [one-cut phase criterion](../results/lovasz-alternating-endpoint-lifts/ONE-CUT-PHASE-PATH.md) supplies a separate path strategy and characterizes exactly when it can use a fixed stock 2-factor. The [large neighbor orbit theorem](../results/lovasz-alternating-endpoint-lifts/LARGE-SUBORBITS.md) is a written proof with an [author audit](../results/lovasz-alternating-endpoint-lifts/SUBORBIT-AUDIT.md). A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2496#issuecomment-7718640068) reviewed the argument on 15 December 2026. The large neighbor orbit theorem has had no external refereeing or Lean verification.

## Aharoni–Berger conjecture: two-pattern cycle blocks

[Written proof and audit](../results/aharoni-berger-cycle-blocks/PROOF.md). No Lean formalization or independent mathematical review. This is a restricted theorem on an open conjecture. The [one-hole theorem](../results/aharoni-berger-cycle-blocks/ONE-HOLE-PATTERNS.md) allows a missing edge in each offered alternating pattern. The [cactus-pivot theorem](../results/aharoni-berger-cycle-blocks/CACTUS-PIVOT-BUDGETS.md) handles arbitrary cycle slices under explicit loss budgets, and the [feedback-edge certificate](../results/aharoni-berger-cycle-blocks/FEEDBACK-THREAT-MATCHINGS.md) applies to general supports but fails on a positive dense family. [Certificate recognition](../results/aharoni-berger-cycle-blocks/PIVOT-RECOGNITION.md) is NP-complete on disjoint 6-cycles and reduces to 2-SAT on disjoint 4-cycles. The [modular Hall reduction](../results/aharoni-berger-cycle-blocks/MODULAR-NEAR-PERFECT.md) assembles verified near-perfect local packings across arbitrarily many cycle blocks.

## Rota’s basis conjecture (flag-block transfer)

[Written proof](../results/rota-flag-block-tilings/PROOF.md), no independent review. The prescribed-block criterion and the flag transfer are [proved in Lean](../results/rota-flag-block-tilings/FORMALIZATION.md). This is a restricted transfer, not a resolution. [Irregular block factors](../results/rota-flag-block-tilings/IRREGULAR-BLOCKS.md) remove rank divisibility in the stated local setting, and [multiplicity transfer](../results/rota-flag-block-tilings/MULTIPLICITY-TRANSFER.md) combines exact local repeated-copy arrangements. The [last-row cofactor transfer](../results/rota-flag-block-tilings/UNRESTRICTED-LAST-ROW.md) and the [matroid witness transfer](../results/rota-flag-block-tilings/MATROID-WITNESSES.md) cover noncoset schedules with stated local completion data. [Grade switches](../results/rota-flag-block-tilings/GRADE-SWITCH-CYCLES.md), the [two-row cycle coefficient](../results/rota-flag-block-tilings/TWO-LATE-CYCLE-COEFFICIENT.md), the [one-sided sign formula](../results/rota-flag-block-tilings/ONE-SIDED-SIGNED-COEFFICIENT.md), and [paired-factor tests](../results/rota-flag-block-tilings/PAIRED-FACTOR-SIGNS.md) characterize aspects of the frozen alternating certificate. The [small-cut formula](../results/rota-flag-block-tilings/SIGNED-SMALL-CUTS.md) gives odd-shore cancellation, exact two-edge splicing, and connected nonzero masks at the stated already-known block-sum ranks.

The [supplement](../results/rota-flag-block-tilings/REPAIR-AUDIT.md) gives a quantitative repetition threshold for arbitrary matroids and two-row completion results with a prescribed prefix. It has an internal written review and finite checks. No Lean verification.

## 1/3–2/3 conjecture (method theorem)

[Written proof and audit](../results/one-third-two-thirds/PROOF.md); no Lean formalization or independent review, including the written [rank-one](../results/one-third-two-thirds/RANK-ONE-BOUNDARY.md) and [one-sided limit](../results/one-third-two-thirds/ONE-SIDED-LIMIT.md) follow-ups. The [chain-star theorem](../results/one-third-two-thirds/CHAIN-STAR-SEAM.md) is likewise written only, as are the [golden partition](../results/one-third-two-thirds/GOLDEN-CHAIN-STAR.md) and [seam chain](../results/one-third-two-thirds/SEAM-CHAINS.md) refinements and the [two-chain transfer](../results/one-third-two-thirds/TWO-CHAIN-INTERFACE.md), [interface associations](../results/one-third-two-thirds/INTERFACE-FKG.md), and [crossing obstruction](../results/one-third-two-thirds/CROSSING-OBSTRUCTION.md). The conjecture remains open. The [interface threshold criteria](../results/one-third-two-thirds/INTERFACE-THRESHOLD-GOLD.md) are also written only. The [survival-weighted sweep](../results/one-third-two-thirds/SURVIVAL-WEIGHTED-SWEEP.md) bounds late jumps, the [exact reinsertion count](../results/one-third-two-thirds/INTERFACE-EXACT-JUMP.md) gives a two-sided test, and [survival log-concavity](../results/one-third-two-thirds/SURVIVAL-LOG-CONCAVITY.md) constrains realizable weights. A [rank sweep](../results/one-third-two-thirds/INTERFACE-RANK-SWEEP.md) bounds the pooled no-crossing tail.

## Szymanski endpoint-switch certificate (method boundary)

[Written proof and audit](../results/szymanski-almost-all/ENDPOINT-SWITCH.md); no Lean formalization. The [residual rematching theorem](../results/szymanski-almost-all/RESIDUAL-REMATCHING.md) is also written only, as is its [exchange-distance follow-up](../results/szymanski-almost-all/EXCHANGE-DISTORTION.md). The [antipodal repair construction and obstruction](../results/szymanski-almost-all/ANTIPODAL-REPAIR.md) also have no Lean formalization. The [four-start result](../results/szymanski-almost-all/FOUR-START.md) uses a written lift and exact finite certificates; it is not formalized. The [repetition-coset extension](../results/szymanski-almost-all/REPETITION-COSETS.md) is a written result only. Unrestricted routing remains open.

## Tutte 3-flow terminal pairing (partial theorem)

The [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tutte-three-flow/FORMALIZATION.md) checks the common-pairing theorem, residual cut criterion, load-two forest lemma and girth bound from the [written proof and audit](../results/tutte-three-flow/PROOF.md). The forest-incidence transfer between components and [fixed-routing hardness](../results/tutte-three-flow/ALIGNED-COMPLETION-HARDNESS.md) remain written results only. The unrestricted conjecture remains open. The [one-sided saturation theorem](../results/vizing-representative-projections/ONE-SIDED-SATURATION.md) gives a separate weighted bound and attains factor one when just one factor has fibers at least as large as the other factor’s domination number. The [neighborhood-block theorem](../results/vizing-representative-projections/NEIGHBORHOOD-BLOCK-PACKING.md) gives exact factor-one cases via envelope packing, including twofold expansions against unbounded families of toroidal partners. The [multifactor transfer and rook-graph boundary](../results/vizing-representative-projections/MULTIFACTOR-AND-ROOK-BOUNDARY.md) extend representative projections and delimit the fixed-width block certificate.

## Berge–Fulkerson parity-switch forests (partial theorem)

The [forest criterion](../results/berge-fulkerson/PROOF.md) now has a [Lean proof](../results/berge-fulkerson/FORMALIZATION.md). The original conjecture remains open. [Port matching](../results/berge-fulkerson/PORT-MATCHING.md) handles alternative rectangles.

[Universal boundary replacement](../results/berge-fulkerson/UNIVERSAL-BOUNDARY.md). An eight-vertex four-port network gives exact parity-preserving cubic replacements at arbitrary arity. Direct written audit only; no independent review or formal verification.

The [prescribed-pair theorem](../results/berge-fulkerson/PRESCRIBED-PAIR.md) has an [internal written review](../results/berge-fulkerson/PRESCRIBED-PAIR-AUDIT.md) and no Lean formalization. Unrestricted covers exist by construction on its output graphs.

## Caccetta–Häggkvist deficient-vertex equality (partial theorem)

[Written proof and audit](../results/caccetta-haggkvist/PROOF.md). The [headline theorem and its extension](../results/caccetta-haggkvist/FORMALIZATION.md) are formalized in Lean, with Seymour’s second-neighbourhood theorem as an explicit hypothesis, as in the written proof. The supplements remain written. The original conjecture remains open.

[Abelian cyclic layers](../results/caccetta-haggkvist/ABELIAN-CYCLIC-LAYERS.md). No Lean formalization or independent mathematical review.

[Nonabelian layers and equality cases](../results/caccetta-haggkvist/NONABELIAN-LAYERS-AND-EQUALITY.md). No Lean formalization or independent review.

The [in-neighborhood criterion](../results/caccetta-haggkvist/deficient-in-neighborhoods.md) and [conditional cyclic descent](../results/caccetta-haggkvist/cyclic-support-descent.md) have an [internal written review and finite checks](../results/caccetta-haggkvist/INCOMING-AUDIT.md). No Lean formalization.

## Written bounded-defect shore theorem

The [bounded-defect unique-matching theorem](../results/erdos-gyarfas-abelian-covers/BOUNDED-DEFECT-UNIQUE-SHORES.md) and bounded-matching-count corollary are separate written partials, not Lean-formalized or independently reviewed.

[Two-mark determinant condensation](../results/erdos-gyarfas-abelian-covers/TWO-MARK-PORT-FREE-CONDENSATION.md) gives a port-free conformal cycle of length divisible by four at both separate contacts. This is a written unranked partial, not an exact power-of-two theorem and not independently reviewed. The [two-chain extension](../results/erdos-gyarfas-abelian-covers/TWO-CHAIN-PORT-FREE-CONDENSATION.md) includes a length-three and length-five pair; the [conditional three-mark theorem](../results/erdos-gyarfas-abelian-covers/THREE-MARK-AFFINE-COMPLETION.md) forces a nonzero third sign interaction under its additional hypotheses.

The [two-mark allowed-component chain](../results/erdos-gyarfas-abelian-covers/UNMARKED-MATCHING-COMPONENT-CHAIN.md), [three-mark planar classification](../results/erdos-gyarfas-abelian-covers/THREE-MARK-PLANAR-COMPONENTS.md), [minimal tight shores](../results/erdos-gyarfas-abelian-covers/MINIMAL-UNMARKED-TIGHT-SHORES.md), and [odd runs](../results/erdos-gyarfas-abelian-covers/ODD-RUNS-IN-UNMARKED-COMPONENTS.md) are written, unranked structural partials. In particular the planar classification forces a 4-, 8-, or 16-cycle except for the two stated allowed components, and nontrivial nonplanar survivors need odd degree-two runs. No independent review, Lean formalization, priority claim, or general resolution.

## Bollobás–Eldridge–Catlin matched clusters (partial results)

The [triangle density stability theorem](../results/bec-matched-triangle-factors/TRIANGLE-STABILITY.md) has a written proof and a finite check of the first round. No independent review or Lean verification. The general packing conjecture remains open.

Not formalized. The [written packing results](../results/bec-matched-triangle-factors/), [audit](../results/bec-matched-triangle-factors/AUDIT.md), and [chronology](../results/bec-matched-triangle-factors/RESEARCH-CHRONOLOGY.md) cover the structured subcases. No independent review or Lean. Unrestricted BEC remains open. The [cap-ratio-free moderate-population supplement](../results/bec-matched-triangle-factors/HALF-CAP-UNBALANCED-MODERATE.md) is written only. The [balanced source-row theorem](../results/bec-matched-triangle-factors/BALANCED-SOURCE-ROWS.md) is also written only. The [blue-buffer extension](../results/bec-matched-triangle-factors/UNIFORM-RED-RESERVE.md) has the same written-only status. The [mixed-interior buffer criterion](../results/bec-matched-triangle-factors/MIXED-BUFFER-INTERIORS.md) is also written only. The [asymmetric quota, mean-deficit and carrier extensions](../results/bec-matched-triangle-factors/#exact-asymmetric-mean-deficit-and-carrier-extensions) are written only; no independent review. The [fractional-interface all-counts theorem](../results/bec-matched-triangle-factors/FRACTIONAL-INTERFACE-ALL-COUNTS.md) is written, with no independent review. [Balanced red block palettes](../results/bec-matched-triangle-factors/BALANCED-BLOCK-PALETTES.md) is a written partial theorem only. [Residue-free red block palettes](../results/bec-matched-triangle-factors/RESIDUE-FREE-BLOCK-PALETTES.md) is a written partial theorem only. [Perturbed blue parts and balanced donors](../results/bec-matched-triangle-factors/PERTURBED-BLUE-BALANCED-DONORS.md) is a written partial theorem only. [Paired blue perturbations against arbitrary red](../results/bec-matched-triangle-factors/PAIRED-BLUE-PERTURBATIONS.md) is a written partial theorem only. The [filler pruning proofs](../results/bec-matched-triangle-factors/PREBOOKED-LAYOUT-PRUNING.md) extend the booked-clique model, with no change to verification status.

The [compatible-pair estimate](../results/bec-matched-triangle-factors/COMPATIBLE-PAIR-OVERLAP-RESERVE.md) has a written proof only.

The [hard placement-list supplement](../results/bec-matched-triangle-factors/CYCLE-LIST-COMPLEXITY.md) is directly audited in writing, without Lean or independent review. The [sharp local repair theorem](../results/bec-matched-triangle-factors/DENSE-FACTOR-SHARP-REPAIR.md) has the same verification status. So does the [higher-degree extension](../results/bec-matched-triangle-factors/DEGREE-LOAD-REPAIR.md).

[The red-side and interface supplements](../results/bec-matched-triangle-factors/#red-side-criteria-and-arbitrary-blue-interfaces) and [linear colour pools](../results/bec-matched-triangle-factors/COLOUR-POOLS.md) likewise have no Lean formalization or independent review. [The exceptional-red, weighted-layout, zero-slack, linked-piece, heavy-tree, quotient-gain, flexible-transition, quotient-completion, affine-path, palette-feasibility, cactus-completion, forest, coset-block and forest-resampling supplements](../results/bec-matched-triangle-factors/AUDIT.md) are written self-audits only, without independent review or Lean.
