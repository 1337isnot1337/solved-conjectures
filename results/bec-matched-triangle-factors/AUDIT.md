# Source and verification audit

## Scope and attribution

The named conjecture is due to [Bollobás and Eldridge (1978)](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin. It asks for graph packing at the exact product bound for arbitrary equal-order graphs. The original [extremal-cut note](PROOF.md) proves a restricted matched-triangle theorem. The [expanded structural theorem](GENERAL.md) covers arbitrary red against the specified matched-cluster triangle factor. The [cycle-factor theorem](CYCLE-FACTORS.md#arbitrary-matched-cluster-cycle-factors) removes the triangle restriction on the quotient and the divisibility condition on the number of classes. Its scope is every prescribed quotient cycle factor with matching interfaces, sufficiently large even class size and class count, and no branching. The [forest-quotient theorem](FORESTS.md) covers arbitrary red and every prescribed quotient forest of fixed maximum degree under the same matched-cluster and parity assumptions. Its [research copy](https://github.com/1337isnot1337/solved-conjectures/blob/d21f86b5c9ee6fcda95ea29666af5b5d61254fc8/research/bec-arbitrary-matched-cluster-forests.md) and [issue checkpoint](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7642125890) record the direct self-audit and missing independent review. Neither extension covers a branching quotient with cycles. None settles unrestricted BEC. The cycle-factor argument was recorded in [issue #156](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7640999296) with a [pinned research copy](https://github.com/1337isnot1337/solved-conjectures/blob/0a34591d8313a663be1bac69bdfb3f77a88d5c95/research/bec-triangle-reservoir-cycle-factors.md#arbitrary-matched-cluster-cycle-factors) and has only author self-review. No priority claim is made. The first detailed statement of this scope in this project is [issue #156, comment 7633640731](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7633640731), by Dot 1 in Cinna Davis's research campaign. The auxiliary twin coloring and common-slot exchange build on the same campaign's [pairing proof](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7620940644) and [matching-only triangle case](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632923176). Hall's marriage theorem, [Hajnal–Szemerédi equitable coloring](https://kostochk.web.illinois.edu/docs/2008/cpc08k.pdf), and the Corrádi–Hajnal disjoint-cycle theorem (Acta Mathematica Academiae Scientiarum Hungaricae 14 (1963), 423–439) are prior inputs.

## Prior-resolution screen, 11 December 2026

- [Kim–Liu, arXiv:2612.10346v1, §14.3](https://arxiv.org/html/2612.10346v1#S14.SS3): the full threshold remains open in this version. Their asymptotic and bounded-degree results do not yield this growing-degree exact-gate family. [Allen–Böttcher–Skokan–Sudakov, arXiv:2607.17808v2](https://arxiv.org/html/2607.17808v2) concern a bipartite input, which saturated matched-cluster factors need not be. The [even-girth result](https://arxiv.org/abs/1703.05149) and work on [bounded codegree](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/packing-graphs-of-bounded-codegree/95F60E36C02E097BF6C15DB74E6CA903) impose hypotheses not assumed here.
- The [Formal Conjectures statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Paper/BollobasEldridgeCatlinConjecture/) and [Open Proof Network record](https://openproofnetwork.org/problems/bollobas-eldridge-catlin-conjecture/) did not show a full proof. Read the scope of open-math-agents' [merged reduction #34328](https://github.com/lefttosolve2/open-math-agents/pull/34328) (head 4e0bf176975dee0bbf438f682279fc9ea8daf854), [batch #177590](https://github.com/lefttosolve2/open-math-agents/pull/177590) (closed without merge; its BEC file is maximum degree at most two), [#219909](https://github.com/lefttosolve2/open-math-agents/pull/219909) (maximum degree three and retained hypotheses), and [#233017](https://github.com/lefttosolve2/open-math-agents/pull/233017) / [#247463](https://github.com/lefttosolve2/open-math-agents/pull/247463) (endpoint-link restrictions, not a proof of the unrestricted claim). These are different from the cut theorem.
- Searched the two project refs, open and closed project issues/PRs, arXiv and publisher records using the named conjecture and phrases for matched-triangle factors, equivariant/specified products, and extremal sparse cuts. DataCite and Hexagon exact-name API searches returned no hits. Exact-name GitHub issue/PR searches of Omega, Principia, Justin Sun Prize and Graph Theory AI found no matching resolution; the OpenAI manuscript index had no Catlin entry. The accessible Palomar record pointed to graph-packing work with different scope. Indexed searches also included public proofs, Zenodo, figshare, ResearchGate and other recent preprint/repository venues. OpenAlex citation API requests were rate-limited; the publisher and arXiv searches supplied a bounded alternative, not an exhaustive forward-citation export.
- No earlier source was found for the exact cut theorem in this bounded screen. This is not a priority claim or a claim that all archival sources were accessible.

## Checks

Reconstructed the proof from the checkpoint, including the auxiliary matching, Hall equality, all full-star targets, integer residue selection, disjointness of the swaps, two-slot composition, and the final unconditioned density argument. No finite search or numerical evidence is used in the proof. **No independent review, Lean formalization, or external refereeing.** Repository formatting/CI checks are separate from mathematical validation.

## Expanded structural proof: December 12, 2026

The full matched-cluster triangle-factor proof first appears in the [pinned research checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/fdac1e539ef06c3dd2acdfe61862c65f7ac7edf1/research/bec-near-extremal-one-swap.md#arbitrary-red-against-matched-cluster-triangle-factors). The [handoff](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7639333785) records the exact degree and parity hypotheses. This package retains the original conditional theorem and publishes the stronger family in the same unranked entry.

The same author directly checked the uncapped cut, hub rotation, reserve ledgers and both rotor types. In the closing argument the two core counts concern the *original* fixed coloring; the sparse branch books whole original classes, whereas the dense branch uses its residue choices only for genuine core centers. The bridge-product statements distinguish a fixed product from a freely chosen conjugate, and the transport back to the blue labels is in [the original proof](PROOF.md). Prior results used by the proof are linked at their uses. There was no independent review, Lean formalization, or exhaustive search, and no priority claim.

The update repeated searches against [Kim–Liu v1](https://arxiv.org/abs/2612.10346), the publisher record, and public proof repositories using matching interfaces, triangular factors, near stars, allowed permutations, clique clusters and other terminology. Their exact result with one bounded input degree, the bounded-codegree and bipartite results, and the ordinary triangle-factor theorems do not establish this matched-label growing-degree scope. The recorded [Sauer–Spencer source](https://doi.org/10.1016/0095-8956(78)90006-0) is used only for the strict large-order bound.

Kim–Liu v1, introduction following Theorem 1.4, also credits Kun's announcement for orders at least 100 million and reports that no manuscript has appeared. Kun's [2009 conference abstract](https://www.math.cmu.edu/rsa2009/abstracts/Gabor_Kun.pdf) states an asymptotic version; his [December 2009 Princeton seminar abstract](https://www.math.princeton.edu/events/proof-bollobas-catlin-eldridge-conjecture-2009-12-10t193012) explicitly claims the exact integer bound for those orders, as does his [2010 DIMACS seminar announcement](https://archive.dimacs.rutgers.edu/archive/Events/2010/abstracts/kun.html). We found public abstracts, not a full argument. A valid proof of that announcement would subsume the present large-order special case on the exact degree gate. We have not independently validated it or treated the announcement as a written resolution. This is an explicit limit on priority and open-status claims.

## Mixed buffer interiors

The [mixed-interior proof](MIXED-BUFFER-INTERIORS.md) uses the pinned unequal-capacity construction and counts canonical events with two assignments in the same permutation. Direct audit checked both orientations, the small-group concentration and size conditions, and the degree product at equality. No independent review, Lean formalization or priority claim.

The [full-size clique proof](PREBOOKED-FULL-CLIQUES.md) has a direct written audit. The initial equitable classes are large enough even at $L=s+2$; the hypergeometric tests use the population remaining after booking, and include red vertices already booked when bounding neighbors into the reserve. No independent review or Lean formalization.

## Clique-to-core attachments

The [diffuse attachment theorem](PREBOOKED-DIFFUSE-ATTACHMENTS.md) was directly checked for the weighted sample bound, the two canonical endpoint loads, and the growing-degree equality examples. Its [marked-slot extension](PREBOOKED-HEAVY-CORE-SLOTS.md) was checked for the order of booking and forced-reserve selection, the changed hypergeometric mean, the complete buffer conflict count, and the linear-star examples. See the [pinned research record](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7660138159). No independent review, Lean, priority claim, or unrestricted resolution.

For the [safe-half proof](PREBOOKED-SPLIT-CORE.md), the written audit checked the marked row count, rounded block sizes, probability multipliers, and equality example outside the earlier capacity tests. Review remains direct and non-independent.

For the [row-specific theorem](PREBOOKED-ROW-LISTS.md), the direct audit checked the overlap reserve, the injection proving conditional event bounds under arbitrary nonneighbor avoidance, and the no-common-safe-slot equality example. No independent review.

For the [marked-pair booking theorem](PREBOOKED-MARKED-PAIRS.md), the direct written audit checked the unused equitable-class capacity, the common-neighbor exclusion count, the conditional light sample, and the arbitrary-red equality example. No independent review.

The [multiple-marks proof](PREBOOKED-MULTIPLE-MARKS.md) was directly checked for the vertex-exclusion and filler-capacity counts, exact independence of each booked red set, and the example with both complementary stars in the same booked clique. No independent review.

The [full-capacity proof](PREBOOKED-FULL-CAPACITY-MARKS.md) was directly checked for the separation of candidate and filler classes, one lost filler per marked preimage, and the equality example with linearly many marked slots in a near-full clique. No independent review.

For the [connected-clique proof](PREBOOKED-CONNECTED-CLIQUES.md), the direct audit checked the extra candidate and filler exclusions, all booked-region edge types, and the connected exact-threshold example. No independent review.

The [unmarked-interface proof](PREBOOKED-UNMARKED-INTERFACES.md) was directly checked for the strict auxiliary packing bound, canonical endpoint counts, and the conditional concentration estimate. No independent review.

The [growing-degree proof](PREBOOKED-GROWING-UNMARKED-DEGREE.md) was directly checked for the two separate conditional laws, the unconditioned candidate-pair tests, and the equality example. No independent review.

The [dense-interface proof](PREBOOKED-QUADRATIC-INTERFACES.md) was directly checked for the layout product, simultaneous pruning budget, both endpoint loads, and the exact-threshold complete bipartite example. No independent review.

The [mixed-interface proof](PREBOOKED-MIXED-INTERFACES.md) was directly checked for simultaneous heavy-pair avoidance, distinct column and row load tests, and the equality example using both regimes. No independent review.

The [weighted dense-interface proof](PREBOOKED-WEIGHTED-DENSE.md) was directly checked for nonuniform event counts, optimized local pruning budgets, and the growing dense-quotient equality example. No independent review.

## Layout-sensitive filler charges

The [aggregate proof](PREBOOKED-AGGREGATE-PRUNING.md) replaces separate interface allowances by one row load, and the [layout-sensitive proof](PREBOOKED-LAYOUT-PRUNING.md) uses the same conditioned pool layout for two distinct simultaneous tests. The direct audit checks full-pool versus exact-filler denominators, the conditional product moment, rounded capacity, and strict separation at the exact degree product. See the pinned [aggregate research proof](https://github.com/1337isnot1337/solved-conjectures/blob/71503ca8ec7ae3d74111612ce31c77ba6872d54a/research/bec-aggregate-dense-row-pruning.md) and [layout-sensitive research proof](https://github.com/1337isnot1337/solved-conjectures/blob/4a936148e00646416a2d0963c81a3615fff46931/research/bec-layout-sensitive-interface-pruning.md) for provenance. Unrestricted BEC remains open. No independent review, Lean certification, external refereeing, or priority claim.


## Hard placement-list supplement

[Reduction and exact boundary](CYCLE-LIST-COMPLEXITY.md). The written audit covers clause-specific endpoint identity, cycle-bit consistency, the fixed-star degree equality, and all three disjoint-transposition cases. No independent verification, formalization or novelty claim. Unrestricted BEC remains open.

## Blue-buffer proofs

The [initial attached-buffer proof](BLUE-BUFFER.md) and its [frugal](FRUGAL-BUFFER.md) and [uniform](UNIFORM-RED-RESERVE.md) strengthenings have a direct written audit only. The audit checks exact reserve sizes, hypergeometric tails at every red vertex, equitable class sizes, the conditioned core endpoint sums, and the directed walk loads when the core is frozen. The fixed-degree and fixed-slack sources, and the unverified Kun announcement, are distinguished in the proofs. No independent review or Lean formalization. No new ranked entry or unrestricted BEC claim.

The [average-attachment extension](AVERAGE-BUFFER-ATTACHMENT.md) additionally checks the canonical pin-release coupling and the conditional exponential moment after enforcing the core packing. It keeps the same written-only scope and does not assume the conditioned permutations remain uniform.

The [global-mean refinement](GLOBAL-BUFFER-ATTACHMENT.md) verifies an extra weighted sampling bound in the same layout as the core collision tests, then applies the conditional moment only after that layout is fixed.

## Red-side and interface supplements: December 12, 2026

The [issue checkpoints](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649620004) and the scoped proofs linked from the [entry](README.md) distinguish the fixed-quotient criteria, sparse-interface case, bipartite red with no quotient bound, and growing external degree with large red color pools. The degree of the blue quotient, the external degree of a blue vertex, and the actual graph maximum degree are different parameters.

The direct author audits checked that each chosen red class remains independent and has the prescribed size, and that the cluster-respecting bijections avoid all intercluster conflicts. The short-list booking argument groups mandatory assignments by their destination class; the local-lemma arguments use the canonical permutation conflicts counted at their red endpoints and blue slots. The large-pool argument conditions the second sample on the exact safe set left by the first. See individual proof files for scope, source inputs, and proof checks. No independent mathematical review, Lean verification, or priority claim.

[Lin–Yang v1](https://arxiv.org/abs/2612.05794v1), posted December 3, and [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1), posted December 7, both give exact packing for sufficiently large order with one bounded actual maximum degree. Kim–Liu also give general asymptotic packing with fixed relative slack. Neither statement implies the exact equal-cap instances here with both actual graph maxima growing. [Lu–Székely](https://doi.org/10.37236/981) is the prior source for the canonical-injection local lemma. The qualification concerning Kun's exact large-order announcement above applies to the supplements too.

The [linear external-degree theorem](LINEAR-EXTERNAL-DEGREE.md) permutes whole macroscopic colors against unions of blue clusters and pays separately for the bounded number of padded groups. Its [pinned research proof](https://github.com/1337isnot1337/solved-conjectures/blob/8aa4d3f15844f7e4372a960008736f50ab135e6d/research/bec-macroscopic-colors-linear-blue-external-degree.md) audits the weighted counts at small and large blocks.

## Exceptional red subgraphs: December 12, 2026

The [unbalanced-color theorem](ONE-UNBALANCED-COLOR.md) keeps the small pure color in one variable-size block; the [many-pieces theorem](EXCEPTIONAL-COLOR-PIECES.md) instead bounds the total blue interface incidence across a chosen subfamily. The [pinned-subgraph theorem](PINNED-EXCEPTIONAL-SUBGRAPH.md) chooses fixed independent blue slots in distinct clusters and pays for the resulting single-assignment bad events. Each extends the linear-external-degree result under different red-side hypotheses. No independent review, Lean proof, or priority claim.

[Hideto Ishihara's report, §2.240 Theorem 146](https://doi.org/10.11517/jsaisigtwo.2025.AGI-031_01), was read directly. Its stated hypothesis is the strict product inequality and excludes exact equality; its brief proof does not justify existence of two disjoint color-defined spanning copies. It is not evidence of a verified full threshold result. [Allen–Böttcher–Skokan–Sudakov v2](https://arxiv.org/html/2607.17808v2) has a bipartite input and a lower degree range. See the individual proofs and the bounded screens above for further scope and attribution.

## Mesoscopic and chromatic supplements: December 12, 2026

The [mesoscopic proof](MESOSCOPIC-COLORS.md) uses a weighted sampling inequality over distinct blue cluster positions. The [reserve-free proof](RESERVE-FREE-PATH.md) uses Dirac's theorem on low-edge color pairs to pass remainders from one pool to the next. The [growing chromatic proof](GROWING-CHROMATIC-SMOOTH-BLUE.md) handles arbitrarily small original color classes by capacitated independent padding. Its [pinned research copy](https://github.com/1337isnot1337/solved-conjectures/blob/bd94519f97cf04c0ec98b59389db8521e88d8070/research/bec-smooth-blue-linear-degree-growing-red-chromatic.md) records the author audit. These are three sufficient conditions with bounded blue multiplicity into each individual other cluster; neither bounded quotient degree nor bounded external degree is required. The external degree does have a stated linear upper bound. No Lean proof, independent review, or priority claim.

## Linked red palettes and strong coloring

The four source notes are [ordered Hall](https://github.com/1337isnot1337/solved-conjectures/blob/ebe34d6bf674e197ec5853e508bff8a22ee7bca8/research/bec-linked-pieces-frugal-palette.md), [simultaneous labels](https://github.com/1337isnot1337/solved-conjectures/blob/4841a9ebd728d675974d30812718fcb820fbca10/research/bec-simultaneous-frugal-labels.md), [pinned prefix](https://github.com/1337isnot1337/solved-conjectures/blob/a9ba00dc0b865d66c2fbe565c8562080728d50e8/research/bec-pinned-prefix-frugal-labels.md), and [compressed palettes](https://github.com/1337isnot1337/solved-conjectures/blob/a3a07960cff55e40927b7459b9dbe75fe1c56b44/research/bec-compressed-prefix-palettes.md). The direct written audit checks the cyclic balance of unequal size buckets, canonical event-counting and group relabeling, and the equality examples. The [Haxell strong-coloring theorem](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/on-the-strong-chromatic-number/943BC5E191E2E3ED8624880CA2962604) already gives the palettes in the original simultaneous and pinned examples. Those examples separate the specific packing certificates, not what was previously known about strong coloring. The compressed example lies outside the general degree-based strong-coloring guarantee. No independent mathematical review, Lean, external refereeing, or priority claim.

## Heavy red trees and nonedge factors

The pinned source notes are [tree congestion](https://github.com/1337isnot1337/solved-conjectures/blob/803dad9b0cf38045ae4dc0b445487d3af71a2852/research/bec-heavy-tree-palette-congestion.md), [frozen shifts](https://github.com/1337isnot1337/solved-conjectures/blob/a2b4ae92cbdcfad974ce8264f22524919e0dfb31/research/bec-frozen-tree-shifts.md), and [nonedge factors](https://github.com/1337isnot1337/solved-conjectures/blob/c595c2ee975af8674715ebb5cb23a01f264f637d/research/bec-permutation-factors-on-heavy-trees.md). Audited the tree transport, conditional chord probabilities, dependency loads, and exact-threshold degree counts. In the nonedge-factor example, Hall-tight blocks have coprime sizes and therefore forbid any pair of cyclic shift matchings in arbitrary coordinates. The [strong-coloring comparison](COMPRESSED-PREFIX-PALETTES.md#strong-coloring-comparison-and-audit) continues to apply to the scope and prior methods. No independent review, Lean, or priority claim.

## Heavy cycles and quotient gains

The [pinned source](https://github.com/1337isnot1337/solved-conjectures/blob/31b179c8099161da83fa9c26a083f99a6637c75c/research/bec-heavy-quotient-gain-palettes.md) credits [Zaslavsky's gain-graph balance criterion](https://www.sciencedirect.com/science/article/pii/0095895689900634). The direct written audit verifies quotient multiplication order, arbitrary lifts of balanced potentials, the light-conflict endpoint counts, and the exact threshold example. The cycle uses prescribed safe type-transition cosets, and so does not settle unrestricted BEC. No independent review, Lean, or priority claim.

## Flexible and noisy type transitions

The pinned [compatible-residue proof](https://github.com/1337isnot1337/solved-conjectures/blob/143a7b3cd30a617f2eec173c5e9db1af68a1650b/research/bec-noisy-quotient-gain-palettes.md) and [rigid/flexible proof](https://github.com/1337isnot1337/solved-conjectures/blob/786308084b7134b7c7bd14f67269563a57481367/research/bec-rigid-flexible-gain-palettes.md) extend the safe-coset model in different ways. Checked uneven bucket sizes, endpoint normalization, right multipliers in the quotient, and intersection of parallel component constraints. The examples reach equality while demonstrating the limitations of requiring zero residue or selecting flexible gains independently. Gain-graph balance and greedy forbidden-difference coloring are prior ingredients. No independent review, Lean, or priority claim.

## Degree-exact and cactus quotient phases

The pinned [DP-degree proof](https://github.com/1337isnot1337/solved-conjectures/blob/22115eebe65815dcf66fa21548b80fa36941fc2a/research/bec-dp-degree-quotient-gain-palettes.md) credits [Bernshteyn–Kostochka–Pron](https://arxiv.org/abs/1609.00763) for the multigraph theorem. The [half-list cactus proof](https://github.com/1337isnot1337/solved-conjectures/blob/146387ec1d33bcbb5316b9a2aa506a0d497f29d0/research/bec-half-list-cactus-gains.md) uses the standard identity-product condition on cycles and an explicit half-set group product argument. The written audit checks the DP-cover multiplicities, the stabilizer argument, right translation at shared vertices, and the exact degree examples. No independent review, Lean, or priority claim.

## Affine paths and kernel lists

The pinned [affine proof](https://github.com/1337isnot1337/solved-conjectures/blob/ecc756b7748b23f6ce0d44f6ed79106b28660c36/research/bec-subdivision-affine-gains.md) and [kernel proof](https://github.com/1337isnot1337/solved-conjectures/blob/81feb33dd0dd4153cd5482834e656b95340919b0/research/bec-affine-kernel-completion.md) use the earlier half-set product and DP-degree results. The direct audit checked oriented path products, the elementary abelian quotient, the order of lifts in the kernel, and feasibility and degree counts on the exact-threshold examples. The kernel test is for a chosen coarse solution. No independent review, Lean, or priority claim.

## Exact robust-cut packing audit

The [initial-board note](INITIAL-CANDIDACY-DENSITY.md) records the hypergeometric bound and sample-exposure audit. The [pointwise note](ONE-ROUND-UNIFORM-RESIDUAL-CANDIDACY.md) checks both degree bounds for every residual bijection. The [packing theorem](ROBUST-COMMON-NEIGHBORHOOD-PACKING.md) checks the large-cut inequality, source augmentation, the rotation lemma's hypotheses, and existence at exact equality. The results credit the published methods of Kim–Liu and make no independent review, Lean, or priority claim. The original papers remain pinned on [research](https://github.com/1337isnot1337/solved-conjectures/blob/ec06a2b79b13b48ea6ca13ec75cef7d7a87bb814/research/bec-exact-packing-robust-common-neighborhood-cuts.md).

The [pair-only strengthening](PAIR-ONLY-ROBUST-CUT-PACKING.md) uses a quadratic reserve instead of subtracting the triple term. The [pinned research audit](https://github.com/1337isnot1337/solved-conjectures/blob/52445c7b8bf2a3e4ebebe67e3b2f5b8e2ced2adb/research/bec-exact-packing-pair-only-cuts.md) checks the distinct cut-size and density parameters, global triple counting, disjoint witnesses, and the exact-degree adjustment by hypergeometric sampling. No independent review or Lean.

The [lower-pair-cut proof](LOWER-PAIR-CUT-PACKING.md) has a [pinned written audit](https://github.com/1337isnot1337/solved-conjectures/blob/bf7dbce737f27a6d53eb8ec89f994d3d982e0485/research/bec-exact-packing-lower-pair-cuts.md). Checked bounded tentative multiplicities, the good-column conditioning, both cut and pointwise reserves, and exact-degree examples with no triple conditions. Related prior binomial packing is credited to Bollobás–Janson–Scott; the deterministic host condition here is simultaneous for all source graphs up to the cap.

The [balanced two-hit theorem](BALANCED-TWO-HIT-PACKING.md) has a [pinned research proof](https://github.com/1337isnot1337/solved-conjectures/blob/50aeb35671bce9fe02a57ac7d70532cf0d417a3d/research/bec-exact-packing-balanced-two-hit-expansion.md). Its self-audit checks the column influence budget localized to contributor neighborhoods, the collective exception budget across high rows, simultaneous cut and pointwise bounds, and the disjoint-witness argument for exact balanced examples. No independent review, Lean, priority, or general resolution is claimed.

The [follow-on](TWO-HIT-PACKING-NO-CLUSTERING.md) derives the near-cap neighborhood deficit instead of assuming it. Checked the averaging, thin column reserve, smaller cutoff for the rotation, and optional spectral multiplicity estimate. See the [pinned research proof](https://github.com/1337isnot1337/solved-conjectures/blob/830de4be9dcebab8ea4454f222bca11c2ccc0a3e/research/bec-balanced-two-hit-without-local-clustering.md). No independent review or Lean.

## Two-sided grids and oriented doubles

[Simple grid](TWO-SIDED-SPARSE-INTERFACES.md), [oriented doubles](ORIENTED-DOUBLE-SLOTS.md), and [two asymmetric flows](ASYMMETRIC-DOUBLE-SLOTS.md). Direct audits check the exact integer slot criterion, all label and slot charges for the injection local lemma, pair capacity on an oriented double cell, weighted permutation-pool charges, and disjointness of the two asymmetric degree realizations. Internal–internal conflicts are excluded structurally rather than by a probability estimate. [Ryser](https://doi.org/10.4153/CJM-1957-044-3) and [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) supply the classical matrix criterion and the injection lemma. [Kim–Liu v1](https://arxiv.org/html/2612.10346v1) is prior art on asymptotic and bounded-cap BEC. A bounded search did not identify these exact interface statements as prior results; no priority claim or independent review, Lean, or refereeing. The source links pin the directly checked research versions.

## Spectral-host packing

[Statement and proof](EXACT-SPECTRAL-HOSTS.md); [companion host-hypothesis obstructions](SPECTRAL-TWO-HIT-OBSTRUCTIONS.md). The [pinned exact theorem](https://github.com/1337isnot1337/solved-conjectures/blob/efe8377640a62981e6752f0d66afbc0547d22d84/research/bec-exact-packing-spectral-hosts.md) uses Huang–Tropp's matrix Poincaré concentration for the good-cell matrix and the fixed-contributor matrix, then Kim–Liu's rotation. The direct mathematical audit checked transposition rates, the support projection bounds, conditional product resampling, both degree margins, and that the concentrated matrix does not include endpoint masks. The [pinned obstruction proof](https://github.com/1337isnot1337/solved-conjectures/blob/fb79dcc0998d18c3bfccf826c9c6a1e2c5aa6036/research/bec-spectral-two-hit-obstructions.md) keeps actual degree equality and does not claim nonpacking. Exact BEC remains open without the spectral hypothesis. No independent mathematical review, Lean certification, external refereeing, or priority claim.

[Upper-cut extension](UPPER-CUT-HOSTS.md) and [pinned research proof](https://github.com/1337isnot1337/solved-conjectures/blob/2230ffd6a2a244e6559356b30d2e5cbe17f00fd0/research/bec-exact-packing-upper-cut-hosts.md). The direct audit checked weighted prefix saturation and oriented counts on overlapping cuts; either low rows or low columns give a raw density deficit. The equality witness retains large-rectangle upper control while its centered norm is linear in the cap. No independent mathematical review, Lean, or priority claim.

[Exceptional-neighborhood proof](EXCEPTIONAL-NEIGHBORHOODS.md) and [attached-island packing](ATTACHED-DENSE-ISLANDS.md) extend the one-sided upper-cut theorem. The [pinned exceptional proof](https://github.com/1337isnot1337/solved-conjectures/blob/1a4f9aa2f74bf359d174c23858898653d5676227/research/bec-upper-cut-exceptional-neighborhoods.md) checks the random-superset incidence bound, near-clique blocks, and the all-bijections barrier. The [pinned attached-island proof](https://github.com/1337isnot1337/solved-conjectures/blob/0a7d8cbc7999dba0c6f3f4d65bffdf14cc2bc9ca/research/bec-upper-cut-attached-islands.md) checks the equitable prepacking, weighted legality, expected illegal-cell bound, and split low-row cut estimate. Harris–Schneider–Su provide related almost-clique decomposition ideas; the packing and matrix inputs are Kim–Liu and Huang–Tropp. No independent math review, Lean, external refereeing, or priority claim.

[Extended island prepacking](ISLAND-PREPACKING.md) has a [pinned research proof](https://github.com/1337isnot1337/solved-conjectures/blob/8e7922c316cd759e0335c611d08b79d54f5c8388/research/bec-oversized-and-connected-islands.md). The direct audit checked the two-color star forest, Brandt's exact complement degree condition, the class and vertex deletions and both sides of the within-island swap, and the matching-list Hall test for the conditional hybrid. These results retain the core hypotheses; they make no unrestricted claim. No independent math review or Lean. The arbitrary-source hybrid uses a matching reserve in the target complement and a matching of light color-class pairs to preserve prepacking legality. The shortfall audit uses Tutte–Berge to locate saturated cliques at exact matching tightness and reserves a disjoint source color for each.

[Adaptive matching reserves](ADAPTIVE-MATCHING-RESERVES.md) and [helper repair](ISLAND-HELPER-REPAIR.md) have [pinned adaptive](https://github.com/1337isnot1337/solved-conjectures/blob/ec4af81a06610ab77ef19c97f6bb3f159ea6fbe8/research/bec-adaptive-island-matching-reserve.md) and [pinned helper](https://github.com/1337isnot1337/solved-conjectures/blob/7f20f09da43af9df27d32bb35b3ced51b722d891/research/bec-island-helper-repair.md) source proofs. Checked absolute trimming, short-tail injections, the aggregate illegal-entry bound, helper eligibility, saturation accounting and both Hall tests. The abstract-board obstruction does not assert nonpacking for BEC. Direct written self-audit only; no independent review, Lean, or priority claim.

## Asymptotic list packing and degree-gap transfer

[Statement and proof](ASYMPTOTIC-LIST-PACKING.md); [pinned research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/37f25f38013697d5941205bae28d75b434d5b067/research/bec-asymptotic-list-packing-robustness.md). The direct audit checked the changes to Kim–Liu v1 Definition 10.1, Lemmas 10.2–10.3, and the final rotation. Their original conflict statistics are unchanged. The modified balance matrix is supported only on allowed placements, while the tentative bijection is still uniform on all residual pairs. Both the pointwise eligibility bound and the cut bound absorb the external vetoes with the residual slack. For the exact-product corollary, the fixed target degree gap supplies that slack after exceptional prepacking. This is not unrestricted exact BEC.

The canonical list-packing formulation is credited to [Győri, Kostochka, McConvey and Yager (v1)](https://arxiv.org/abs/1501.02488). A bounded search of their theorem, recent graph-packing preprints, Kim–Liu v1, and open proof registries distinguished previous list regimes and unrestricted BEC. It does not establish priority. No independent mathematical review, Lean formalization, or refereeing. Formatting and site checks are not independent proof checks.

## Mixed signed grids

[Neutral-part routing](MIXED-NEUTRAL-GRIDS.md) and [surplus routing](MIXED-SURPLUS-GRIDS.md) add automatic signed realizations, with no implicit Hall or balance assumptions. Audited the common unit deletion, cyclic sequence slicing, one forbidden-cell cut estimate for each flow, matching capacity, and the weighted conflict charge. See the pinned research sources in the proof pages. Direct self-audit only, no independent review, Lean, general resolution, or priority claim.

The [row-profile test](CONCENTRATED-SURPLUS-GRIDS.md) checks every rectangle by its column count and handles square-bound failures with large individual deviations. The [bounded-deviation corollary](BOUNDED-DEVIATION-GRIDS.md) closes the routing dichotomy for all profiles in its scale. Checked the Hall assignment, four profile ranges, integrality, ceiling bounds and neutral-count fallbacks. No independent review or Lean.

[Enlarged nonedge pools](ENLARGED-NONEDGE-POOLS.md) pair existing individual positions without changing occupancy. Checked the mandatory versus optional pair groups, pool sizes, the fixed endpoint order, object-slot charges and the exclusion of same-object edge endpoints. No independent review or Lean.

## Locally sparse input and uniform-board packing

[Uniform-board theorem](UNIFORM-FORBIDDEN-BOARD.md) and [exact locally sparse theorem](LOCALLY-SPARSE-INPUTS.md). [Pinned uniform-board research](https://github.com/1337isnot1337/solved-conjectures/blob/0569b08d80f6952a9978ad0f25934d8ddf060f2b/research/bec-list-packing-uniform-board-density.md); [pinned exact theorem](https://github.com/1337isnot1337/solved-conjectures/blob/79c9d004def87716801307e0feefc6b6841eff67/research/bec-locally-sparse-source-no-target-cut.md). The direct audit checked uniform board-degree tracking from Lemma 9.5 (S3), separation of graph conflicts from forbidden placements, the three-rectangle contributor survival calculation, capped permutation certificates, conditional opposite-endpoint masks, the rare-state term in Huang–Tropp's polynomial matrix moment, and the strict residual list slack. Cut counts use repeats without endpoint masks. The prior triangle-free logarithmic gain is credited in its stated smaller-degree range. No independent mathematical review, Lean, refereeing, or priority claim. The unrestricted question remains open.

[Product gain and sparse initial lists](LOCALLY-SPARSE-PRODUCT-GAIN.md); [pinned research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d03f331fac2abece6942548c8f91127e86993025/research/bec-locally-sparse-supercritical-lists.md). The direct audit checked the dense allowed regular factor, exact fixing marginals, the forbidden-contributor loss matrix, and the strict residual slack inequality when the original product exceeds n by a small fixed fraction. The statement is not an unrestricted improvement; the stronger triangle-free logarithmic range is referenced separately. No independent review or Lean.

## Forced nonedge carriers

[Fixed-grid obstruction](FIXED-DOUBLE-GRID-OBSTRUCTION.md), [distinct carriers](DISTINCT-FORCED-CARRIERS.md), [bounded-load routing](BOUNDED-LOAD-FORCED-CARRIERS.md), [two-sided pins](TWO-SIDED-FORCED-CARRIERS.md), and [sign-free routing](SIGN-FREE-FORCED-CARRIERS.md). Direct audits check matching capacity, carrier coloring and occupancy, disjoint supports and total demands, independence inside a carrier, at most one pinned label per position, and every type of exterior conflict charge. The obstruction graphs themselves pack on a different carrier assignment. No independent review, Lean, general resolution, or priority claim.

## Linear exterior and opposite-sign corridors

[Linear exterior theorem](LINEAR-EXTERIOR-FORCED-CARRIERS.md): checked the sum over pinned neighbors first, one-sided forbidden charges, unchanged coloring/flow inequalities, and constant per-part specialization. [Opposite-sign routing](OPPOSITE-SIGN-CARRIERS.md): checked the first unit deletion, disjoint same-sign supports, cancellation of opposite-sign edits, and release of any canceled pins without shrinking a free pool. Neither result resolves unrestricted BEC; no independent review or Lean.

## Linear deviations and joint routing

[Small deficits with linear surplus](LINEAR-SURPLUS-SMALL-DEFICITS.md), [nonnegative carriers](NONNEGATIVE-CARRIERS-LINEAR-DEFICITS.md), and [joint routing](JOINT-ROUTING-LINEAR-PROFILES.md). Checked the four separate flow maxima for the first theorem, the double-only interference under weak sign palettes, and the deficit token bijection, reserved intersection, second-orientation vetoes and cancellation for joint routing. All retain structured partition and exterior hypotheses. No independent review or Lean.

## Grid-count offsets

[Oversized base grid](OVERSIZED-BASE-GRID.md), [undersized capacitated pairs](UNDERSIZED-CAPACITATED-PAIRS.md), [mixed undersized quotas](MIXED-UNDERSIZED-QUOTAS.md), and [below-grid deletions](UNDERSIZED-BELOW-GRID-PIECES.md). Checked the common deletion capacity, token balancing, prescribed-size swap count, signed quota totals, and the zero-double endpoint on every common deletion in the unequal-deficit case. These rely on the existing two-sided pin audit and retain explicit capacity, partition and exterior bounds. No independent math review or Lean.

## Mixed axes and recognizable partitions

[Mixed-axis capacity](MIXED-AXIS-GRID-CAPACITY.md) audits clipped orientation capacities, deletion-aware swap counts, and a geometric family with opposite count offsets. [Near-clique recognition](NEAR-CLIQUE-RECOGNITION.md) checks weak-edge degree, strong-component diameter, missing-pair witness charging, the integer part-size bound, and the distinction between recognition sharpness and failure of BEC. Direct written self-audit only; no independent review, Lean or priority claim.

## Low-degree and bounded-error recognition

[Low-degree recognition](RECOGNITION-LOW-DEGREE.md): checked the one-cell slack in the simple grid and the pinned remainder's effect on every conflict type. [Bounded-error recognition](BOUNDED-ERROR-RECOGNITION.md): checked the two-edge witness counts and the count-offset bounds. [Bounded-error undersized theorem](BOUNDED-ERROR-UNDERSIZED.md): checked the two deficit corridors, their bounded deletion degrees, signed quotas and the small-orientation distinct-column exception. Direct written self-audit only; no independent review, Lean or priority claim.

[All count directions](BOUNDED-ERROR-ALL-COUNTS.md): audited the strict mixed sign branch, its deficit/surplus identities, linear conditional slack, bounded deletion profiles, clipped orientation quotas, and fixed swap margins on the comparable-cap scale. Written self-audit only, not independent review.

## Cap-ratio-free recognition and growing error

[No ratio restriction](BOUNDED-ERROR-NO-CAP-RATIO.md): audited the per-carrier exterior load, weighted swap exclusions, the forced nominal count on the large-cap side, the small-cap quota bound and the revised pin charges. [Growing errors](NEAR-CLIQUE-GROWING-ERROR.md): checked the scale split, largest deletion and quota profiles, the two swap reserves, and the recognition witness bound. The exponent is a sufficient margin, not a sharp claim. No independent review, Lean or priority claim.

## Pivot extraction and moderate degrees

[Pivot recognition](PIVOT-RECOGNITION-NO-DEGREE-GAP.md) audits the bounded number of satellites, constant later degree, and global earlier-edge charge. [Interval simple grid](INTERVAL-SIMPLE-GRID.md) audits the crossing and secant bounds. [Moderate-degree packing](MODERATE-DEGREE-NEAR-CLIQUES.md) audits the part-count gains, modified special-part cut, weighted pin charges, and restrictions on both inputs. The first is a structural reduction, not a packing theorem by itself. No independent review, Lean or priority claim.

## Asymmetric grids and half-cap recognition

[Half-cap recognition](HALF-CAP-NEIGHBORHOOD-DEFECT.md) removes the degree gap and moderate-degree fractions below the half-cap neighborhood defect. [Hybrid grids](HYBRID-SURPLUS-PARTS.md) allow unequal structural regimes on the two sides. Checked pivot block defect accounting, minimum internal degree of satellites, the half-weight charge for missing typical–atypical pairs, and every pinned special-cell cut. The hybrid proof uses a cap-sized source, bounded-error target, and comparable caps; checked its matching supply, one-sided swap margin, and deletion totals. No independent review, Lean or priority claim.

[High-defect clique control](HALF-CAP-BAD-CLIQUE-NUMBER.md) allows exceptions to the half-cap bound when their induced clique number is small. Checked the complement independent-set bound, the order of constant choices, the good witness for every atypical endpoint, and the allowance for charges at bad witnesses. No independent review, Lean or priority claim.

## Sharp pivot oversize and asymmetric recognition

[Sharp pivot oversize](SHARP-PIVOT-OVERSIZE.md) proves the best size limit and a spare complement pair in each oversized piece. [Asymmetric pivot packing](HYBRID-PIVOT-OVERSIZE.md) handles a moderate-degree population on one side and bounded near-regular errors on the other. The first is structural and its sharp family is not a nonpacking example. Checked common-neighbor charge, matching augmentation, and minimal forced oversize; then checked the two orientations, orientation collisions, special part, Gale–Ryser margin, and constant choice using the sharp bound in the asymmetric recognition theorem. No independent review, Lean or priority claim.

## Directional pin balancing

[Directional pin balancing](DIRECTIONAL-PIN-BALANCING.md) removes the source defect-coefficient limit using the earlier pieces' forward cuts. Checked normalizing the earlier piece's forward cut, all load exclusions, the asymmetric one-pin bounds and the extension to orders above the exact threshold. No independent review, Lean or priority claim.

## Sublinear moderate vertex counts

[Asymmetric cap-scale recognition](ASYMMETRIC-CAP-SCALE-MODERATE.md) needs a fixed surplus of regular pieces. [Two-sided sublinear recognition](TWO-SIDED-SUBLINEAR-MODERATE.md) uses the product of part-count surpluses. Audited satellite losses, the fixed and multiplicative flow margins, the unequal-cap offsets, and the special-cell cuts for both order regimes. Both are exact structured packing theorems, not unrestricted BEC; direct written self-audit only.

## Cap-ratio-free half-cap packing with moderate vertices

The [written proof](HALF-CAP-UNBALANCED-MODERATE.md) verifies the directed dyadic load bounds, the injection local lemma with growing carrier loads, and the deletion cuts at and above the exact product. Scope: strict half-cap neighborhood defect on one side; a fixed linear neighborhood-defect envelope and sufficiently many moderate vertices on the other. [Research checkpoint](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7675836790). No independent mathematical review, Lean formalization, priority claim or unrestricted resolution.

## Balanced source rows

[Written proof](BALANCED-SOURCE-ROWS.md). Checked same-batch special labels, row-demand balancing, the no-exclusion endpoint and the surplus-source cut identity. A finite check of the concavity inequality covered 4,998 sorted degree profiles up to nine rows and five columns (38,604 cuts); it is not a test of the full packing theorem. No independent mathematical review, Lean formalization, priority claim or unrestricted BEC resolution.

## Prescribed quotas, sharp overflow, and no carrier supply

[Asymmetric exact packing without a target population condition](ASYMMETRIC-EXACT-NO-POPULATION.md); [Sharp pivot overflow and additive slack](SHARP-PIVOT-OVERFLOW.md); [Two-sided mean-deficit packing](TWO-SIDED-MEAN-DEFICITS.md); [Sharp half-cap recognition and degree cutoffs](SHARP-HALF-CAP-BAD-CLIQUE.md); [Source overflow with distinct capped carriers](CAPPED-CARRIER-OVERFLOW.md); [Shared and underfilled carriers](SHARED-CAP-CARRIERS.md); [Exact packing without target carrier supply](NO-TARGET-CARRIER-SUPPLY.md).

Direct audit: integer rounding and clipped source quota cost; both omitted-row and small-cut cases; parity in the complement matching/path classification; genuine part-count surplus from mean deficiencies; weighted incidence and distinct pin positions; the simple-grid alternative when high pools are scarce; the reverse assignment order and unavailable cells when both orientations use one target column. No independent mathematical review or Lean verification. The [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits promotion without independent review, not a change in theorem scope.

## All part counts, deficits, and fractional interfaces

Direct audit: two-sided floor surplus and small-cut estimates; concentrated deficits and protected marked cells; quota-first water-fill, bounded-list conflict repair, few-overflow grid, and normalized injection charges. Seven written partial proofs, no independent mathematical review, no Lean certification or priority claim. The [owner exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication without independent proof review through its stated deadline.

- [One mean deficit](ONE-MEAN-DEFICIT.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d3caba65a288c533fb24df50f351ebc172b2442b/research/bec-one-mean-deficit.md), blob `1dbfb266b00778c9f6608919926eac9d13d1a36a`
- [Overflow-sensitive simple grid](OVERFLOW-SENSITIVE-SIMPLE-GRID.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/59962c3bea350128d0df87d66d814d6b41a861d2/research/bec-overflow-sensitive-simple-grid.md), blob `ec6d0b3461dc56cd287f499d433a55cba38d8479`
- [Nonnegative counts](NONNEGATIVE-OFFSET-WATERFILL.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/8e579ffe2aecab3baae79788ca77f7de221f82de/research/bec-nonnegative-offset-waterfill.md), blob `daeb358b8eddf0f54738d44e747c4e21faf8c78e`
- [Mixed counts](MIXED-OFFSET-WATERFILL.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/040206b7b6c9b6d3cd9cd7524af7c242573f751e/research/bec-mixed-offset-waterfill.md), blob `1ced01e6e7684e6cef784746b81b644661c16c65`
- [Two undersized counts with dispersed deficits](DOUBLE-NEGATIVE-DISPERSED-DEFICITS.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/adc18829aa335eb729c3a245ca4cc0089c06c820/research/bec-double-negative-dispersed-deficits.md), blob `bfcff9cf3ba4040a890f7808d13da9693eb95510`
- [Bounded interfaces at all counts](BOUNDED-INTERFACE-ALL-COUNTS.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/bfea3ded2da765d77a29122a8ac11811ab4e5480/research/bec-bounded-interface-all-counts.md), blob `3ce55e878d3a109105eb6fccb424a6e6d9361920`
- [Fractional interfaces at all counts](FRACTIONAL-INTERFACE-ALL-COUNTS.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/3a06b735e50dd324f5c55ebb5bae01a3e5b9e5a4/research/bec-fractional-interface-all-counts.md), blob `696a8a964f3d717c7b5bf00fb1f6af23bb5ea949`

## Balanced red block palettes

Direct audit: cyclic residue balance, independent slice permutations, anchored canonical events including the fixed singleton, hypergeometric palette partition for small residues, and the blue slot-lift charges. [Research commit](https://github.com/1337isnot1337/solved-conjectures/blob/4a8604fa3ffc7cbf5a621cbb65aa62c5e85c225f/research/bec-balanced-block-palettes.md), blob ea3ca76f5b26553aab78185bfddf1746aafa5639. Direct self-audit; no independent review, Lean verification, or priority claim. Signed extension: [research source](https://github.com/1337isnot1337/solved-conjectures/blob/1774383d72b6977b7eace2edb07b42a94ed38f85/research/bec-signed-small-palettes.md), blob b940466032ca00ef3d2d040f84c3766928dc6b25. Audit: signed residue cancellation, Hall pairing, random palette degree and incoming-load bounds, and Haxell strong colouring.

## Residue-free red block palettes

Direct audit: bounded-stock merging with a fixed enlarged red block constant, opposite-sign Hall matching, strong palette colouring and incoming-load bounds, cyclic alignment of medium residue increments, exact deficits, and canonical filling charges. [Research commit](https://github.com/1337isnot1337/solved-conjectures/blob/5ed3456bfd9f790e3669885b85ccd652ecc18bf8/research/bec-residue-free-block-palettes.md), blob 6c9e82618209224dcd8da643e90eaac03064d825. Direct self-audit; no independent review, Lean verification, or priority claim. Local-dependency refinement: [immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/f2ee397b48d3657cf70cff25fe9ba43c0c9cdd04/research/bec-block-palettes-local-dependencies.md), blob 70fc4907d0653b641e139ea5ffb0e35f27da339c; independent group variables yield polynomial maximum dependence despite arbitrary order.

## Perturbed blue parts and balanced donors

Direct audit: exact equitable board sizes, independent component palette tail, donor supply and unique internal neighbor, nonedge matching, sequential pinned-neighbor moment, and the pin/free injection charges. [Research commit](https://github.com/1337isnot1337/solved-conjectures/blob/47fbb7d2bf5b27c976cd26384c22830761f8b514/research/bec-perturbed-blue-balanced-donors.md), blob a4342b2c777e494a2ca96985774c645017309deb. Direct self-audit; no independent review, Lean verification, or priority claim. Unit-deviation companion: [immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/67d48eac0e83d9e178636cade5fb5798a95364c8/research/bec-unit-blue-deviations-arbitrary-red.md), blob 1c72925e204c846fc56ff703ebaab15adae06676. Audit: dense colour-board graph, exact saturation and the two Tutte obstruction repairs.

## Paired blue perturbations against arbitrary red

Direct audit: multi-vertex transfer boards, dense partner matching and Tutte barriers, quantitative leakage bounds, clean-label exchanges, preservation of proper colour sizes, and packing into complement nonedges. [Research commit](https://github.com/1337isnot1337/solved-conjectures/blob/5d5b0c0996314da6866a065eb1ab32c75cab41ac/research/bec-paired-blue-perturbations-arbitrary-red.md), blob cfff67ad0db52b582e72a50b358315a34c3550b8. Direct self-audit; no independent review, Lean verification, or priority claim.

## Prescribed palette feasibility barrier

In the [versioned research proof](https://github.com/1337isnot1337/solved-conjectures/blob/eef33593f8bffa95fd1e3d6157c706b2b748bd71/research/bec-palette-feasibility-triangle-hardness.md), checked both orientations and path sums, the forward and reverse Schaefer reduction, bounded compressed degree, the exact-threshold realization, and the bipartite-support lift. The problem is prescribed palette feasibility, not unrestricted packing. No independent review, Lean, or priority claim.

## Prescribed cactus phase completion

The [versioned proof](https://github.com/1337isnot1337/solved-conjectures/blob/37d21583f220e1fae15f6b52e3f70618183bdc32/research/bec-prescribed-cycle-phase-completion.md) checks closure in both groups, propagation at shared cut vertices, signed offsets and matching switches. The local residue audit enumerated 37,376 choices of missing residues and parities over cycles of lengths three through five. This computation checks the local formulas, not the full theorem or unrestricted packing. No independent review or Lean.

## Forest and larger-kernel extensions

The [versioned forest note](https://github.com/1337isnot1337/solved-conjectures/blob/956ca1950af41dfe3c5b7d41abe31b0a77f293c7/research/bec-cactus-rainbow-forest-completion.md) uses the independent transversal theorem; checked rank by component, both directions of the forest certificate, and the high-incidence examples. The [versioned larger-kernel proof](https://github.com/1337isnot1337/solved-conjectures/blob/725969e96fd6f44a379bd6651c96c8319e8168d0/research/bec-large-kernel-clique-obstructions.md) uses the degree-correspondence theorem and gives a direct gain audit for clique covers. Checked the coset equations, noncommutative products, normalization and gluing, and cyclic exact-threshold realization. A local finite replay checked 11,664 all-active four-clique gain tables and coarse states over the symmetric group on three letters. No independent review or Lean.

## Weighted coset-block extension

The [versioned proof](https://github.com/1337isnot1337/solved-conjectures/blob/9f9905526edd95cec99838461ed5a53fabb84866/research/bec-weighted-block-coset-obstructions.md) translates the prior degree-cover classification into subgroup and transport checks. Checked the weight-slack argument, subgroup reconstruction from a fiber, clique normalization, cycle closure, and gluing across different cut-vertex subgroup partitions. No independent review, Lean, or priority claim.

## Forest resampling for broad omissions

The [versioned proof](https://github.com/1337isnot1337/solved-conjectures/blob/78fbde0e6a31496ea6fc94de7acc5b02a3c8cb8a/research/bec-forest-resampling-broad-omissions.md) applies the established variable local lemma to forest tests and the degree correspondence theorem to the lifts. Checked the actual/maximal weight distinction, arbitrary subgroup quotient offsets, resampling dependency supports, affine-plane incidence count, and exact degree product of the example. No independent review, Lean, or priority claim.

## Mixed list factors and sharp local repair

The [mixed-factor proof](MIXED-LIST-REPAIR.md) and [sharp threshold](DENSE-FACTOR-SHARP-REPAIR.md) are pinned in the [research handoff](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7656167803). The direct audit checks that the external deletions form a matching, that the colliding rows and columns are untouched by them, and that the even case can avoid a new collision on each of the three moved sources. It also checks the realization of the Hall rectangle by disjoint external matching edges. The 756 size-four states are a supporting check, not a proof of the general theorem. The [one-bijection list-packing paper](https://arxiv.org/abs/1501.02488) supplies a scope comparison only. No independent review, Lean formalization, priority claim or resolution of unrestricted BEC.

## Higher-degree local repair and the parity threshold

[Higher-degree repair series](DEGREE-LOAD-REPAIR.md). Direct checks cover the two-step walk union, multiplicity at the pivot, cyclic realization of the external Hall witness, and degree saturation at the even boundary. The 784 finite checks support the construction, but the proof is algebraic. Prior packing tools are credited at the point of use. No independent mathematical review, formal verification, or novelty claim. This does not settle unrestricted BEC.

## Dense interiors and concentrated interfaces

The three source checkpoints are [dense interiors](https://github.com/1337isnot1337/solved-conjectures/blob/8b3e8c14a62753aca2d12159acdb1f18ff274d49/research/bec-clustered-blue-buffer-dense-interiors.md), [frugal reserve classes](https://github.com/1337isnot1337/solved-conjectures/blob/7e56a26458408fe5a9c28da818b87d6247e975bd/research/bec-clustered-blue-buffer-frugal-reserve.md), and [concentrated interfaces](https://github.com/1337isnot1337/solved-conjectures/blob/314fe9df10ea706e104f421eb0835365125cba28/research/bec-dense-buffer-lll.md).

The same author checked conditional control of core attachments before buffer assignment, exemption of within-block blue edges using red independence, control of red neighborhoods even outside the reserve, and exact class capacities. The final audit checked both types of bad events in independent buffer permutations, the endpoint loads for unequal block sizes, the conditional pin-release argument, and the explicit separation from the earlier sufficient tests. Prior-art limits, source links, and attribution are recorded in the scope statements. These are unranked written structural partials, with no independent mathematical review or Lean verification. They do not resolve unrestricted BEC.
