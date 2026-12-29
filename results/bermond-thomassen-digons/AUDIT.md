# Audit and scope

[Exact research proof](https://github.com/1337isnot1337/solved-conjectures/blob/a7a4b8a300d3e636936f286e5ce7c47c7aed4020/research/bermond-thomassen-near-minimum-order.md), blob `49234a696767444650a4b955e5132d73b4595b6f`. The theorem ranges over arbitrary positive cycle counts under the stated order relation, not a numerical check. It does not settle the conjecture for unrestricted order.

1. Apply Tutte–Berge to the undirected graph of opposite arc pairs. Odd-component deficiency is computed against a matching of size one less than the target. Arc counts across different components use at most one directed arc per unordered pair.
2. In the larger range, concavity rules out a nonempty deletion set. When all components are capped one below the maximum, convexity on their sizes gives a strict contradiction, leaving one large component and singleton vertices.
3. Cross digons are absent. Each chosen out-neighbor is therefore counted among those missing the return arc. The minimum out-degree bounds those missing returns by the internal out-degree, which is used in the Cauchy–Schwarz step to force a triangle made of actual arcs.
4. After taking the triangle, the remaining bidirected clique candidate has even order. Averaging a uniform perfect matching avoids all missing edges because their expected count is strictly below one.
5. The threshold construction rules out only a packing consisting entirely of digons. The 2026 asymptotic result and the near-directed relaxation solve different statements; the registry's empty-graph refutation is a mistranslation, not prior disproof. See the [proof note](PROOF.md#prior-art-and-remaining-scope) for primary links and uncertainty about priority.

Direct written self-audit only. No independent review or Lean formalization.

## Exact degree–order threshold

[Proof](DIGON-DEGREE-ORDER.md); [exact research archive](https://github.com/1337isnot1337/solved-conjectures/blob/96493290e794e84de747599e4b97efa3168ef6ff/research/bermond-thomassen-digon-degree-order.md) blob `c9f4c91714d50df6b6969eb609443b0363e76030`. The deficiency inequality applies for every deletion-set size from zero to one fewer than the desired matching size. A convex quadratic is maximal at an endpoint; the two constructions realize those endpoints. In the balanced tournament construction, the capacity and cyclic block argument ensures that no ordered pair is used twice and every out-degree requirement is met. The theorem deliberately does not claim to exclude longer cycles. Direct written self-audit only; no independent review.

## Tournament completion

[Proof](TOURNAMENT-COMPLETION.md); [exact research archive](https://github.com/1337isnot1337/solved-conjectures/blob/cac122576095b2a9e6b0d8084f91c1fe643c7d5e/research/bermond-thomassen-tournament-completion.md) blob `1cb8832adb6ce3f90be5a0cec226481828db3dd5`. A full group of copies of a vertex demand is at least as hard to match as any subcollection of its copies. The matching witness for lost triangles uses distinct endpoints because packed triangles are vertex-disjoint. For the asymptotic input, the positive gap between the chosen tournament coefficient times the allowed packing size and twice the target absorbs the subtractive constant one for large targets. The residual statement after digon peeling uses its own order, degree and missing-pair graph. Direct written self-audit only.

## Bridge reservoir

[Proof](BRIDGE-RESERVOIR.md), [exact research archive](https://github.com/1337isnot1337/solved-conjectures/blob/f5a0a7102e04b2c212645f8bc585b8f1a0b48bce/research/bermond-thomassen-bridge-reservoir.md), blob `32e50c0a97f33c3a60eb43f2ed09e142beca02e9`. A one-way orientation of all missing pairs precludes two artificial arcs incident to the same vertex on a directed triangle. The greedy assignment uses the full reservoir as its candidate domain and stays disjoint from the core. In the sampling proof there are at most the order squared plus the order constraints; a fixed exponential order rate smaller than the Hoeffding rate permits the union bound. The degree threshold is exact only with the additional bipartition and bridge hypotheses. Direct written self-audit only.

## Ordered bridge repair

[Proof](ORDERED-BRIDGE-REPAIR.md) and [exact research archive](https://github.com/1337isnot1337/solved-conjectures/blob/8cfdbbd8b425b70e9f9bb6326964f3c2a77573d4/research/bermond-thomassen-ordered-bridge-repair.md), blob `a3f8f357ad135b038d1f0788409d112fb66181b7`. Covering every request vertex is feasible using the internal triangle edges. Under that coverage constraint an altered triangle either uses its skip edge or matches both requests to witnesses; the private dummy for a one-request triangle represents no digraph vertex. For the loss bound, each selected triangle costs one witness plus at most one extra, and such extra requests are charged only to disjoint two-edge missing-pair patterns. No independent review or formalization.

## Private-gate suppression

[Proof](PRIVATE-GATE-SUPPRESSION.md) and [exact research archive](https://github.com/1337isnot1337/solved-conjectures/blob/761ec3cbd447048666ea8057820d289c24d5b0f5/research/bermond-thomassen-private-gate-suppression.md), blob `fb7543a56f09300cd93249f5e5d52658ca44b59b`. Each deficient retained vertex is used by at most one cycle and contributes at most one new outgoing arc; hence its private gate segment cannot be used twice. In the loop conversion an order equal to the degree bound already contains enough loops, so all remaining cases leave enough distinct nonloop successors. Inclusion-minimality of the independent set rules out a Hall defect by passing to the complement of the defective neighbor set. Necessary conditions only, with a direct written self-audit and no independent review.

## Sink-boundary condition

[Proof](SINK-BOUNDARY.md) and [exact research archive](https://github.com/1337isnot1337/solved-conjectures/blob/6b1c5300ef03dd12ed1739e31f16ecc11545e822/research/bermond-thomassen-sink-boundary.md), blob `c48fac0e0be932469bc4aab2a5749372e715f5fe`. The auxiliary flow admits separator vertices at both ends. Original sinks in the separator are discounted from both the available sinks and the potential new exterior boundary because they cannot send an arc into the retained subregion. At least one original sink survives, and a surviving boundary start or removed internal separator vertex proves strict shrinkage. No independent review or formalization.

## Stable-return linkage criterion

[Proof](STABLE-RETURN-LINKAGES.md), with [immutable research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/bd51604438d70bd04e9e656498511c9b84c4f9ca/research/bermond-thomassen-stable-return-linkages.md), blob `1526591db154981514c1a381f41d0d8c15f67735`. A zero-length outside path is included when both terminal sets contain its vertex. The forward cut uses the first entrance into the sink-bearing set, or the endpoint if the path never enters. The reverse cut takes the set that can reach the independent vertices without crossing the separator, and strong connectivity makes that set proper even if the separator is empty. The excursion endpoints may coincide across paths, so this equality does not by itself give a vertex-disjoint cycle packing. Direct written self-audit only.

## Cycle-factor resilience

[Proof](CYCLE-FACTOR-ROBUSTNESS.md); [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/212a4c83bee3eb23a50d85a476b9c13c30214aa8/research/bermond-thomassen-cycle-factor-robustness.md), blob `0c9801c39aa06517d46ed3ba85e3e40fd490fcee`. The upper witness deletes only exterior predecessors and leaves all inducing sinks. In any directed factor the number of arcs entering and leaving a set is equal. For the lower witness, a Hall-deficient set gives induced sinks in the complement of its outgoing-neighbor set; returning deleted vertices can add at most one predecessor per deleted vertex. The proof distinguishes no factor initially from resilience after positive deletions. Direct written self-audit only, no independent review.

## Prescribed factor arcs

[Proof](FACTOR-PINNING.md); [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/920c211b3aee98c8a8e101a44ce9df179e401715/research/bermond-thomassen-factor-pinning.md), blob `3699738a0fc033d955651038f3b0cb93ad214848`. The lower bound on the Hall margin separates tail sets contained in their out-neighborhood from those contributing an induced sink. The reverse bounds use an explicit test set for every sink cut and every minimum strong cut. The closing-arc argument pairs each prescribed head in a candidate tail set with a different unused neighbor copy. The two families separate the two obstructions by an unbounded gap. See the proof for the primary matching literature and exact scope. Direct written self-audit only; no independent review or formal proof.

## Deletion budgets and connectivity

[Proof](DELETION-BUDGET.md); [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/9fa30142b7976e275fc45eeb1461fdf1157e5c8b/research/bermond-thomassen-deletion-budget.md), blob `94209618f91c704c75f2f21750b3a18d1bc4e9c4`. Checked that arbitrary row repairs remain loopless and affect at most one cycle per repair vertex, and that the retained and replacement cycles lie on disjoint sides of the cut. The 2-strong reduction uses spanning-factor resilience; the 3-strong reduction additionally uses the first failing integer and the classical in-neighborhood contraction. The half-cut bound counts cycles on both disjoint sides, using the first-failure assumption only at a smaller integer. No independent review, formal proof, or unrestricted resolution.

## Two-sided cuts and paid gates

[Two-sided cuts](TWO-SIDED-CUT.md) and [paid gates](PAID-GATES.md); [TWO-SIDED-CUT.md research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/21a67867fa16bb401db076dadbc5e0fa819d451a/research/bermond-thomassen-two-sided-cut.md), blob `e9ea50030bf6ef10960018f5a8b4c44627510de1`; [PAID-GATES.md research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/3e8ec642e2f43ef9d06eac0560cb763cd2e6c8bb/research/bermond-thomassen-paid-gates.md), blob `369c642eb72b42ab09a6da7d07041782f3ab0ae4`. For the first proof, the sink and reversed source are different components and each invokes an already settled smaller integer. For the second, each arbitrary repair spoils at most one cycle, the linked paths avoid every protected cycle, and the tight-cut argument discounts removed sinks from its predecessor count. Direct written self-audit; no independent review, priority claim, formal proof, or unrestricted result.

## Arc-dominated boundaries

[Proof](ARC-DOMINATED-BOUNDARY.md); [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/fb6f45a3f7bb1a5a19d0941e07db062685f8287f/research/bermond-thomassen-arc-dominated-boundaries.md), blob `83e51373f3ea9f3233af89c460b0204c5877bc0e`. Checked all arc types in the seven-class orientation and the added regular tournament and passage to an induced cycle in the internal predecessor set. The counterextension falsifies positive minimum in-degree, not the existence of every boundary cycle. Direct written self-audit only; no independent review.

## Multiple common predecessors

[Proof](FOLDED-BOUNDARY.md); [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/d2cc6c11e203b9d873ee7e2337decfdc97c23f4c/research/bermond-thomassen-folded-boundary.md), blob `cc4bd04da4107296bae2782dccba3d40bae2b2aa`. Checked core monotonicity, the bound on exterior witness count, and the strengthened counterextension. The lower bound is asserted sharp only for the question of zero versus positive in-degree. No independent review.

## Publication-text correction

Five previously published proofs in this dossier contained duplicated prefixes after a string replacement interpreted an inline-math delimiter as a replacement token. The recovery uses intact text at the original research revisions where possible. For the deletion-budget and arc-dominated-boundary extensions, the updated arguments are written out and directly rechecked, rather than treating expanded blobs as proof receipts. The original attribution and open-conjecture status are unchanged; these remain written self-audits without independent review.

## Fractional bounds and rounding

[Proof 1](STRICT-FRACTIONAL.md) and [research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/5ea336ef4bc6790176a5e2b7f26cee152d4a6678/research/bermond-thomassen-strict-fractional.md), blob `8f662f15492655d382841e96c4f5535893a2345a`; [Proof 2](FRACTIONAL-REPAIR-COST.md) and [research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/b7532c04b8cba0c9fe469d99df332880e3cc90d3/research/bermond-thomassen-fractional-repair-cost.md), blob `d57b163fe423bc09841361f3c667e53cf33e42a1`; [Proof 3](FRACTIONAL-LOCAL-CERTIFICATE.md) and [research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/790df2065cc52bc45e67c522622ae017122a5039/research/bermond-thomassen-fractional-local-certificate.md), blob `fc3e35d4798ceee41feb5bd9248db56d4548f1da`; [Proof 4](THIN-FRACTIONAL-ROUNDING.md) and [research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/91d2cc687d81d6531509dc26ecb85acbb8e875fe/research/bermond-thomassen-thin-fractional-rounding.md), blob `39fa6aeb7ca2dc9d4d0866033dcd3474e1bb4325`. The strictness proof separates the induced cut of degree zero. The repair estimate charges each synthetic arc's interior only to disjoint tail and head classes. The local certificate checks internal and mixed cycles before minimax. The thin-support theorem verifies half-integrality, the rounding cost and the six-branch obstruction. Direct written self-audit only; no independent review, formal verification or general integral resolution.

## Greedy deletion obstruction

[Proof](GREEDY-DELETION-OBSTRUCTION.md); [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/c7e3f6d5eec9cfedec04b94daae286d0ebe0d759/research/bermond-thomassen-greedy-deletion-obstruction.md), blob `e64f5b9c82d4924a9345688a768dab78974b3ea7`. In the random-circulant calculation, discard midpoint conflicts and use independent sign-variable families. The regular cut count and the small-deletion predecessor argument cover complementary deletion-size ranges. This refutes a greedy degree-loss rule, not Bermond–Thomassen. Direct written self-audit; no independent review.

## Shared-path and guarded repairs

[Shared-port suppression](SHARED-PORT-SUPPRESSION.md), [Compatible repair pairs](COMPATIBLE-REPAIR-PAIRS.md), [Guarded repairs](GUARDED-REPAIRS.md). Audited split-tail/head conflicts, real versus idle loops, same-cycle overlap and cycle extraction, the fractional linkage separation, and charging discarded cycles to distinct retained guard vertices. Matching is not an exact integral separate-cycle linkage test. No independent review, priority claim, formalization or unrestricted resolution.

## Choosing a shared-port repair

[Shared-port certificate complexity](SHARED-PORT-COMPLEXITY.md). The hardness reduction uses bounded-occurrence three-literal SAT, gives unit deficits at exactly the clause tails, and excludes new detours through the padding tournament. The two-option criterion uses 2-SAT on supplied menus. Checked both directions, the degree floor, strong connectivity and orientation, and the loop convention. Supplementary direct audit compared Boolean satisfiability with actual route compatibility for all subsets of eight three-variable clauses at degree floors five and seven (512 comparisons, including the empty formula); the finite check is not the proof. The original conjecture and the complexity of general cycle packing are not decided. No independent review or priority claim.

## Rank-sensitive length-two repair cuts

[Rank-sensitive length-two repair cuts](LENGTH-TWO-REPAIR-FLOW.md). The network distinguishes head uniqueness at each tail from capacity at each witness. The cut projection and robustness criterion agreed with direct enumeration on 2,304 small two-tail menus and demands. This is supplementary to the written integral flow proof. No independent review, formalization, priority claim, or general integer-packing assertion.

## Witness selection and loss barriers

[Private-repair robustness complexity](PRIVATE-REPAIR-ROBUSTNESS-HARDNESS.md) and [Independent-witness label hardness](INDEPENDENT-WITNESS-LABEL-HARDNESS.md). Rechecked the one-sided loss budget, initial matching and odd-floor orientation, unit surplus and fixed total-demand enumeration, shared label conflicts, and unit-deficient sentinels in the out-regular construction. Supplementary direct checks compared 106 small grouped loss instances, all four loss budgets on 512 unit-demand incidence graphs, 189 identical-neighborhood encodings and 189 out-regular sentinel encodings. These checks do not replace the general reductions. No independent review, formalization, priority claim, or full conjecture resolution.

## Heterogeneous two-interface closure

[Heterogeneous two-interface closure](HETEROGENEOUS-TWO-INTERFACE-CLOSURE.md). Verified the zero-rectangle characterization, the orientation of both omission budgets, integral lower/upper flow bounds, balanced rectangle coloring, and the fixed matching composition needed to close the routed paths. Supplementary exhaustive matrix checks agreed for 625 four-budget profiles on small rectangular and square interfaces. The regular uniform consequence is attributed to Schubr's December edition. No independent review, formalization, priority claim, or unrestricted conjecture assertion.

## Joint degree digon obstructions

[Two-degree digon shell](TWO-DEGREE-DIGON-SHELL.md) and [Exact joint-degree digon profile](JOINT-DEGREE-DIGON-PROFILE.md). Audited the total-degree identity, maximum matching lower bound, transfer to smaller packing parameters, and the odd-component excess bound. For the joint floors, checked barrier saturation, the integer Hall criterion, and the exchange minimizing the active-part ratio. Direct supplementary audits verified 333,300 shell parameter triples and all six smallest nontrivial minimum-degree obstructions, the joint criterion against exhaustive digraphs through order four, and 8,660 concentrated-profile settings. The results do not decide ordinary Bermond–Thomassen without the additional degree assumptions. No independent review, formalization or priority claim.

The shell proof also gives a conditional triangle rescue. The audit checks the degree losses after balancing the digons, matching charges for new tournament arcs, and the independent supply of surviving singleton vertices for hub digons. This does not assert that all shell configurations meet either rescue condition.

## Matched hole covers

[Matched hole covers](MATCHED-HOLE-COVER.md). Audited the maximum-barrier restoration count, alternating-path argument for jointly saturating the barrier and cover, and inherited semicomplete degree floor. Supplementary enumeration checked 5,168 simultaneous-saturation cases, 3,835 maximum-barrier instances, and 10,725 local mutual-degree cover instances. These are checks, not a substitute for the written proof. No independent review, formalization, priority claim, or unrestricted resolution.

## Component–block flow

[Component–block flow](COMPONENT-BLOCK-FLOW.md). Checked both directions of the Gallai–Edmonds assignment, the alternating-path exchange that keeps maximum cardinality while saturating the barrier, the deficit identity, and the exact scope of the clique-block case. Exhaustive assignment comparison agreed on 6,170 small deterministic incidence patterns, including 2,816 with positive deficiency. Only the written proof supports the general statement. No independent review, Lean formalization, priority claim, or unrestricted resolution.

## Tournament-remainder complexity

[Tournament-remainder complexity](TOURNAMENT-REMAINDER-HARDNESS.md). Audited the Tovey sign-occurrence bound, disjoint short missing paths, forced sentinels, exact two-sided degree floors, and both reductions. Checked 193 small SAT instances against survivor selection and 37,777 vertices for the degree construction. Every hardness instance already has the required cycles: this is a complexity result for the certificate only. No independent review, Lean formalization, or priority claim.

## Conservative closure and domination

[Digon-deletion domination](DIGON-DOMINATION.md). Audited the exact transversal reduction, preservation of matched components during augmentation, the token-clique subtraction from the Haxell constellation, and the min-cut form of the capacity surplus. Across 2,452 small saturable incidence models, all 659 failed certificates had the stated dominating obstruction and all 748 models passing the scalar precheck had a valid certificate. This is a sufficient test, not a detector for packing.

[Triangle-preserving completion](TRIANGLE-PRESERVING-CLOSURE.md). Audited forced-chord soundness, the conflict certificate and queue bookkeeping, the strong-case missing-pair components, and why adding cross-component arcs in topological order cannot create triangles. Exhaustive comparisons on 63,145 labelled inputs agree. No independent review, Lean formalization, priority claim, or general resolution.

## Safe substitution and completion complexity

[Substitution closure](SUBSTITUTION-CLOSURE.md). Audited the first-divergence cases in the quotient tree and the hereditary prime-quotient criterion with three base tests, and the deduction from Huang and Ye's weakly quasi-transitive decomposition. A direct check compared cycle presence on 67,792 subsets from 512 expression trees; in 69 trees the constructed completion created a triangle but still supplied the stipulated same-vertex digon replacement. No claim about the complexity of arbitrary cycle packing.

[Packing-safe completion complexity](PACKING-SAFE-COMPLETION.md). Audited isolation of missing triangles at degree two, wire and clause constraints, occurrence synchronization, maximum degrees, and the unit-free obstruction. Enumerated 32,768 completions in the obstruction and compared constructed constraints on 129 small SAT instances. Missing independent review, Lean formalization and priority determination are explicit.

## Packing profiles and weighted quotient transversals

[Cycle-packing profiles](CYCLE-PACKING-PROFILES.md). Checked closed-walk compression, independent slots, fractional marginals, both degree calculations, the exact hybrid template, and the parity restriction. Tests agreed on 1,396 entries of 375 small substitutions, 3,954 parity capacity models, and 185 hybrid-template entries.

[Weighted-transversal substitution](WEIGHTED-TRANSVERSAL-SUBSTITUTION.md). Checked the min–max handoff, nonempty pivot, exact degree loss on the residual pivot, hereditary induction, and total unimodularity for forest incidence. Exact enumeration checked the packing, cover, and pivot bound in 2,025 directed-cactus capacity models. No independent mathematical review, Lean formalization, priority assertion, or unrestricted resolution.

## Quotient avoidance and pseudoforest rounding

[Weighted quotient avoidance](WEIGHTED-QUOTIENT-AVOIDANCE.md). Audited the two types of feedback covers under an altered quota, exact minimum use and degree credit, multi-pivot quotas, the one-feedback-vertex node-splitting model, and acyclic module substitution. Exhaustive quota comparisons checked 9,900 pivot choices.

[Pseudoforest rounding](PSEUDOFOREST-FRACTIONAL-ROUNDING.md). Audited full rank on fractional columns, the incidence count forcing unicyclic support, parity and half-integrality, the tight-conflict structure, sink-component inheritance, and the tree packing recurrence. Supplementary enumeration checked 2,231 feasible positive basic supports on 192 pseudoforest models. No independent review, Lean formalization, priority claim, or unrestricted resolution.

## Incidence treewidth two

[Incidence treewidth two](INCIDENCE-TREEWIDTH-TWO.md). Checked twin and private incidence reductions, degree-two suppression as a minor, packing and transversal preservation, and deferred weighted covers. The capacity witness and final charge bound were checked on 2,433 weighted instances; 2,420 additional unweighted instances checked the greedy construction. Proofs are direct self-audits. No independent review, Lean formalization, priority claim, or unrestricted resolution.

## Adaptive incidence packing and local conflicts

[Adaptive incidence packing](ADAPTIVE-INCIDENCE-PACKING.md). Checked the sharp incidence counting step, minimal-cycle extraction, blocking by the current cover, and the obstruction when minor suppression stalls. The quotient version uses weighted out-degree at an internal sink.

[Local cycle-conflict transversals](LOCAL-CYCLE-CONFLICT-TRANSVERSALS.md). Audited the residual degree loss and the set-shrinking argument that permits reservation of cycles even if the transversal meets them. No independent review, Lean formalization, priority claim, or unrestricted resolution.

## Planar sparse incidence

[Planar sparse incidence](PLANAR-SPARSE-INCIDENCE.md). Checked the degree-two suppression lift, face-walk Euler inequalities with bridges and leaves, the shared-row saturation invariant, and the discovery count. The subdivided-grid digon construction shows that incidence treewidth is not bounded. The earlier adaptive width-two algorithm also passed 252 direct supplemental examples, with 304 cycle-discovery calls. These checks do not replace independent mathematical review.

## Closed-set contraction and bootstrap closure

[Closed-set contraction](CLOSED-SET-CONTRACTION.md). Checked fixed-degree loop conversion, exterior losses, segment lifting, canonical closure, the first-counterexample quantifier, and the component packing argument for predecessor cuts. Independent mathematical review is absent. The 2,926 computational cases only stress-test degree and lifting claims.

## Fractional return-path repair

[Fractional return-path repair](FRACTIONAL-RETURN-PATH-REPAIR.md). Checked the least-order quantification across degrees, the cost-preserving pair contraction, path segment disjointness, and the repair LP and its dual. In [subsequent work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bermond-thomassen-digons/README.md), Ai and Yi report $`\nu^*(D)\ge(d+1)/2`$ for all minimum out-degrees $`d\ge1`$ and the integral threshold $`2k-1`$ for $`k\ge10^{9000}`$. These bounds leave smaller values of $`k`$ to be treated separately in the integral problem.

## Paired conflict colors

[Paired conflict colors](PAIRED-CONFLICT-COLORS.md). Checked signed bipartite incidence integrality, zero-extension of block packings, independent costing of the union, sharp complete-conflict controls, and the adaptive promise algorithm. Planarity is on cycle conflicts, not on vertex-cycle incidence. No unrestricted resolution or independent mathematical review.

## Balanced cycle blocks

[Balanced cycle blocks](BALANCED-CYCLE-BLOCKS.md). Checked how covering TDI supplies an integral packing for a fixed integer capacity objective, the union of the per-block transversals, the three-trace VC obstruction, the inherited labelling algorithm, and the strong high-clique example. No claim of finding an arbitrary two-balanced decomposition in polynomial time.

## Arbitrary quotient amplification

[Arbitrary quotient amplification](ARBITRARY-QUOTIENT-AMPLIFICATION.md). Checked strictness, zero-capacity quotient corners, both common denominator bounds, quotient projection and lifting, the finite module-size reduction, and the one-sided missing-arc lift. Supplemental exact rational checks sampled 507 corners and direct lifting checks used 500 templates. No independent review or unrestricted resolution.

## Outgoing neighborhood types

[Outgoing neighborhood types](OUTGOING-NEIGHBORHOOD-TYPES.md). Checked the rank bound on normalized profiles, compression of repeated-type walks, exact fractional realization, circulation-column rank, and integral destination assignments after flooring. Numerical LP checks used 296 models. No independent review or unrestricted resolution.

## Cycle-promise recognition hardness

[Promise recognition hardness](CYCLE-PROMISE-RECOGNITION-HARDNESS.md). Audited the line-graph and two-color-bit equivalences, weighted packing versus recognition scope, the private-return oriented construction, and its exact minimal triangles. The hardness assertion is not about solving the packing problem on promised inputs.

## Arc rectangle amplification and feedback rectangles

[Arc rectangle amplification](ARC-RECTANGLE-AMPLIFICATION.md) uses a compact anchored-circulation LP, integer pooling, and a weighted missing-arc reserve. Checked closed-walk shortening for repeated physical vertices and batching with capacities in binary. [Feedback rectangles](FEEDBACK-RECTANGLES.md) uses vertex-split flows, residual source exchange and a complete sink row to resolve the odd parity case of one missing incidence per tail. Both are restricted all-target theorems and neither has independent mathematical review.

## Minimal outgoing cores

[Minimal outgoing cores](MINIMAL-OUTGOING-CORES.md). Checked nonnegative capacities, the zero test for the unique minimal family, keeping each original minimal row, and applying the outgoing-type theorem after trimming. No new claim of priority for neighborhood trimming.

## Two-omission feedback rectangle addendum

[Proof](FEEDBACK-RECTANGLES.md#addendum-two-omissions-with-three-spare-targets) · [Immutable research source](https://github.com/1337isnot1337/solved-conjectures/blob/a58c743a6ef11b904930e6bca544e9021135c462/research/bermond-thomassen-two-omissions.md), blob `c2af7bb296633f4b19e7181f00f1475d3b45a3e0`. A maximum matching leaves at most three noncloseable paths; exactly three force a directed triangle. The source exchange preserves the chosen terminals, and the two cases handle the parity gap. The minimum degree bound and the three-spare-target condition both transfer to integer-capacity blow-ups. Direct written self-audit only; no independent review, formal proof, or priority claim. The full conjecture remains open.

## Residual oriented-closure addendum

[Proof](FEEDBACK-RECTANGLES.md#addendum-packing-the-unmatched-return-paths) · [Immutable research source](https://github.com/1337isnot1337/solved-conjectures/blob/68db565a84584e8b2382efb99a33ff8cf72a8d1a/research/bermond-thomassen-residual-oriented-closure.md), blob `9d7f95fcf123a7abb89c05c4590d4677323ae5ed`. Maximum matching rules out opposite arcs in the residual, and its order bound makes the order-dependent estimate of Bang-Jensen, Wang and Wang, Theorem 5.6, uniform in the size of the original graph. The count charges two units for each recovered directed cycle. Checked the small residual and small linkage cases separately. Direct written self-audit only; no independent review, formal proof, or priority claim.
