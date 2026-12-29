# Bollobás–Eldridge–Catlin conjecture

**Update on 28 December.** [Peiwei Wu and Qian Peng](https://hexagonmath.org/pdf/2612.08993v1#page=1) report a proof for all sufficiently large orders with no restriction on the ratio of the degrees. Their paper credits the stability and grid arguments here. The claim has not been independently checked in this review. It leaves possible small exceptions separate. The status remarks below describe the scope at the time of each partial result.

**Versions of the packing claim.** The first two Zenodo versions appeared on 26 December. [Wu and Peng’s first version](https://zenodo.org/records/25660217/files/main.pdf#page=1) assumes that both maximum degree bounds are sufficiently large. The [second version](https://zenodo.org/records/25661699/files/main.pdf#page=1) assumes that the order is sufficiently large and includes fixed values of the smaller degree bound. Both impose $`(a+1)(b+1)\le n+1`$. The all-large-orders claim therefore predates the 27 December listing.

**Two large-order proofs.** [Dong Yeap Kang and Jaehoon Kim, Theorem 1.1](https://hexagonmath.org/pdf/2612.10988v1#page=1), released [29 December](https://hexagonmath.org/2612.10988v1), also report the full degree-product bound for all sufficiently large orders. [Section 1.5](https://hexagonmath.org/pdf/2612.10988v1#page=3) describes independent work and compares the two approaches. In particular, the proofs handle bounded smaller degree differently. Both theorems allow a finite range of possible exceptions.

**External Lean scope.** [Wu and Peng’s version 2.3.1](https://zenodo.org/records/25700119/files/README.md) makes their Lean deduction of Theorem 1.2 conditional on the large-degree theorem and remaining fixed-degree cases. Their [written paper](https://zenodo.org/records/25700119/files/main.pdf#page=4) credits Davis’s triangle stability and grid results. Kang and Kim report a formalization of all 23 numbered results. In their [statement](https://github.com/dykang-math/BEC-lean/blob/dad6e58be786a6c9758a7e1131cab6e5b8774abd/Papers/Paper01/Statements.lean#L12-L21) the order threshold is existential. The [final declaration](https://github.com/dykang-math/BEC-lean/blob/dad6e58be786a6c9758a7e1131cab6e5b8774abd/Papers/Paper01/FinalResults.lean#L15-L22) supplies the Kim–Liu theorem as an argument. We read the declarations and did not rebuild the project.

**Lean status:** none.

## Stability at the degree-product threshold

[The triangle density theorem](TRIANGLE-STABILITY.md) shows that any sequence of counterexamples of growing order must have one graph that can be turned into disjoint cliques of almost maximum size and isolated vertices by editing a vanishing fraction of its edge count. More precisely, in a graph of order n and maximum degree d, divide six times the number of triangles by n times d squared. If both ratios stay a fixed amount below one and both degrees are sufficiently large, packing holds even with a fixed multiplicative gain over the usual degree product. Either graph may contain many clique components.

[Proof checks and scope](AUDIT.md#triangle-density-stability) · [Exact first-round check](check_triangle_stability.py). The near-clique regime and possible finite counterexamples remain open. Written self-review only.

## Matched clusters

**Unranked structural partial.** For sufficiently large even class size s and even class count L at least s + 2, arbitrary red graphs of maximum degree at most s pack against blue matched-cluster cycle factors. The cycle length profile, cluster interiors, and interface matchings may be arbitrary within this model. At L = s + 2, full interfaces and clique-minus-perfect-matching interiors reach the exact degree-product threshold with both degree caps s. A separate proof covers every prescribed quotient forest of fixed maximum degree, including branching trees, under the same conditions. Neither proof covers general branching quotients with cycles or settles the unrestricted conjecture.

- [Arbitrary cycle factors: theorem and proof](CYCLE-FACTORS.md)
- [Arbitrary bounded-degree forests: theorem and proof](FORESTS.md)
- [Triangle-factor case](GENERAL.md)
- [Sparse cuts and reservation transfer](CUTS.md)
- [Triangle product lemmas](ROTORS.md)
- [Original extremal-cut proof](PROOF.md)
- [Sources, priority, and verification scope](AUDIT.md)

Direct written self-audit. No independent review or Lean formalization.

The [mixed-interior buffer criterion](MIXED-BUFFER-INTERIORS.md) allows a smooth blue core and a buffer combining clique blocks with large sparse blocks. It is a structural partial, not unrestricted packing.

[Prebooking full-size cliques](PREBOOKED-FULL-CLIQUES.md) handles attached clique blocks of order $s$ by fixing them before sampling the red reserve. The remaining buffer is packed using bounds based on its effective width.

The [clique-to-core extension](PREBOOKED-DIFFUSE-ATTACHMENTS.md) allows diffuse edges from the clique blocks into the smooth core. [Marked clique slots](PREBOOKED-HEAVY-CORE-SLOTS.md) may have arbitrarily concentrated core attachments under the stated reserve budget. These are structural partials at the exact degree threshold.

The [safe-half construction](PREBOOKED-SPLIT-CORE.md) handles marked linear-degree attachments even when the ordinary reserve is too small for the earlier forced-reserve budget, provided each core cluster has a common safe half.

The [row-specific attachment theorem](PREBOOKED-ROW-LISTS.md) also works with no universally safe slot in a core cluster, using a reserve charge for overlapping red neighborhoods only.

The [marked-pair booking theorem](PREBOOKED-MARKED-PAIRS.md) removes the global red codegree restriction under a local marked-pair budget, with at most one marked slot per booked clique.

[Booking several marks per clique](PREBOOKED-MULTIPLE-MARKS.md) preserves arbitrary-red packing when the marked cliques have enough room to choose independent fillers after booking their marked slots.

The [full-capacity variant](PREBOOKED-FULL-CAPACITY-MARKS.md) removes the size loss for multiply marked cliques when fewer cliques need booking.

The [connected-clique extension](PREBOOKED-CONNECTED-CLIQUES.md) allows edges between booked cliques through marked slots, with an explicit charge for affected fillers.

The [unmarked-interface extension](PREBOOKED-UNMARKED-INTERFACES.md) permits edges with neither endpoint marked and preserves the light row bounds after conditioning on packing those interfaces.

The [growing-degree variant](PREBOOKED-GROWING-UNMARKED-DEGREE.md) permits unbounded unmarked external degree by conditioning the layout of whole filler pools before their internal permutations.

The [dense-interface variant](PREBOOKED-QUADRATIC-INTERFACES.md) permits quadratically many unmarked edges in a booked-clique interface by pruning a small number of red candidate fillers.

The [mixed-interface theorem](PREBOOKED-MIXED-INTERFACES.md) handles both growing sparse degree and quadratic dense interfaces in a single booking, charging only the dense interfaces for filler pruning.

The [weighted dense-interface theorem](PREBOOKED-WEIGHTED-DENSE.md) removes the uniform dense quotient cap, replacing it with reciprocal, slotwise, and filler budgets.

[Aggregate row pruning](PREBOOKED-AGGREGATE-PRUNING.md) sums the dense conflict loads before charging filler capacity. [Layout-sensitive pruning](PREBOOKED-LAYOUT-PRUNING.md) instead concentrates the actual aggregate load over layouts, certifying examples with growing interface and quotient degrees at the exact threshold. Both retain the booked smooth-core model.

## Hard placement-list complexity

[Proofs and scope](CYCLE-LIST-COMPLEXITY.md). When both edge sets are matchings, hard-list packing is polynomial-time solvable if every blue allowed cycle has at most four vertices, even with longer red allowed cycles. A six-vertex cap on both sides already allows NP-complete instances. If the blue edge set can contain two-edge paths, hardness already occurs with four-vertex allowed cycles. This does not resolve unrestricted BEC.

[Mixed-factor algorithm](MIXED-LIST-REPAIR.md) and [sharp local density threshold](DENSE-FACTOR-SHARP-REPAIR.md). A balanced blue factor with q slots can always be repaired locally when its minimum allowed degree is at least one more than the ceiling of q/2. With one degree less, there are factors that fail even to admit a placement after the external conflicts are removed.

[Degree-load repair](DEGREE-LOAD-REPAIR.md), [odd-order sharpness](DEGREE-PRODUCT-SHARPNESS.md), and [even-order critical cores](EVEN-FACTOR-CORE.md). The sharp odd-order guarantee grows with the product of the red and blue degree caps. The lower even bound suffices when internally saturated vertices on one side are independent; the general large even case is not resolved.

## Blue buffers

[Separated and sparsely attached buffers](BLUE-BUFFER.md), [frugal leftovers with heavier attachments](FRUGAL-BUFFER.md), and [uniform reserves with linear buffer-internal and buffer-to-core degree](UNIFORM-RED-RESERVE.md). These give ordinary packing at the exact red cap under a smooth clustered blue core and the stated directional attachment conditions. Unrestricted BEC remains open.

[Average attachment per cluster](AVERAGE-BUFFER-ATTACHMENT.md) can replace a uniform bound on the attachments of individual core vertices.

[Global mean attachment](GLOBAL-BUFFER-ATTACHMENT.md) can replace the per-cluster bound at a width that depends on how concentrated the blue attachments are.

### Dense buffer blocks

[Dense interiors](DENSE-BUFFER-BLOCKS.md) let the buffer contain cliques. [Frugal red reserve classes](FRUGAL-BUFFER-BLOCKS.md) reduce the cost of edges between blocks and to the core. [Concentrated buffer interfaces](CONCENTRATED-BUFFER-INTERFACES.md) remove the per-pair external degree cap between buffer blocks while retaining an explicit total degree and attachment bound. The smooth core assumption remains.

## Red-side criteria and arbitrary blue interfaces

These are separate sufficient conditions within the equal-size clustered model. They do not impose the even-class assumptions of the cycle and forest theorems above.

- [Bounded external degree and bounded quotient degree](BOUNDED-INTERFACES.md): arbitrary interface shapes; red may be bipartite, have the stated chromatic bound, have constant degree slack, or satisfy the stated local degree or component criterion.
- [Unrestricted blue quotient, bipartite red](BIPARTITE-UNRESTRICTED-QUOTIENT.md): bounded blue external degree is enough, without an interface-size or red divisibility hypothesis.
- [Sparse blue interfaces, arbitrary red](SPARSE-INTERFACES.md): the quotient degree may be proportional to its order under the stated per-interface edge and external-degree bounds.
- [Large red color pools, growing blue external degree](LARGE-COLOR-POOLS.md): unrestricted quotient and interface shapes, no divisibility, and both actual graph maxima may grow.
- [Macroscopic red colors, linear blue external degree](LINEAR-EXTERNAL-DEGREE.md): a fixed positive fraction of blue neighbors may lie outside each vertex's own cluster.
- [Linear red colour bound, arbitrary bounded-degree quotient](COLOUR-POOLS.md) ([finite checks](check_pools.py), contributed by [@orda-aska](https://github.com/orda-aska)): deterministic Dirac-and-Hall packing for $`s\ge32`$, $`L\ge s+2`$, $`A\ge16(D+1)`$, at most $`L/(4(A+1)(D+1))`$ red colours, and blue external degree at most $`\lfloor(A-10)/2\rfloor`$, with no matching-interface requirement.
- Supporting proofs: [bipartite red](BIPARTITE-RED.md), [color pools](COLOR-POOLS.md), [chromatic bound](CHROMATIC-RED.md), [local red criteria](RED-CRITERIA.md), [constant slack](CONSTANT-RED-SLACK.md), and [slot lift](SLOT-LIFT.md).

The unrestricted exact BEC conjecture remains open. These proofs have direct written self-audits only, with no independent review or Lean formalization.

## Linear blue external degree with red exceptions

- [One unbalanced color](ONE-UNBALANCED-COLOR.md): arbitrary bipartite red is included, with no shore balance requirement; more generally all but one nonempty color pool may be macroscopic.
- [Many exceptional pieces](EXCEPTIONAL-COLOR-PIECES.md): a linear-size exceptional set may be removed before coloring the core into macroscopic pools, provided the exceptional set has the stated chromatic bound.
- [Arbitrary exceptional subgraph](PINNED-EXCEPTIONAL-SUBGRAPH.md): a sufficiently small linear-size exceptional set requires no chromatic bound. Its vertices are placed before the independent block bijections.

These are structural partials at the exact equal-cap BEC threshold, with direct written self-audits only. They do not resolve unrestricted BEC.

## Growing red chromatic number with bounded blue multiplicity per interface

- [Many mesoscopic red colors](MESOSCOPIC-COLORS.md): the weighted layout handles growing external degree even with many nondivisible color pools.
- [Reserve-free remainder routing](RESERVE-FREE-PATH.md): no macroscopic color is required.
- [Growing red chromatic bound](GROWING-CHROMATIC-SMOOTH-BLUE.md): no lower bound on any red color class. The large-order chromatic bound is proportional to cluster size divided by the fourth power of its logarithm.

The blue hypothesis bounds the number of neighbors of each vertex in each individual other cluster, not the total external degree or quotient degree. These remain author-audited structural partials, not unrestricted BEC.

## Zero red slack and dense blue zones

- [Dense macroscopic zones](DENSE-MACROSCOPIC-ZONES.md): existing blue per-interface bounds can be dropped within zones served by designated large independent red colors.
- [Equitable frugal palettes](EQUITABLE-FRUGAL-PALETTES.md): deduce packing without a red chromatic bound for the stated component or degree-slack hypotheses.
- [Attached sublinear buffer](ATTACHED-SUBLINEAR-BUFFER.md): pack arbitrary red at zero degree slack with a smooth blue core and a separate or sparsely attached blue buffer.
- [Dense sublinear buffer](DENSE-SUBLINEAR-BUFFER.md): allow internal blue buffer degree proportional to cluster size, or concentrated attachment under a global cut bound.
- [Bounded dense zones](BOUNDED-DENSE-ZONES.md): no bound on the degree or density of intra-zone interfaces on the permitted small supports. Across zones the blue interface bound remains.

The five proofs are distinct structural partials, not a resolution of BEC. Direct written self-audits only; no independent review or Lean certification.

## Frugal red palettes across linked pieces

- [Ordered Hall assignment](LINKED-FRUGAL-PALETTES.md): permits connected red pieces, even with quadratic interfaces, under separate tests for the two size buckets.
- [Simultaneous assignment](SIMULTANEOUS-FRUGAL-PALETTES.md): a permutation local lemma can certify a complete red piece quotient when the ordered test cannot.
- [Pinned prefix](PINNED-PREFIX-PALETTES.md): combines a precolored prefix with unary and binary conflicts in the tail.
- [Compressed prefix](COMPRESSED-PREFIX-PALETTES.md): retains per-piece frugality even with heavier linked pairs; its example exceeds the general strong-coloring degree guarantee.

These are exact-threshold structural partials. The equal-size, low-cross-degree examples also follow from Haxell's strong-coloring theorem. See the [audit](AUDIT.md#linked-red-palettes-and-strong-coloring) for scope and prior work. No independent review or Lean.

## Heavy red tree palettes

- [Tree-path congestion](HEAVY-TREE-PALETTES.md): choose relative shifts along dense tree interfaces and control chord conflicts by their shared tree paths.
- [Frozen shifts](FROZEN-TREE-SHIFTS.md): condition on forced heavy shifts; only free variables govern the remaining conflicts.
- [Nonedge factors](NONEDGE-TREE-FACTORS.md): use general nonedge matchings rather than cyclic shifts. The equality example has many perfect matchings on each heavy board but cannot have two allowable cyclic shifts under any indexing.

The blue graph still has a supplied clustering and an external-degree test. These are structural partials, not unrestricted BEC. Direct written self-audit only.

## Heavy cycles with compatible type labels

The [quotient-gain proof](HEAVY-CYCLE-GAIN-PALETTES.md) keeps dense interfaces on a macroscopic cycle out of the light-conflict budget when the type-transition cosets are balanced. It is a restricted exact-threshold result with prescribed red types and blue clusters, and no independent review or Lean.

## Flexible type transitions and compatible red edges

- [Compatible-type residue](NOISY-QUOTIENT-GAIN-PALETTES.md): permits red edges in the selected type pairs when their normalized endpoint loads remain small.
- [Rigid and flexible gains](RIGID-FLEXIBLE-GAIN-PALETTES.md): contracts balanced rigid components, then chooses allowed transitions jointly by a greedy forbidden-difference test.

Both retain prescribed pieces, types and blue clusters. They are exact-threshold structural partials, not unrestricted BEC. Direct written self-audit only.

## Degree-exact and half-list quotient completion

- [DP-degree completion](DP-DEGREE-QUOTIENT-PALETTES.md): a forbidden difference gives a matching in a correspondence-coloring cover; the degree theorem can certify cases missed by greedy phase assignment.
- [Half-list cactus completion](HALF-LIST-CACTUS-PALETTES.md): an exact identity-product test handles the stated cyclic blocks, including cases missed by both degree-based tests.

These are exact-threshold structural partials with prescribed type lists and clusters. No independent review, Lean, or unrestricted resolution.

## Affine path compression and kernel completion

- [Affine subdivision gains](AFFINE-SUBDIVISION-GAINS.md): long half-list corridors reduce to parity constraints on the core, including overlapping cycles.
- [Kernel completion](AFFINE-KERNEL-COMPLETION.md): solve coarse parity constraints first and apply a DP-degree test to the remaining lists inside the kernel. 
- [Palette feasibility barrier](PALETTE-FEASIBILITY-HARDNESS.md): prescribing shifts can be NP-complete even with disjoint residual triangles; this is not hardness of ordinary packing.
- [Prescribed cactus phase completion](PRESCRIBED-CACTUS-PHASE-COMPLETION.md): cycle tests give exact signed clauses and a constructive completion rule under the two-incidence bound.

These are exact-threshold structural partials with supplied red pieces, type lists, and blue clusters. No independent review or Lean; unrestricted BEC remains open.

## Exact packing under robust common-neighborhood cuts

- [Compatible-pair overlap reserve](COMPATIBLE-PAIR-OVERLAP-RESERVE.md) for repeated prohibitions in the first fixing round.
- [Initial candidacy and local edit stability](INITIAL-CANDIDACY-DENSITY.md).
- [Uniform candidacy after one legal fixing](ONE-ROUND-UNIFORM-RESIDUAL-CANDIDACY.md).
- [Exact robust-cut packing theorem](ROBUST-COMMON-NEIGHBORHOOD-PACKING.md), including infinite families with growing degree maxima on both sides.

- [Pair-only robust cut packing](PAIR-ONLY-ROBUST-CUT-PACKING.md): no cutwise upper bound on triple neighborhoods is required; the global triple bound remains.

- [Lower-pair-cut packing](LOWER-PAIR-CUT-PACKING.md): uses no triple-neighborhood hypotheses and covers smaller degree caps below the square root, subject to the stated host properties.

- [Balanced two-hit expansion theorem](BALANCED-TWO-HIT-PACKING.md): handles exact equality with equal growing degree maxima in its explicit host class, using neither pair nor triple codegree bounds.

- [Two-hit expansion without local clustering](TWO-HIT-PACKING-NO-CLUSTERING.md): removes the local neighborhood-density assumption and gives a spectral alternative to the singleton cut hypothesis.

- [Separate expanding components](SEPARATE-EXPANDING-COMPONENTS.md): uses a small local product margin to pack disconnected targets at the exact global threshold.

- [Expanding blocks with sparse interfaces](EXPANDING-BLOCKS-SPARSE-INTERFACES.md): low-degree links need not be absent; local packings respect earlier cross-block placements.

- [Dense islands and an expanding core](DENSE-ISLANDS-EXPANDING-CORE.md): equitable independent sets handle arbitrary internal island graphs, with a separate many-island transfer for equitably frugal sources.

- [Spectral interfaces](SPECTRAL-INTERFACES.md) and [quadratic placement margins](QUADRATIC-SPECTRAL-INTERFACES.md): separate cut and pointwise budgets permit larger cross-block degrees than arbitrary interfaces.

- [Fixed-relative-degree interfaces](FIXED-RELATIVE-DEGREE-INTERFACES.md): supports uniform marginals on the legal board so that regular spectral interfaces can consume a fixed fraction of the degree cap.

- [Finite biregular interfaces](FINITE-BIREGULAR-INTERFACES.md): the packing transfer works across finitely many unequal expanding blocks.

- [Irregular interfaces](IRREGULAR-INTERFACES.md): the row and cut degree budgets can differ; large-cut discrepancy replaces a spectral norm bound, with no local clustering at a smaller cut scale.

- [Growing irregular partitions](GROWING-IRREGULAR-BLOCKS.md): one weighted fixing test per row handles all earlier interfaces, with nearly square-root many blocks in exact-degree examples.

Written self-audits only. The general conjecture is not resolved.

## Two-sided grids with sparse interfaces

[Simple incidence-grid theorem](TWO-SIDED-SPARSE-INTERFACES.md): two partitions with sparse interfaces pack at the exact product, with unequal sizes and no quotient restrictions. [Oriented double slots](ORIENTED-DOUBLE-SLOTS.md) and the [asymmetric extension](ASYMMETRIC-DOUBLE-SLOTS.md) accommodate pieces that exceed the single-slot cap. Written self-audit only, not unrestricted BEC.

## Spectral-host theorem

[Exact packing](EXACT-SPECTRAL-HOSTS.md) holds for the stated growing degree caps when the target's centered adjacency norm is sufficiently small. No lower expansion, codegree, or block-partition hypothesis is required. [Regular obstruction examples](SPECTRAL-TWO-HIT-OBSTRUCTIONS.md) distinguish this from the earlier lower-test approach. Direct written self-audit; unrestricted BEC remains open.

[Upper-cut extension](UPPER-CUT-HOSTS.md): degree-centered upper discrepancy and local neighborhood sparsity suffice, including exact-degree targets with a planted dense defect that violates the norm bound.

[Exceptional dense neighborhoods](EXCEPTIONAL-NEIGHBORHOODS.md) concentrate into small blocks and can be handled under a source-neighborhood alternative. [Attached dense islands](ATTACHED-DENSE-ISLANDS.md) handle arbitrary capped sources when islands have the stated size and attachment constraints. The results leave unrestricted BEC open.

[Island prepacking extensions](ISLAND-PREPACKING.md): Brandt's forest theorem handles oversized disconnected islands; trimmed color classes and within-island swaps handle shorter connected islands; a frugal source coloring or an internal target matching reserve gives simultaneous cases.

[Adaptive reserves](ADAPTIVE-MATCHING-RESERVES.md) trim the source classes by an absolute budget. [Helper repair](ISLAND-HELPER-REPAIR.md) handles rare badly constrained target columns and reduces the matching reserve needed for connected oversized islands.

## Robust asymptotic list packing

[Written theorem and exact-product corollary](ASYMPTOTIC-LIST-PACKING.md): a sparse forbidden board is allowed at fixed residual degree-product slack. In the original exact BEC problem this extends a legal exceptional prepack when the remaining target has a fixed degree gap, without requiring any cut estimate or local neighborhood condition. Direct self-audit only; unrestricted BEC remains open.

## Mixed signed grids

[Neutral-part routing](MIXED-NEUTRAL-GRIDS.md) uses neutral pieces to balance added and removed positions. [Surplus routing](MIXED-SURPLUS-GRIDS.md) drops the neutral-part condition when the total surplus controls the largest signed incidences. Both statements retain the weighted sparse-interface test.

[Concentrated surplus](CONCENTRATED-SURPLUS-GRIDS.md) can evade the global squared-deviation gate by using the whole demand profile. [Bounded deviations](BOUNDED-DEVIATION-GRIDS.md) require no sign-pattern or routing condition in the square-root scale.

[Enlarged nonedge pools](ENLARGED-NONEDGE-POOLS.md) allow exterior degree on the scale of the part order even when a part needs only one pair, given a large complement matching.

## Exact packing with a locally sparse input

[Written theorem](LOCALLY-SPARSE-INPUTS.md): with growing degree caps, it suffices that each nearly full neighborhood in one graph has a fixed positive fraction of missing pairs. There is no local or cut hypothesis on the other graph. The [uniform-board list theorem](UNIFORM-FORBIDDEN-BOARD.md) is the completion input. This includes balanced triangle-free examples and remains a structured result only. Direct written self-audit; no independent review or Lean.

[Fixed product gain](LOCALLY-SPARSE-PRODUCT-GAIN.md): the same local condition permits a fixed multiplicative gain above the BEC product and an arbitrary initial forbidden board of maximum degree o(n). The earlier logarithmic triangle-free theorem is stronger in its stated smaller-degree range.

## Forced nonedge carriers

[Fixed routing can fail](FIXED-DOUBLE-GRID-OBSTRUCTION.md) even for exterior degree one. [Distinct carriers](DISTINCT-FORCED-CARRIERS.md) and [bounded-load carriers](BOUNDED-LOAD-FORCED-CARRIERS.md) route mandatory source pairs without a surplus matching reserve. [Two-sided pins](TWO-SIDED-FORCED-CARRIERS.md) allow mandatory pairs in both graphs, and [sign-free routing](SIGN-FREE-FORCED-CARRIERS.md) removes the neutral-piece requirement at the stated deviation and load scales.

## Beyond the original carrier bounds

[Linear exterior allowances](LINEAR-EXTERIOR-FORCED-CARRIERS.md) follow from bounded exposure per other part even at growing carrier loads. [Opposite-sign corridors](OPPOSITE-SIGN-CARRIERS.md) apply at linear deviations when the stated positive and negative classes are large enough.

## Linear deviations and joint routing

[Small deficits](LINEAR-SURPLUS-SMALL-DEFICITS.md) allow linear surpluses; [nonnegative carriers](NONNEGATIVE-CARRIERS-LINEAR-DEFICITS.md) allow linear deficits when surpluses are small. [Joint routing](JOINT-ROUTING-LINEAR-PROFILES.md) handles arbitrary linear deviation profiles on both sides, with the stated exterior conditions.

## Grid-count offsets

[Oversized grids](OVERSIZED-BASE-GRID.md) remove a common deletion layer. [Undersized grids](UNDERSIZED-CAPACITATED-PAIRS.md) color forced pairs into prescribed capacities. [Mixed quotas](MIXED-UNDERSIZED-QUOTAS.md) allow pieces beneath their nominal cap; [below-grid deletions](UNDERSIZED-BELOW-GRID-PIECES.md) allow pieces even smaller than the opposite grid count under the stated capacity test.

## Mixed axes and recognizable partitions

[Mixed-axis grids](MIXED-AXIS-GRID-CAPACITY.md) allow one oversized and one undersized count under a capacity test. [Near-clique recognition](NEAR-CLIQUE-RECOGNITION.md) derives appropriate pieces from local neighborhood defects, with no input partition or part count.

## Low-degree and bounded-error recognition

[Degree-gap recognition](RECOGNITION-LOW-DEGREE.md) permits arbitrary low-degree populations alongside near-clique high vertices. [Bounded-error recognition](BOUNDED-ERROR-RECOGNITION.md) yields pieces within a constant of their nominal sizes. Combine its oversized-count case with [the undersized-count theorem](BOUNDED-ERROR-UNDERSIZED.md) to treat both same-side count directions without input partitions.

[Count-free bounded-error packing](BOUNDED-ERROR-ALL-COUNTS.md) handles the mixed count directions too. In the recognition corollary neither a partition nor its piece count is prescribed.

## Cap-ratio-free recognition and growing error

[Cap-ratio-free bounded errors](BOUNDED-ERROR-NO-CAP-RATIO.md) balance carrier exterior exposures instead of pin count. [Growing errors](NEAR-CLIQUE-GROWING-ERROR.md) quantify the same exact structured regime when width and exterior degrees grow slowly with the smaller cap.

## Pivot extraction and moderate degrees

[Pivot extraction](PIVOT-RECOGNITION-NO-DEGREE-GAP.md) finds sparse-interface blocks without a degree gap. [Interval flows](INTERVAL-SIMPLE-GRID.md) give simple grids despite bounded oversize. [Moderate-degree packing](MODERATE-DEGREE-NEAR-CLIQUES.md) combines the two with a special-piece pinning argument for exact packing in the stated class.

## Asymmetric grids and half-cap recognition

[Half-cap recognition](HALF-CAP-NEIGHBORHOOD-DEFECT.md) removes the degree gap and moderate-degree fractions below the half-cap neighborhood defect. [Hybrid grids](HYBRID-SURPLUS-PARTS.md) allow unequal structural regimes on the two sides.

[High-defect clique control](HALF-CAP-BAD-CLIQUE-NUMBER.md) allows exceptions to the half-cap bound when their induced clique number is small.

## Sharp pivot oversize and asymmetric recognition

[Sharp pivot oversize](SHARP-PIVOT-OVERSIZE.md) proves the best size limit and a spare complement pair in each oversized piece. [Asymmetric pivot packing](HYBRID-PIVOT-OVERSIZE.md) handles a moderate-degree population on one side and bounded near-regular errors on the other.

## Directional pin balancing

[Directional pin balancing](DIRECTIONAL-PIN-BALANCING.md) removes the source defect-coefficient limit using the earlier pieces' forward cuts.

## Sublinear moderate vertex counts

[Asymmetric cap-scale recognition](ASYMMETRIC-CAP-SCALE-MODERATE.md) needs a fixed surplus of regular pieces. [Two-sided sublinear recognition](TWO-SIDED-SUBLINEAR-MODERATE.md) uses the product of part-count surpluses. [Research chronology](RESEARCH-CHRONOLOGY.md) keeps the detailed historical entries.

## Cap-ratio-free half-cap packing with moderate vertices

[Batch pin balancing](HALF-CAP-UNBALANCED-MODERATE.md) drops cap comparability in the half-cap/moderate hybrid, with a moderate population scaling as the sum of the two caps. Direct written self-audit only. The unrestricted conjecture remains open.

## Balanced source rows

[Balanced deletion](BALANCED-SOURCE-ROWS.md) proves packing at and above the exact threshold for a cap-scale number of balanced capped source rows with small exterior degree, against a target with the stated linear neighborhood-defect bound. No target piece count, minimum degree or moderate population is required.

## Exact asymmetric, mean-deficit, and carrier extensions

[Asymmetric exact packing without a target population condition](ASYMMETRIC-EXACT-NO-POPULATION.md); [Sharp pivot overflow and additive slack](SHARP-PIVOT-OVERFLOW.md); [Two-sided mean-deficit packing](TWO-SIDED-MEAN-DEFICITS.md); [Sharp half-cap recognition and degree cutoffs](SHARP-HALF-CAP-BAD-CLIQUE.md); [Source overflow with distinct capped carriers](CAPPED-CARRIER-OVERFLOW.md); [Shared and underfilled carriers](SHARED-CAP-CARRIERS.md); [Exact packing without target carrier supply](NO-TARGET-CARRIER-SUPPLY.md).

These are structured results at the exact threshold except where the overflow note expressly states additive slack. The final carrier theorem does not assume a supply of neutral target parts. The mean-deficit theorem is a separate two-sided sufficient condition. The half-cap obstruction concerns partition recognition, not nonpacking. Written self-audits only; no independent mathematical review or Lean verification. Unrestricted BEC remains open.

## All part counts, deficits, and fractional interfaces

- [One mean deficit](ONE-MEAN-DEFICIT.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d3caba65a288c533fb24df50f351ebc172b2442b/research/bec-one-mean-deficit.md), blob `1dbfb266b00778c9f6608919926eac9d13d1a36a`
- [Overflow-sensitive simple grid](OVERFLOW-SENSITIVE-SIMPLE-GRID.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/59962c3bea350128d0df87d66d814d6b41a861d2/research/bec-overflow-sensitive-simple-grid.md), blob `ec6d0b3461dc56cd287f499d433a55cba38d8479`
- [Nonnegative counts](NONNEGATIVE-OFFSET-WATERFILL.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/8e579ffe2aecab3baae79788ca77f7de221f82de/research/bec-nonnegative-offset-waterfill.md), blob `daeb358b8eddf0f54738d44e747c4e21faf8c78e`
- [Mixed counts](MIXED-OFFSET-WATERFILL.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/040206b7b6c9b6d3cd9cd7524af7c242573f751e/research/bec-mixed-offset-waterfill.md), blob `1ced01e6e7684e6cef784746b81b644661c16c65`
- [Two undersized counts with dispersed deficits](DOUBLE-NEGATIVE-DISPERSED-DEFICITS.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/adc18829aa335eb729c3a245ca4cc0089c06c820/research/bec-double-negative-dispersed-deficits.md), blob `bfcff9cf3ba4040a890f7808d13da9693eb95510`
- [Bounded interfaces at all counts](BOUNDED-INTERFACE-ALL-COUNTS.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/bfea3ded2da765d77a29122a8ac11811ab4e5480/research/bec-bounded-interface-all-counts.md), blob `3ce55e878d3a109105eb6fccb424a6e6d9361920`
- [Fractional interfaces at all counts](FRACTIONAL-INTERFACE-ALL-COUNTS.md) · [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/3a06b735e50dd324f5c55ebb5bae01a3e5b9e5a4/research/bec-fractional-interface-all-counts.md), blob `696a8a964f3d717c7b5bf00fb1f6af23bb5ea949`

Exact AB−1 for sufficiently large comparable caps, a fixed positive lower part fraction, bounded positive overshoots, and small fractional exterior degrees. No count or underfill-distribution condition. The recognition corollary assumes a two-band degree gap and linear missing pairs in high neighborhoods. Unrestricted BEC remains open. Direct self-audits only; not independently reviewed or Lean-certified.

## Balanced red block palettes

[Balanced block palettes](BALANCED-BLOCK-PALETTES.md). The red graph uses equitable block palettes and bounded cross-block interference; the blue quotient can be arbitrary. This is exact AB−1 under the stated component/partition, residue, and exterior-loading hypotheses, not a full BEC resolution. A [signed residue extension](SIGNED-SMALL-PALETTES.md) handles mixed small and near-full residues with explicitly stated pairing conditions. [Research commit](https://github.com/1337isnot1337/solved-conjectures/blob/4a8604fa3ffc7cbf5a621cbb65aa62c5e85c225f/research/bec-balanced-block-palettes.md), blob ea3ca76f5b26553aab78185bfddf1746aafa5639. Direct self-audit; no independent review, Lean verification, or priority claim. Signed extension: [research source](https://github.com/1337isnot1337/solved-conjectures/blob/1774383d72b6977b7eace2edb07b42a94ed38f85/research/bec-signed-small-palettes.md), blob b940466032ca00ef3d2d040f84c3766928dc6b25. Audit: signed residue cancellation, Hall pairing, random palette degree and incoming-load bounds, and Haxell strong colouring.

## Residue-free red block palettes

[Residue-free block palettes](RESIDUE-FREE-BLOCK-PALETTES.md). Exact AB−1 for comparable caps, bounded red block size relative to the red cap and bounded red exterior degree, and small fractional blue exterior degree. All red block residues are allowed. A [local-dependency refinement](PALETTE-LOCAL-DEPENDENCIES.md) removes the cap-ratio condition. The blue parts still have prescribed full sizes except one short part; this is not a full BEC resolution. [Research commit](https://github.com/1337isnot1337/solved-conjectures/blob/5ed3456bfd9f790e3669885b85ccd652ecc18bf8/research/bec-residue-free-block-palettes.md), blob 6c9e82618209224dcd8da643e90eaac03064d825. Direct self-audit; no independent review, Lean verification, or priority claim. Local-dependency refinement: [immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/f2ee397b48d3657cf70cff25fe9ba43c0c9cdd04/research/bec-block-palettes-local-dependencies.md), blob 70fc4907d0653b641e139ea5ffb0e35f27da339c; independent group variables yield polynomial maximum dependence despite arbitrary order.

## Perturbed blue parts and balanced donors

[Perturbed blue parts and balanced donors](PERTURBED-BLUE-BALANCED-DONORS.md). Exact AB−1 for log(AB)=o(A): B blue parts may have bounded signed size deviations and bounded exterior degree; red has components of order O(B) divisible by B except the unique short residue. The [unit-deviation companion](UNIT-BLUE-DEVIATIONS.md) allows arbitrary red when blue parts of order A−1, A, A+1 have zero exterior degree. These are not a full BEC resolution. [Research commit](https://github.com/1337isnot1337/solved-conjectures/blob/47fbb7d2bf5b27c976cd26384c22830761f8b514/research/bec-perturbed-blue-balanced-donors.md), blob a4342b2c777e494a2ca96985774c645017309deb. Direct self-audit; no independent review, Lean verification, or priority claim. Unit-deviation companion: [immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/67d48eac0e83d9e178636cade5fb5798a95364c8/research/bec-unit-blue-deviations-arbitrary-red.md), blob 1c72925e204c846fc56ff703ebaab15adae06676. Audit: dense colour-board graph, exact saturation and the two Tutte obstruction repairs.

## Paired blue perturbations against arbitrary red

[Paired blue perturbations against arbitrary red](PAIRED-BLUE-PERTURBATIONS.md). Exact AB−1 for arbitrary red and mutually anticomplete blue parts with a paired signed size profile after one short part, under the stated cap separation. This is not a full BEC resolution. [Research commit](https://github.com/1337isnot1337/solved-conjectures/blob/5d5b0c0996314da6866a065eb1ab32c75cab41ac/research/bec-paired-blue-perturbations-arbitrary-red.md), blob cfff67ad0db52b582e72a50b358315a34c3550b8. Direct self-audit; no independent review, Lean verification, or priority claim.

## Forest and larger-kernel phase criteria

- [Rainbow-forest completion](RAINBOW-FOREST-PHASE-COMPLETION.md): the signed clauses can be solved under a strict expansion test even with high-incidence affine components.
- [Larger-kernel block obstructions](LARGER-KERNEL-BLOCK-OBSTRUCTIONS.md): the exact blockwise obstruction for single omissions comes from balanced cliques; other blocks under the local degree bound lift. No independent review or Lean.
- [Weighted coset-block obstructions](WEIGHTED-BLOCK-COSET-OBSTRUCTIONS.md): classifies the obstructions with several forbidden shifts and distinct subgroup fibers across shared vertices.
- [Forest resampling for broad omissions](FOREST-RESAMPLING-BROAD-OMISSIONS.md): a constructive coarse-phase test for several maximizing omission classes per edge and growing shared incidence.
