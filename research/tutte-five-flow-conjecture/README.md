# Tutte’s 5-flow conjecture

Deciding whether a fixed partition of the vertex magnitudes supports a five-flow is NP-complete even on bipartite cubic graphs of arbitrarily large fixed girth and cyclic edge connectivity at least six. The construction preserves the exact count under a finite cover. Every graph in the reduction already admits an unrestricted five-flow. [Hardness of a prescribed partition and exact counting reduction](PRESCRIBED-MAGNITUDE-PARTITION-AND-HYPERGRAPH-COLORING.md).

Every physical five-flow on a cubic graph is recovered from a perfect matching on the tree components of a vertex magnitude cut. Alternating cycles realize all parity changes on a removable family of components. At residual parity rank $`r>0`$, at most $`r-1`$ matching components remain. [All cubic flows from a magnitude cut](ALL-CUBIC-FIVE-FLOWS-BY-MATCHINGS-ON-A-MAGNITUDE-CUT.md).

Matching contractions give an exact signed-coloring test for circuit currents. At density four it has two obstruction types. Above that threshold it reduces to at most 40 times the excess in signed variables. The Petersen graph shows why even testing every matching can miss an existing five-flow. [Circuit currents and their finite core](MATCHING-CIRCUITS-AND-A-LINEAR-SIGNED-GRAPH-CORE.md).

A separate support test uses random wirings of copies of an arbitrary connected shore with a bridgeless cap. A sufficiently small set of feasible traces certifies a bridgeless graph without a five-flow and gives a finite search for the wiring. [Boundary support and random gluing](A-BOUNDARY-SUPPORT-TEST-FOR-BRIDGELESS-GLUINGS.md).

Every shore of a cyclic six-edge cut in a smallest counterexample still contains an odd cycle after deleting any one vertex. Opening one exceptional edge gives two bipartite matching problems. In the harder port distribution, six explicit alternating-path transfers force a smaller four-vertex tree replacement. [One-deletion theorem and exact verifier](ONE-DELETION-CANNOT-BIPARTIZE-A-CYCLIC-SIX-SHORE.md).

Cyclic six-connectivity permits two shores with every balanced boundary trace and linearly many disjoint odd cycles on both sides, yet independent uniform flows agree with probability tending exponentially to zero. [Transfer matrices and the limit of scalar overlap bounds](FULL-SIX-PORT-SUPPORT-WITH-VANISHING-FLOW-AGREEMENT.md).

Every cyclic six-edge cut of a smallest counterexample has an odd cycle on **each** shore. A bipartite shore can instead be tested using one two-tripod closure or three four-vertex tree closures, according to how its six ports are split between its color classes. The argument puts no bound on the oddness of the opposite shore. [Bipartite shores at cyclic width six](BOTH-SHORES-OF-A-MINIMUM-CYCLIC-SIX-CUT-CONTAIN-ODD-CYCLES.md).

One smallest counterexample can be ordered so that every pair in a matching across any prefix cut is exchangeable. Every bridgeless inward pairing of an even subset of that cut also has a five-flow. If a prefix has width k, at least a third of its edges belong to one such matching. A uniform bound on the matching size would give an explicit finite bound on counterexample order. [Simultaneous layout reduction and finite-state bound](EDGE-EXCHANGES-THROUGHOUT-A-VERTEX-LAYOUT.md).

At least two fifths of any matching in the minimum obstruction can be deleted together while keeping the graph connected and bridgeless. Every proper partial matching of the exposed ends admits a five-flow with exactly the unused ends set to zero. Across an extremal prefix cut every full pairing with a same-side pair also admits a five-flow. An abstract example passes all these tests at arbitrarily large size with one actual cubic tree shore. [Removable physical matching and partial reconnections](A-LARGE-MATCHING-CAN-BE-REMOVED-FROM-THE-PHYSICAL-GRAPH.md). [Connected tree shore and the limit of the tests](ARBITRARILY-LARGE-EXCHANGES-WITH-ONE-CUBIC-TREE-SHORE.md).

A cycle using at most two signed current values can carry any prescribed transfer between two of its vertices. This gives a simultaneous repair test on a graph with disjoint cycles contracted. For a circulation with a unique zero in a cubic obstruction, the ordinary vertices off all constant-magnitude cycles must separate the endpoints of that zero edge, even when the endpoints themselves are kept. [Cycle transfers and the separation theorem](ROUTING-FIVE-FLOW-REPAIRS-THROUGH-CYCLES.md).

For each edge of a minimum counterexample, at least one eighteenth of the flows with their unique zero there have two distinct bonds through that edge. In one flow the outward currents on the other crossings are constant and opposite on the two bonds. Either bond of width six must be cyclic. Otherwise both have width at least eleven, and their difference yields a further bond of width at least ten or four vertex-disjoint three-vertex paths with uniformly directed exits. [Two saturated bonds and their crossing regions](TWO-SATURATED-BONDS-THROUGH-EVERY-DEFECT-EDGE.md).

A different flow on the same graph can change the restoration outcome at every pair of marked vertices. On cubic graphs of arbitrarily large girth and cyclic connectivity, one circulation blocks all four residual searches between every pair in a large matching and has no two-value cycle to contract. Another circulation extends every oriented partial rewiring with unit wire currents to an integer four-flow. Both magnitude quotients of the first circulation have linearly many charged sources and sinks. [Construction and finite verification](TWO-CHARGE-QUOTIENTS-CAN-BLOCK-EVERY-MARKED-PAIR.md).

A circular-flow gap on a sufficiently separated deletion core restores every oriented partial matching of its exposed ends by integral cut inequalities. With expansion $`h`$, girth at least $`2m+2`$ and $`h(m+1)\ge2`$, a nonflowable cubic graph has a matching of size at least $`|V|/(8\cdot4^m)`$ for which every nonempty deletion core has circular flow number strictly above $`5-5/[h(m+1)]`$. [Simultaneous separated deletions](CIRCULAR-FLOW-NUMBERS-AFTER-SIMULTANEOUS-SEPARATED-DELETIONS.md).

If a separated deletion core in a hypothetical high-girth counterexample has a circular flow with $`r<5`$, one connected shore in the original graph has expansion below $`(p+1)/(2^{m-\lceil p\rceil}-1)`$ for $`p=r/(5-r)`$ and $`m>\lceil p\rceil`$. The argument counts disjoint branches in the balls around all the exposed ends. For boundedly many deletions and a fixed gap below five this gives, at sufficiently large girth, a finite family of pairs of individually flowable fragments. Its representative sizes have no explicit bound here. [Exponential cut bound](EXPONENTIALLY-SMALL-CUTS-FROM-SEPARATED-FLOW-DELETIONS.md).

A deleted matching can be restored with freely chosen unit directions if all potentially deficient bonds induce compatible splits on its ends. Failure for two wires requires four directed unit-capacity bonds. Cubic examples attain their width bound at arbitrarily large girth even though switching the old orientation gives a four-flow. [Choosing wire directions at tight cuts](FREE-WIRE-DIRECTIONS-AT-TIGHT-CIRCULAR-CUTS.md).

In a smallest counterexample, deleting **any two independent edges** gives a smaller cubic core of circular flow number at least $`9/2`$. Below $`14/3`$, a pair at endpoint distance at least nine must share a cyclic eleven-edge bond that separates both endpoint pairs. At girth seven the local obstruction forces an induced twelve-vertex subdivision of $`K_4`$ with eight external edges. [Two-edge deletion bound and the girth-seven configuration](NINE-HALVES-AFTER-TWO-INDEPENDENT-EDGE-DELETIONS.md).

At cyclic edge connectivity at least ten and girth at least eleven, a circular flow below $`13/3`$ after deleting three edges at pairwise endpoint distance at least ten extends to an integer five-flow with unit currents on all three restored edges, in the same orientation on the surviving edges. Thus no two perfect matchings of a smallest counterexample in this connectivity range can have exactly three common edges so separated. [Three-edge restoration and incompatible cyclic ten-bonds](RESTORING-THREE-SEPARATED-WIRES-AT-CYCLIC-CONNECTIVITY-TEN.md).

At the same girth and cyclic connectivity, two perfect matchings meeting in at most three edges give a five-flow regardless of the distances between those edges. At cyclic connectivity nine, if three edges are common and the graph has no five-flow, each matching meets some cyclic nine-bond only in one common edge. Switching all the even circuits for a fixed common triple gives a bounded system of clauses on at most four switches each in a smallest counterexample. [Three common edges and tight nine-bonds](THREE-COMMON-MATCHING-EDGES-FORCE-A-TIGHT-CYCLIC-NINE-CUT.md).

At cyclic connectivity six, the same matching switches must produce a cyclic cut of width six, seven or nine crossing one or two of the common edges and at most one additional edge of the chosen matching. At connectivity seven a seven- or nine-bond must cross exactly one matching edge. This gives a bounded four-variable test per candidate cut at the full cyclic connectivity of a smallest counterexample. [Small cyclic cuts through a proper part of the three common edges](SMALL-CYCLIC-CUTS-THROUGH-A-PROPER-PART-OF-THREE-COMMON-EDGES.md).

For minimum perfect-matching intersection size $`k\ge4`$, cyclic edge connectivity at least $`5k-5`$ guarantees a five-flow without a separate girth assumption. For $`k=3`$ connectivity eleven suffices. At the borderline the directed flow conditions would force every relative partition of the shared edges except one to occur on a minimum cyclic bond. Girth prevents their simultaneous occurrence. [Five-flow bound for arbitrary matching intersection](A-FIVE-FLOW-BOUND-FOR-ARBITRARILY-MANY-COMMON-MATCHING-EDGES.md).

A two-factor with $`2k`$ odd circuits gives a sufficient five-flow test on a physical graph minor with $`O(k^3)`$ edges. It routes five units per marked terminal with opposite signs on paired marks. At cyclic connectivity at least five, failure forces two minimum terminal cuts whose difference regions each contain exactly one mark, with at most three edges between the regions. If every terminal minimum cut is divisible by five, matroid intersection gives a five-flow for arbitrary oddness. [Routing certificate and the two distinguished terminals](A-POLYNOMIAL-SIZE-ROUTING-CERTIFICATE-IN-THE-ODDNESS.md).

Binary sign identifications in the marked routing problem leave ordinary Euler edges and $`b`$ variables occurring in at least three different equations. When $`b=0`$ the consistent equations give a five-flow. For positive $`b`$ the remaining sign choices have a finite unweighted representative bounded solely in $`b`$. On the same cyclically six-edge-connected graph, one marking gives a five-flow despite failure of rounded submodularity and another marking rejects every sign choice. [Residual orientation theorem and the two markings](ORIENTING-THE-REMAINING-QUARTETS.md).

A connected simple bridgeless cubic graph with girth $`g`$ and edge expansion $`h`$ has a nowhere-zero five-flow whenever $`gh\ge1440`$, independently of its oddness. A local version packs disjoint factor intervals around the marks and permits every balanced terminal sign assignment. It gives at least $`2^{k+c}`$ distinct modular five-flows when the alternating matching components have $`k`$ paths and $`c`$ circuits. [Expansion, girth, and the choice of marks](EXPANSION-AND-GIRTH-FORCE-A-FIVE-FLOW.md).

For a partition into $`r`$ connected unions of factor circuits with protected marks and ports, any failed regional routing exposes a smaller cyclic shore with low normalized width in the original graph. When every region accepts balanced demands, two graphs on $`r`$ vertices and $`O(r^4)`$ edges suffice to test the marked construction. For two such regions, five edges between them suffice for a five-flow. [Gluing five-flows across sparse regions](GLUING-FIVE-FLOWS-ACROSS-SPARSE-REGIONS.md).

A spanning tree meeting at most one fifth of each cut gives a five-flow when balanced regional prescriptions extend. An absolute threshold on connectivity between odd regions suffices, independently of their number. An immersed pairing of odd regions can always be realized by the alternating paths of an actual cubic graph of arbitrary girth. Eight regions joined as $`K_8`$ give a cyclically seven-edge-connected four-flowable example where every marking of the specified two-factor fails. [Thin parity joins and a bounded cyclic bond](THIN-PARITY-JOINS-AND-A-BOUNDED-CYCLIC-BOND.md).

Suppose a subset of the complementary matching meets each odd factor circuit once and avoids the even circuits. A perfect matching test assigns the endpoints to alternating circuits in pairs and constructs a five-flow without an edge-connectivity requirement. The test always succeeds when its physical circuit minor is bridgeless with maximum degree four and every component has an even number of edges. A directed flow test permits any number of changes on a circuit. For a specified heavy matching, that number can be arbitrarily large even at arbitrarily large cyclic connectivity. [Selecting pairs on alternating circuits](SELECTING-TWO-CHANGES-ON-ALTERNATING-CIRCUITS.md).

Substituting bipartite three-port pieces can preserve the exact intersection of every prescribed pair of matchings. If the base has no three-edge-coloring, every choice of two matchings nevertheless fails the one-mark alternating-circuit test. After $`t`$ levels, its extension with multiple marks requires at least $`2t`$ times the minimum intersection, even on five-flowable graphs of oddness two and arbitrarily large girth. These examples have cyclic edge connectivity three. [Simultaneous choice and all-factor obstruction](CHANGING-BOTH-MATCHINGS-ACROSS-THREE-EDGE-CUTS.md).

Fix a deletion bound $`m`$ and a gap $`0<\varepsilon\le1/2`$. Each edge of a smallest counterexample has only boundedly many partners to avoid. Every nonempty set of up to $`m`$ edges avoiding those pairs gives a smaller core with circular flow number in $`[5-\varepsilon,5]`$. One matching of positive density works for all its bounded-size subsets. This follows by bounding the number of small bonds through a single edge from the edge-isoperimetric profile. [Bounded bonds and simultaneous deletion cores](BOUNDED-BONDS-THROUGH-AN-EDGE-AND-SIMULTANEOUS-DELETION-CORES.md).

At every original cyclic connectivity, removing the ends of any edge gives two four-terminal tests. Their minimal obstructions together cover every interior edge. If both have at most $`b`$ edges, the original order is at most $`(4b+10)/3`$. Each obstruction closes to a smaller flowable graph in which the two added edges have equal magnitude in every five-flow. A uniform bound on the obstruction sizes remains open. [Four-terminal reduction and exact covering bound](TWO-FOUR-TERMINAL-OBSTRUCTIONS-COVER-THE-INTERIOR.md).

Each two-wire closure has circular flow number strictly above four. It attains five if the ends of a wire have a common neighbor in the core. A vertex set containing a matched terminal pair spans at most $`2|W|-4`$ core edges, and the whole core has at most $`2|V|-5`$. The larger core yields a simple bridgeless cubic graph with no four-flow on between $`n/2`$ and $`n-2`$ vertices. [Four-flow exclusion and terminal density bounds](FOUR-FLOW-AND-DENSITY-OBSTRUCTIONS-ON-THE-TWO-WIRE-CLOSURE.md).

Each four-terminal core has $`3m\le5v-7`$ and retains at least $`(2v+2)/3`$ original vertices as singletons. If the two tested edge sets overlap on fewer than $`(1-\delta)(n-2)-1`$ edges, their complementary contractions contain $`\Omega_\delta(n/\log n)`$ mutually vertex-disjoint cycles. Contracting any one of these cycles realizes exactly one of the two fixed boundary tuples. [Spanning-tree packing, density, and shared tested edges](THREE-COPIES-OF-THE-EDGES-IN-THE-FOUR-TERMINAL-CORES.md).

For every perfect matching through the removed edge, at least one four-terminal core retains all crossing edges of an odd cyclic bond of the original graph, all in that matching. Both cores retain such a bond if the endpoints of the removed edge belong to different circuits of the complementary 2-factor. The proof gives an exact parity test for extending a binary circulation after simultaneous contractions. [Odd matching bonds in the original graph](ODD-MATCHING-BONDS-SURVIVE-FOUR-TERMINAL-CONTRACTION.md).

Either contracted four-terminal core on its own has at most $`C\,10^g`$ edges if it embeds in Euler genus $`g`$, with an absolute computable $`C`$. Thus only finitely many cores occur at each fixed positive Euler genus. The proof bounds the narrow annuli in a surface decomposition by lifting their cuts to the original cubic graph. [Order of four-terminal cores in bounded genus](BOUNDED-GENUS-FOUR-TERMINAL-CORES-HAVE-BOUNDED-ORDER.md).

Every four-terminal core is nonplanar. For any such core with at least $`(3n-10)/4`$ edges, lifting face boundaries gives $`7n\le1760g-1150`$. Its Euler genus is at least two, excluding the projective plane as well. [Face counts and the linear genus bound for a large core](LINEAR-GENUS-BOUND-FOR-A-LARGE-FOUR-TERMINAL-CORE.md).

One positive-density matching also keeps every bounded deletion core cyclically six-edge-connected and of girth at least eleven. For original cyclic connectivity six through eleven, every minimum cyclic cut survives with the same crossing edges and owners. For sufficiently large order, one shore contains arbitrarily many disjoint packets sharing one actual boundary tuple and fixed exterior flow for every nonempty union of deletions. Contracting the untested interior edges produces a two-vertex-connected obstruction of girth at least five with four to eleven vertices of nonzero prescribed divergence. Each induced subgraph on at least two vertices has at most twice its vertex count minus three edges. A uniform order bound for these obstructions would bound the order of a smallest counterexample in this connectivity range. [Stable minimum cuts and a common physical boundary](PRESERVING-THE-MINIMUM-CYCLIC-CUTS-OF-NEAR-FIVE-CORES.md).

For any graph and any three prescribed edges, if the double covers shifting each pair admit five-flows, the cover shifting all three does too. This classifies every double cover supported on a minimum cyclic cut of size six or seven in a counterexample chosen first by order and then by cyclic connectivity. [Three-edge cover theorem and exact tensor calculation](FIVE-FLOWS-ON-THREE-EDGE-DOUBLE-COVERS.md).

For the same choice of counterexample, both alternative reconnections of two disjoint edges admit five-flows whenever the edges occur on a common bond of size at most $`p+1`$, where $`p`$ is the cyclic edge connectivity. This includes all pairs at endpoint distance at most $`\max(10,p-2)`$. Wherever a positive exchange coefficient meets a zero coefficient at a cubic vertex away from the fixed edge, the alternative wirings attain circular flow number exactly five and force equality of two edge currents. [Physical edge exchanges and their support](EDGE-EXCHANGES-ON-SHORT-BONDS-AND-AT-ZERO-BOUNDARIES.md).

With nine uncut edges, a smallest counterexample must have a cyclic cut of size at most nine or a cyclic **eleven-edge** cut whose inside meets exactly four uncut edges. Six distinct eleven-edge cuts are necessary when the nine uncut edges have disjoint cross-neighbor sets and the smaller cyclic cuts are absent. Each eleven-cut is a bond whose two shores have disjoint boundary supports of at least 45 projective types each. [Uncrossing the paired Hall witnesses](UNCROSSING-THE-TWELVE-EDGE-HALL-CUTS.md).

Every feasible cubic cap on eleven labeled ports with at most eleven ordinary vertices meets each of two disjoint sets of boundary types at least four times. Separate cap-extension tests on the two shores therefore permit disjoint abstract supports. [Cap support bound and partition proof](DISJOINT-SUPPORTS-PASS-EVERY-SMALL-ELEVEN-PORT-CAP.md).

A cyclic eleven-cut has at least 109 vertices on each leafless shore and 111 on a shore with a leaf. Minimality forces each shore to extend through every feasible cap of order at most 107, or 109 when the removed shore has a leaf, subject to the exact condition on the retained leaf's two ports. [Girth bounds and compulsory cap tests](ELEVEN-PORT-SHORE-ORDERS-AND-COMPULSORY-CAPS.md).

A smallest shore of a minimum cyclic cut of size six through eleven has connected interior after all port owners are deleted. At ten or eleven ports the resulting physical vertex relations exclude every five-parameter obstruction having at most ten ordinary-edge directions. The bound of eleven is sharp for the finite incidence conditions. The connected-interior result also holds at any cyclic connectivity below the girth. On an arbitrary marked eleven-cut a scalar projection supported on just one ordinary direction also faces a girth obstruction. [Connected interior and direction count](THE-UNMARKED-INTERIOR-OF-A-MINIMUM-CYCLIC-SHORE.md). [One-direction projections](ONE-DIRECTION-PROJECTIONS-AT-AN-ELEVEN-EDGE-CUT.md).

By switching on disjoint pairs and triples of marked edges, both shores admit simultaneous partial flows on the original cut. A five-parameter obstruction needs at least nine distinct ordinary-edge directions, and a four-parameter obstruction needs at least eight. The same construction tests additional changes of the currents using at most 256 vertex equations. [Marked partial flows, sharp finite covers and vertex equations](COMPATIBLE-PARTIAL-FLOWS-ON-EVERY-MARKED-CUT-BLOCK.md).

The eleven ordinary directions can occur at a unique minimum cyclic ten- or eleven-cut of arbitrarily large girth, with arbitrarily many vertex-disjoint odd cycles on each shore. On the constructed graphs, every rule assigning a scalar to each vector value fails to give a nowhere-zero flow from the prescribed circulation. An independent edge coloring supplies a four-flow. [Realization and scalar obstruction](REALIZING-BLOCK-FLOW-DIRECTIONS-AT-A-UNIQUE-CYCLIC-CUT.md).

Across the allowed one-vertex caps on an eleven-cut, at most 222 normalized flows per shore can realize equal sums at all eleven labels. When both shores are leafless, equal sums occur at every sufficiently large power. In a separate cubic graph complete residue histograms agree at every power from two onward while a prescribed boundary parity prevents single-copy gluing for all internal currents. Gluing on minimum cyclic eleven-cuts remains open. [Common mean currents](COMMON-MEAN-CURRENTS-ACROSS-ELEVEN-PORT-CAP-SECTIONS.md). [Three prescribed groups and two-sheet descent](TWO-COPY-HISTOGRAMS-AND-ODD-BLOCK-CAPS.md). [All large powers and the single-copy obstruction](ALL-LARGE-POWERS-OF-THE-ELEVEN-PORT-CONTRACTION.md).

For the same eleven-cut, an even collection of at most 6,983,120 normalized flows per shore matches the counts of each of the four residues at every physical port. Bijections matching equal residues then give a five-flow on a finite cover of the graph. [Five-port identity and full residue counts](MATCHING-ALL-FOUR-RESIDUE-COUNTS-AT-EVERY-PORT.md).

Among smallest counterexamples, choose one with minimum cyclic connectivity. On any minimum cyclic cut, one flow on each shore can agree on all but any two prescribed labels. Every distinct pair of assignments at those two labels having the same sum modulo five occurs equally often. Swapping any two cut edges gives a flowable wiring. A unit correction forces a bond of size one modulo five. On an eleven-cut, such a bond of size below eleven isolates a four-vertex path. On eleven labels at least 55/96 of all wirings admit a five-flow. At exactly fourteen flowable transposition neighbors, every five-flow of that wiring has identical current at two distinct cut labels and its circular flow number is exactly five. [Two-label exchanges and exact cover counts](TWO-LABEL-EXCHANGES-AT-A-MINIMUM-CYCLIC-CUT.md). [Uniform three-label currents and exact-five wirings](UNIFORM-THREE-LABEL-CURRENTS-AND-EXACT-FIVE-WIRINGS.md).

For actual flows through a common pair-and-triple cap, a single integral max-flow test decides whether their ordinary integer divergences admit a gluing. Failure after rescaling gives a directed residual cut of capacity at most seven, or six for distinct exceptional positions. The two ordinary shore cuts separate a positive and a negative port in the same cap block. [Residual cut and sharp discrepancy bounds](A-SYNCHRONIZED-RESIDUAL-CUT-ON-BOTH-ELEVEN-PORT-SHORES.md).

For fixed integer divergences on either shore, all terminal cut capacities are ranks of submatrices of a single finite-field matrix. At eleven ports two 33-by-33 matrices suffice to test whether the two specified sections glue. [Terminal matrix construction and rank test](TERMINAL-MATRICES-FOR-FIXED-INTEGER-FLOW-DIVERGENCES.md).

For two such sections, a single 14-by-14 determinant detects an eleven-port gluing. Its generic rank defect is exactly half the least total absolute discrepancy between achievable boundary currents. Averaging the squared determinant over independent slot phases gives a positive coefficient precisely for each shared physical trace. [Optimal boundary agreement and positive contraction](ONE-DETERMINANT-FOR-OPTIMAL-BOUNDARY-AGREEMENT.md).

Positive cross currents of integer sum five at unmarked vertices have an exact matching test with at most $`12k`$ terminal columns for $`k`$ uncut matching edges. In the nine-edge equality case, for every three defects with disjoint cross-neighbor sets, a counterexample must have a cyclic cut of size at most nine or a marked cut of size eleven or twelve with prescribed defects on its shores. In the absence of the smaller cuts, at least three distinct marked cuts are required. [Capacitated matching and marked cuts](CAPACITATED-BIPARTITE-FLOW-AND-MARKED-SEPARATORS.md).

In the nine-uncut-edge equality case, either all 84 triples of uncut edges extend to perfect matchings, or a failed triple yields a cyclic cut of size six, seven or nine with marked edges specified on both sides. When all triples extend, the six complementary paths realize 5,376 different choices of unmatched terminals in the bipartite cross graph. [Hall cuts and complementary path matchings](NINE-UNCUT-EDGES-FORCE-TERMINAL-MATCHINGS.md).

For a maximum cut leaving $`k`$ uncut edges in a cyclically six-edge-connected simple cubic graph of oddness $`\omega`$, the cross graph packs at most $`7(2k-3\omega)/4`$ edge-disjoint paths between opposite sets of uncut ends when each end is used at most once. A minimum path separator gives an edge cut in the original graph with at most that many edges. The same bound holds separately for the number of ends on the wrong side. A smallest counterexample cannot have $`k=10`$. At $`k=9`$, every maximum cut puts all uncut edges in one shore and every 2-factor has exactly six odd circuits. At $`k=11`$ a split of four and seven forces a cyclic six- or seven-edge cut. [Matching and separator proof](MATCHING-ODDNESS-AND-MAXIMUM-CUT-TERMINAL-PATHS.md).

The [cubic private-witness bound](CUBIC-EVALUATIONS-RECOVER-THE-PRIVATE-EDGE-FORESTS.md) gives $`|V|\le1+\binom{r+2}{3}`$ if the private witnesses of one spanning tree lie in an $`r`$-dimensional circulation space. The girth bound forces rank at least nine for witnesses on the edge-rooted depth-five tree around every edge of a minimum counterexample. A three-dimensional space in the Petersen graph attains the maximum even order at rank three. A universal rank bound remains open.

If an unmarked edge depends on at most two flow adjustments, each shared edge forbids an affine matching between the available shifts. When every parameter has at least as many available shifts as incident constraints, every connected obstruction is a cactus. Three available shifts per parameter suffice for a simultaneous nowhere-zero flow under that degree condition. [Classification and proof](THREE-CONSTRAINT-SIMULTANEOUS-CYCLE-SHIFTS.md).

**Active research: tensor nonvanishing.** The [contraction note](FOURIER-LOOPS.md) expresses the 5-flow count as the closed contraction of one explicit four-dimensional real tensor. It proves that the entire section with no branching vertices is strictly positive, by a sphere integral, and gives an exact expansion and arithmetic certificates for the remaining sections. The target is a theorem preventing their complete cancellation on every bridgeless cubic graph. The general theorem is unresolved. [Tracking issue #362](https://github.com/1337isnot1337/solved-conjectures/issues/362)

A [cycle-packet theorem](CYCLE-PACKET-POSITIVITY.md) groups all binary
first-coordinate sectors on the cycles complementary to a perfect matching.
The resulting packet is an average of modular signed-flow counts and is
strictly positive in the cyclically six-connected class, by an explicit
signing construction. Individual sectors can be negative even in an
infinite bridgeless family. The other packets are signed Fourier
coefficients; controlling their total cancellation remains open.

A [girth-twelve activity estimate](FOURIER-LOOPS.md#5-decay-of-individual-loop-activities-at-girth-twelve)
bounds every branching loop component by $`a^{n_3}b^{n_2}`$ with
$`a,b\lt1`$, including the degree-two subdivision cost. It uses an
exact rational matching-polynomial certificate. Controlling the full
signed sum over these components remains necessary.

The [four-port channel calculation](ARITHMETIC-CHANNELS.md) classifies all zero pairings of nonzero nonnegative invariant four-port tensors: only three explicit complementary pairs occur. It also isolates a primitive channel of norm 20, providing a local object for tracking higher arithmetic residues.

The [full pole-deletion response](FULL-FOUR-PORT-RESPONSE.md) retains zero boundary values at an original minimum with both poles reversed. Positive zero and axis sectors distinguish its full tensor from the bridge channel. Its physical affine covers have only four parallel direction pairs, and every internal edge is essential in at least one mixed-ratio cover. No small-cut or order bound follows. The [coupled private-flow normalization](COUPLED-PRIVATE-FLOW-SUPPORTS.md) uses an actual agreement-boundary patch to make all six projective supports connected and bridgeless, starting from two flows with prescribed single zero edges. The primary-objective and order questions remain open. The [three-private-flow theorem](THREE-PRIVATE-FLOW-NORMALIZATION.md) extends this to one independent triple with all fifteen coordinate-pencil supports connected and bridgeless, using a global pair maximum and a reverse reference copy. The sixteen fully mixed projective states remain uncontrolled. A separate [global private-flow family](GLOBAL-PRIVATE-FLOW-FAMILY.md) maximizes all pairwise agreement scores to normalize every pair pencil among one private witness per original edge; it does not inherit the designated-pair maximum or bound family rank or graph order.

For any full private family, the [homogeneous-row theorem](HOMOGENEOUS-PRIVATE-ROW-FOREST.md) proves that vertices with one common nonzero row type induce a forest and number at most $`n/2+1`$. At least $`n/2-1`$ vertices have multiple types; an upper bound on this mixed region remains open.

The [endpoint-prescribed continuation](ENDPOINT-PRESCRIBED-PRIVATE-FAMILIES.md) retains arbitrary endpoint currents while normalizing every pair pencil. A chosen unsigned incidence matrix then forces each reference's nonincident disagreement matrix to have rank at least $`n/2`$. This gives a distributed mismatch obstruction, not a zero-repair exchange or order bound.

The [alternating completion](DISJOINT-CYCLE-SKEW-COMPLETIONS.md) supplies compatible nonzero endpoint rows for an actual private family and identifies every alternating variation preserving them as a sum of wedges of vertex-disjoint physical cycles. The integral lifting and published generator theorem's connectivity hypothesis are proved for the original graph. Simultaneous nonvanishing at disjoint edge pairs and a physical flow return remain open.

The [anchored private-support restriction](ANCHORED-PRIVATE-SUPPORT-RESTRICTION.md)
keeps an actual corrected current and every private-edge witness. Its
common support is connected and bridgeless; nonpole degree-two chains
have at most four edges. All four-chain interiors can be removed
simultaneously, with an exact induced affine-boundary lifting rule and
every unused attachment retained. Iteration leaves chains of length at
most three, but the higher-degree core and its new boundary are not bounded.

The [pair-supported critical restriction](PAIR-SUPPORTED-CRITICAL-RESTRICTION.md)
first constructs every nonzero pair-error response by a literal smaller
simple cubic reconnection. Adding these responses to the common support
makes the same induced four-chain deletion preserve full vertex-identification
criticality of the pushed affine boundary. The terminal core order and the
original weak-set objective remain uncontrolled.

The [two-cut original-source continuation](TWO-CUT-ORIGINAL-SOURCE-COMPRESSION.md)
gives an induced full-criticality restriction at every nontrivial two-edge
common-support cut, with an exact magnitude-two lift to the original
corrected-allocation class. It retains the complete exterior negative-family
weights and flexible-edge costs. A two-state pole-free exterior also has an
exact three-edge charged-path replacement and an original-minimum baseline
under its physical return. The two fresh vertices introduce a stated
pair-response obstruction; no favorable cost or core-order bound is proved.

The [internal-release and selected-transport continuation](INTERNAL-RELEASE-AND-ORIGINAL-PAIR-ROWS.md)
retains the full two-state response after releasing all internal physical
edges. A closest opposite state admits exact simultaneous selected transport.
In the equal-sum two-unit case it yields one connected transfer core and two
original pair references with a common entire exterior. Their complete
negative families are disjoint with strict opposite selected-count changes;
the common exterior change still prevents a minimum-descent conclusion.

An [explicit unbounded family](UNBOUNDED-TWO-STATE-CHANGE-CORES.md) shows
that the local two-state, cubic-incidence and bounded-subflow constraints
alone do not bound connected transfer cores; the full critical private
family and original minimum are not supplied by these examples.
The [midpoint-zero and private-cycle continuation](MIDPOINT-ZEROS-AND-PRIVATE-CYCLE-RANK.md)
examines additional constraints from actual private responses. Simultaneous
midpoint repair remains open.
The [affine midpoint cover and six-edge bound](MIDPOINT-AFFINE-COVER-AND-SIX-EDGE-BOUND.md)
uses the actual private rows and the original cubic, cyclic-connectivity
and girth constraints: an induced two-state branch is one physical edge
or has at least six nonzero internal midpoint edges. Equality gives an
original cyclic six-edge cut. This is not a bound on the branch order.

The [saturated-forest continuation](SATURATED-FOREST-AND-LIST-FLOW-CORE.md)
contracts such a forest to a smaller simple cubic graph with exact
edge lists and every private witness retained. A single nonzero tree
is impossible. In the six-edge equality case, the residual induced
shore is cyclic and has an original cut of size six, seven or nine;
the remaining list-flow obstruction is unresolved. Its
[six-deficit continuation](SATURATED-FOREST-AND-LIST-FLOW-CORE.md#7-the-six-forbidden-values-retain-their-physical-placement)
proves that every individual cut admits every net residue, and the
entire deficient support is a forest or one five- or six-cycle. An
exact small countermodel shows that full cut feasibility and every
private witness alone do not imply list repair; it violates the
actual weighted girth restriction.
The [inflation construction](SATURATED-FOREST-AND-LIST-FLOW-CORE.md#11-explicit-cubic-blocks-of-arbitrarily-high-girth)
also gives arbitrarily high-girth examples with six deficits on a
two-star forest and full cut feasibility. They lack internal
zero-private witnesses and have a center adjacency excluded by the
actual source. The actual private family instead forces list flow
after every nonempty contraction of unmarked edges; no repair theorem
or core-order bound follows yet.
The [scalar-anchored private family](SCALAR-ANCHORED-LIST-PRIVATE-COMPONENTS.md)
uses one ordinary nowhere-zero reference flow without discarding
the lists. Across its four scalar pencils, each private witness
has at most two extra support components in the six-deficit case.
At least two fixed pencils are connected for every unmarked private
edge and contain fixed marked roots. Component sizes remain unbounded
by this argument.

The [residual-cut diagnostic](RESIDUAL-CUTS-AND-GLOBAL-LIST-REPAIR.md)
constructs cubic graphs of arbitrarily high girth and cyclic
edge-connectivity with six forbidden values on three disjoint
two-edge stars. All scalars of one reference and all three single-cycle
repairs at its sole violated edge can fail while an explicit different
flow repairs every list. These cuts and scalar counts therefore leave
the full absent-list/private-family hypothesis essential.

The [five-port classification](FIVE-PORT-NONVANISHING.md) gives the corresponding complete orthogonality criterion at five ports. It proves that the five-cycle tensor pairs positively with every nonzero nonnegative tensor in that boundary space. The six-port graph-realizability step remains unresolved.

The [path-face calculation](GRAPHIC-PATH-FACE.md) gives a positive decomposition of the six-port tensors annihilated by a four-vertex path. It forces the number of flows with one prescribed zero edge in a smallest counterexample to be divisible by 144. An exact seven-port example shows that partition-space integrality and positivity alone do not continue this divisibility argument; the missing restriction concerns connected graph realizations.

The [tensor-section checkpoint](TENSOR-SECTIONS.md) gives a complete cycle-parity test for each edge-magnitude section in a cubic graph, with exact checks on all sections of the Petersen graph. It also checks the earlier witnesses against 1,860 labeled theta fragments. The universal existence of a successful section remains open.

Its [local histogram calculation](TENSOR-SECTIONS.md#local-histogram-trades-are-complete-scalar-packets)
shows that every integer trade moves complete four-scalar packets:
three replicas permit only local row relabeling, while four replicas
using every nonzero value on every edge are globally scalar multiples.
For five replicas, a [thirty-vertex transport graph](TENSOR-SECTIONS.md#five-replicas-give-a-finite-packet-transport-graph)
gives an exact cycle-holonomy test for extracting their remaining local
packets, with positive cases and a precise graphical limit. It supplies
no unconditional core-size bound.

For every odd cycle of length $`2r+1\ge5`$, the [injective cycle section](TENSOR-SECTIONS.md#a-uniformly-injective-section-of-every-odd-cycle) also has [no zero output row](TENSOR-SECTIONS.md#every-output-row-has-a-nonzero-extension), with each row sum at least $`2^{r-1}`$.

An [exact-count classification](TENSOR-SECTIONS.md#exact-count-one-five-port-tensors-force-a-star)
shows that a five-pole with exactly one extension of every balanced
nonzero boundary must be a subdivided star. It excludes a specific
nonlinear deterministic tensor despite its positive decomposition
into two graph tensors. The general weighted and support-only
realization problem, and the five-flow core problem, remain open.
Its [multiplicity-two extension](TENSOR-SECTIONS.md#constant-multiplicity-two-is-impossible)
also excludes a constant count of two, with a reproducible exact
certificate on two four-vertex kernels. Constant count three is possible;
the classification does not extend to arbitrary positive weights.

For the selected nonlinear response with arbitrary positive counts,
a [marked two-cut reduction](TENSOR-SECTIONS.md#marked-two-cuts-reduce-the-selected-nonlinear-response)
preserves the joint boundary and marked value. It excludes a
$`12\mid345`$ cut and replaces port-free or single-port-two pieces
by wires or a cubic vertex. Its linear-coordinate conclusion uses
the full flow space; the remaining block has no established size bound.

A [four-flow criterion](TENSOR-SECTIONS.md#four-flowable-graphs-have-no-nonphysical-absolute-pair)
shows that universal equality of two squared five-flow values forces a
physical two-cut whenever the graph admits a nowhere-zero $4$-flow.
Consequently the five-star closure of any realization of the selected
nonlinear response has no nowhere-zero $4$-flow. The remaining
non-four-flowable cores are not excluded.
A [small-cut replacement](TENSOR-SECTIONS.md#small-cuts-reduce-the-selected-response)
also preserves the full joint response, relocating the mark when
needed. A common minimum has a three-edge-connected five-star closure
whose only three-cuts are cubic-vertex stars. No bound on the
remaining order is proved.

A [residual-component certificate](TENSOR-SECTIONS.md#residual-components-give-conditional-cut-certificates)
places a cyclic absolute pair on an internal two-cut. If its component
is a source or sink, global nonphysicality forces at least ten external
edges; the selected response's zero-sum regime raises this to fifteen.
The all-one boundary shows that the marked spoke need not be cyclic.
No terminality or response-preserving replacement follows.

On the specific slice $`x_2=2x_1`$, an
[anchored-cut argument](TENSOR-SECTIONS.md#one-boundary-slice-forces-anchored-residual-cuts)
always gives a cut of size $`3,8,13,\ldots`$ through each mark and
avoiding the other. Size three isolates a cubic endpoint with the
marked edge in the minority position. These exceptions and the
absence of a full-response replacement remain unresolved.

For loopless cubic, 3-edge-connected graphs, its [graphic cut-exchange lemma](TENSOR-SECTIONS.md#a-graphic-cut-exchange-outside-residuals-zero-through-two) proves that a maximal feasible balanced-valuation set can swap in any excluded vertex outside all shores of residual at most two. This preserves cardinality; augmentation through the remaining low-residual shores is unresolved.

For an original minimum counterexample, a [single-unit cut obstruction](ONE-UNIT-CUT-OBSTRUCTION.md)
uses a private integer flow to give a bisection with every residual at least
$`-1`$. Its negative shores uncross simultaneously. The two endpoint
residual-four cores in the same witness have residual-zero intersection,
residual-five union, and only the deleted edge between their difference
regions. Monochromatic components are trees on at most four vertices.
Its prescribed-pair extension uses balanced splitting and an integer lift
with one specified edge value to localize a unit deficit between any ordered
pair, with the endpoint colours fixed. These witnesses may differ elsewhere;
the simultaneous two-core identity retains its original adjacent witness.
Contracting the zero-residual region creates demand zero; preserving the
original allowed demands and the complete charged response remains the
augmentation problem. No width or order bound follows yet.

A [colour-changing core exchange](COLOUR-CHANGING-CORE-EXCHANGE.md) swaps the
ends of an edge joining the common negative core to the exterior of every
negative shore. It preserves the one-unit residual bound and identifies
the complete new negative family. In an extremal edge-supported bisection,
every such edge has at most two monochromatic incidences at its endpoints.
Each nonempty exchanged zero-residual barrier is a monochromatic
three-vertex path or has a cut of size at least ten; eliminating these
barriers remains open. A [grouped cycle exchange](COLOUR-CHANGING-CORE-EXCHANGE.md#5-a-grouped-cycle-exchange-forces-a-linear-supporting-forest)
would eliminate every negative shore at once. Hence the edges between
the common core and the exterior of every negative shore form a linear
forest, without an extremal assumption. Minimizing monochromatic edges
over **all** unit-defect bisections then [bounds each supporting path
by five vertices](BOUNDED-SUPPORT-PATHS.md). Balanced path flips stay in
that larger class, and a leaf-removal identity rules out a longer path
at its minimum. The forest may be empty; its number of components and
the orders of the negative regions remain open.

A [middle-region residual path](MIDDLE-REGION-RESIDUAL-EXCHANGE.md) can
connect several colour swaps through vertices whose colours stay fixed.
It remains in the all-unit-defect class and gives exact identities for
every old and new negative shore, together with a monochromatic-cost test.
If no path exists, its blocking cut avoids every negative-cut interface;
the stated boundary endpoint choices force size at least eight. This
tracks ordinary residual augmentation without proving an improving path
or bounding the remaining regions.

A [global interface exchange](GLOBAL-NEGATIVE-INTERFACE-FOREST.md) then
acts on the union of **all** negative-cut boundaries. This graph has maximum
degree two, and flipping all its cycle components simultaneously removes
exactly the old negative shores that cross them. The resulting physical
interface is a nonempty linear forest. Its path count and orders remain
unbounded; minimizing the negative family is distinct from the preceding
monochromatic-edge optimization.
Its [saturated-cycle extension](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#5-saturated-cycles-force-interface-edges-to-be-bridges)
makes every interface edge a bridge in the entire saturated graph at a
family minimum. A general cycle packet shrinks the family if its lost
flexible arcs all have directed bypasses after the update; every new
negative shore witnesses a failed bypass. Such a packet is not proved
to exist, and no remaining core parameter is bounded by this criterion.

A separate [middle-first weighted-pool theorem](WEIGHTED-MIDDLE-POOL-RETURN.md) retains the full physical allocation and complete negative family. It proves $`t_1+h\ge3`$ for every connected middle island, where $`t_1`$ counts one-port terminals and $`h`$ is its induced cycle rank. A fixed physical elimination order supplies a nonzero weighted moment for the entire internal pool; a sharper cactus certificate is also retained. The residual cycle rank and original order remain unbounded.

A [secondary allocation minimum](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum)
makes the flexible graph a forest whose only possible branching vertices
are the two poles. An exact graphic-closure test on the updated flexible
edges supplies the simultaneous bypasses; existence of a qualifying
packet remains open.
A [flexible-leaf certificate](FLEXIBLE-LEAF-PACKET-CERTIFICATE.md)
reduces that closure test to paths and cycles, except for at most two
components containing poles. An interface-crossing connector cycle must
contain odd flexible paths of both leaf colours; a legal qualifying
packet is still not proved to exist. A
[matching-barrier projection](LEAF-MATCHING-BARRIERS.md) identifies
undirected connector cycles with allowed perfect-matching edges. A
forbidden edge forces a projected cut of size at most two; its literal
lift retains the omitted saturated boundary, which is not bounded.
Pole-free connector paths and directed completion remain separate gates.
A [routing and selection criterion](CONNECTOR-ROUTING-AND-SELECTION.md)
completes a physical cover of all pole-free flexible leaves with at most
six open chains. After discarding those chains, an exact implication test
decides whether a specified cycle belongs to a closure-certified subpacket.
This is a conditional completion theorem; a successful selection,
chain lengths and the remaining core are not controlled.
A [choice of the correction poles](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md)
removes all flexible branching at the full joint minimum. Each pole
component is isolated or a monochromatic edge, and the same physical
cover hypothesis then leaves at most two open chains.
A [physical-deficiency obstruction](PHYSICAL-LEAF-DEFICIENCY.md) now
excludes that full cover at this minimum: it would give a five-flow
through oddness at most two or two original perfect matchings whose
intersection has size two. The unmatched count is even and at least
two, but has no upper bound. The incomplete-cover routing formulas
retain that cost; chain lengths and a closure-certified interface
packet remain open.
The [near-cover response](NEAR-COVER-MATCHING-RESPONSE.md) gives two
ordinary matchings with exact deficiencies. For reversed poles and
two unmatched leaves, a complementary minimum two-factor has six
odd circuits, each with one specified marker, for every independent
even-component alternation; a cyclic cut of size six to eleven
separates two of them. No upper deficiency or core bound follows.
Two [allocation-exchange families](LEAF-DEFICIENCY-EXCHANGES.md)
preserve both GI12 objectives. A specified two-edge pole transport
replaces one physical leaf and reduces deficiency by two under an
explicit incidence condition. Every perfect matching among balanced
flexible pairs is also admissible, giving an exact joint matching
problem with fixed external incidences. An improving choice is not
proved to exist.
A [refinement of the pole choice](POLE-REVERSAL-SURPLUS-EXCLUSION.md)
minimizes deficiency and then maximizes the number of flexible pole
edges. Under the same specified reversal hypothesis, its discarded
leaf and the old pole's leaf neighbors avoid the relevant surplus
paths; neither a reversal nor a deficiency bound is forced.
A [three-edge pole comparison](THREE-EDGE-POLE-MATCHING-COMPARISON.md)
computes the change for a route replacing two leaves. An exact
component-incidence matching gives its deficiency change; at the
refined minimum this rank is smaller than the deletion loss. The
needed incidence and the opposite-colour relay remain unresolved.
An [internal matching constraint](INTERNAL-MATCHING-FOREST-OBSTRUCTION.md)
permits every perfect matching replacement of the saturated edges
between ordinary internal flexible vertices, while preserving all four
objectives. Each resulting flexible graph must remain a forest, giving
an exact Hall obstruction for any proposed cycle, including its frozen
exterior paths. No small-cut or improving-choice conclusion follows.
A [conditional internal flow return](INTERNAL-REMATCHING-FLOW-RETURN.md)
uses a further physical Hall matching to make all flexible paths even,
which gives a five-flow on the original graph. The exact Hall and frozen
path-parity obstructions remain. A subsequent
[saturated-cycle exclusion](SATURATED-CYCLE-CLEAN-CASE-EXCLUSION.md)
rules out the clean case with all internal saturated partners internal:
a simultaneous cycle flip and pole-aware normalization strictly reduce
the flexible count while preserving the negative family. The remaining
physical incidence debt is at least two, with no upper bound.
A [pole-accessible matching region](POLE-ACCESSIBLE-INTERNAL-MATCHING.md)
has a more restricted form under a specified starting-port hypothesis:
it is an outward tree or has one directed cycle with outward trees.
There is at most one alternating-cycle rematching choice affecting the
entry vertex. The actual physical exits and region order remain unbounded.
A [matched-corridor and cycle exchange](MATCHED-FLEXIBLE-CORRIDOR-EXCHANGES.md)
includes whole opposite-color flexible relays. One maximum physical
leaf matching supplies the connectors and endpoint exposures: zero cost
is excluded for an even terminal component, while an odd terminal one
permits an exact pole relocation. Qualifying zero-cost cycles preserve
all four objectives and the same physical flexible-plus-matching graph,
even under simultaneous switches. A useful corridor or improving state
is still not forced.
A [compatible-chain criterion](COMPATIBLE-CYCLE-STATE-CHAINS.md)
treats every simultaneous cycle setting in one auxiliary graph of maximum
degree two. At most $`u`$ forced chains can yield matching augmentations;
each must use one consistent bit per cycle. Their conflict witnesses
certify all settings without bounding $`u`$, chain lengths or original
physical exits.
A [directed cycle-state packet](DIRECTED-CYCLE-STATE-PACKETS.md) preserves
the entire negative family on every root-free auxiliary cycle, excluding
the interface there. Retained interface edges are bridges or lie on at
most $`u/2`$ root-containing cycle components. An exact exterior-pair
cost holds in every state; equality gives a colour-changing exchange
preserving all four objectives and the physical flexible-plus-matching
graph. No useful equality or bound on the remaining exits is forced.
A [finite wire-response core](FINITE-WIRE-RESPONSE-CORE.md), conditional
on both poles being reversed, retains at most $`3u/2+4`$ graph vertices
and compresses every latent closed-wire constraint in the specified
wire sector to an explicit bound depending only on $`u`$. The quotient
preserves the full open-wire support and literal core equations.
It does not bound $`u`$ or cover nonzero current exchange between wires;
the masked crossing support cannot itself be an ordinary four-port
graph tensor, so no original-graph minimality return is inferred.
A [physical wire-exchange graph](PHYSICAL-WIRE-EXCHANGE-GRAPH.md)
retains the full linear exchange space, allowing zero currents, and
the old alternating exchange defects. Original connectivity forces
touch edge-connectivity at least three; three-cuts lift to cyclic
six-cuts, and closed-wire vertices have degree at least six.
Nonzero correction and reduction of these cuts remain open.
A [circular-routing theorem](NONCONSTANT-WIRE-ROUTING.md) supplies
three disjoint routes between distinct retained core components.
Any two correct the component charges while leaving at least two
nonzero base choices per closed wire and one per open wire.
Literal core equations and pair-edge exclusions are retained;
their joint feasibility remains unresolved.
A [positive-allocation cycle bound](POSITIVE-ALLOCATION-CYCLES.md)
extends the saved magnitude-cycle argument to the two corrected poles:
a genuine directed cycle with $`h`$ saturated edges has length at most
$`4h+2`$. Girth at least eleven excludes quotient loops and opposite arcs
after contracting the flexible forest. Longer directed cycles and the
remaining core parameters are not bounded.
A [middle-pair analysis](MIDDLE-PAIR-SPLICE-RESPONSES.md) identifies the
opposite-colour pairs that obstruct a global leaf argument. Both cross
splices preserve their shared unit-defect witness; their negative families
have exactly the same projected part and disjoint exceptional sectors.
A common charged boundary tuple is proved, but no common zero-divergence
tuple or smaller nonflow graph follows.
A [paired-patch bound](PAIRED-PATCH-RESPONSE-BOUND.md) uses that directed
structure to obtain an actual bounded frontier. Equal parser states give
a smaller patch with the same complete flow support and zero/one-cut
profile against the same exterior. Original minimality therefore bounds
the number of paired atoms explicitly in terms of their boundary size.
The boundary size and nonpaired remainder remain unbounded.
The [bridge-path extension](MIDDLE-BRIDGE-PATH-COMPRESSION.md) identifies
middle atoms as positive-allocation strongly connected components. Their
tree atoms are paths; pairing their alternating interiors and the pendant
paths off cyclic atoms gives another acyclic network for the same parser.
The resulting order bound depends on the extremal-shore sizes, middle
two-core size and number of nonpaired tree atoms. These three parameters
remain unbounded.
A [uniform chain parser](UNIFORM-MIDDLE-CHAIN-PARSER.md) goes further:
every degree-two chain has colour excursion at most three, while whole
even-tree and pure-cycle atoms are balanced letters whose sizes are
bounded by the live frontier. Its exact replacement bound depends only
on the forced-shore orders, middle branching vertices and odd tree atoms.
These remaining quantities have not been bounded globally.

For the same graph class, a [variational section](TENSOR-SECTIONS.md#a-variational-section-with-high-current-paths) selects a bisection whose minimizing electrical current exceeds $`1/2`$ only on disjoint paths; the cut inequalities needed for a 5-flow remain unresolved.

The [one-zero support analysis](PLATEAU-COMPONENTS.md) proves an exact criterion for transporting a zero between sections. Its complete finite census shows how the [strict-repair trap](REPAIR-GAP.md) escapes in two moves. A general theorem connecting every such support component to a nowhere-zero section is still needed.

Its [integral span argument](PLATEAU-COMPONENTS.md#strict-circular-flows-generate-the-integral-cycle-lattice)
shows that strict circular-flow slack makes bounded nowhere-zero integer
flows generate the entire cycle lattice, including after reduction modulo
five. Consequently every edge contraction of a smallest counterexample
would have circular flow number exactly five. For every one-zero section,
the residual component at the contracted vertex is precisely the wedge
of the two original root components. These facts isolate the remaining
critical case; they do not exclude it.

The [critical-cover reduction](CRITICAL-COVERS.md) gives an irredundant
affine cover with exactly two parallel pairs and applies the published
Nagy–Pach–Tomon versatility lemma: every assignment of edge magnitudes
one and two must admit a five-valued potential separating any prescribed
edge. A direct spanning-tree construction shows that this potential
condition is automatic in the high-girth critical class, so the cover
approach must use stronger information.
The [common tension-fiber continuation](COMMON-TWO-VALUE-TENSION-FIBERS.md)
retains the full group-algebra coefficient orbit. For every common sign
choice, all five prescribed root-gradient fibers have the same signed
count; at least one choice gives a nonzero count. Simultaneous
nonemptiness alone is automatic for constant magnitudes at the present
girth. The converse identifies the universal equality with absence of a
five-flow for one fixed root and magnitude assignment. Under absence,
the nonzero count detects precisely a private flow at that root.

The [alternative-splitting reduction](PLATEAU-COMPONENTS.md#alternative-cubic-splittings-give-exact-five-snarks)
would turn a smallest counterexample into two cyclically 5-edge-connected
snarks of circular flow number exactly five and girth at least eleven,
each retaining deterministic edge-pair relations in every nowhere-zero flow.
Its [cross-smoothing refinement](PLATEAU-COMPONENTS.md#cross-smoothing-gives-a-smaller-rigid-exact-five-graph)
produces such a cyclically 5-edge-connected rigid-pair snark with two
fewer vertices and girth at least ten. A further reduction must preserve
the pure four-port tensor; equal-edge rigidity alone is insufficient.
A [residual corollary for this actual smoothing](PLATEAU-COMPONENTS.md#residual-certificates-in-the-actual-cross-smoothed-core)
removes the terminal-component hypothesis from the ten-edge boundary
bound. The three-port count also supplies a flow avoiding both cubic
endpoint exceptions, giving either that component or an anchored cut
of size at least eight. Neither alternative yet preserves the pure
tensor through another reduction.
A [five-cut marginal lemma](PLATEAU-COMPONENTS.md#five-cut-marginals-in-the-actual-cross-smoothed-core)
shows that each cyclic five-cut shore of this actual core pairs
positively with every nonzero nonnegative tensor in $`W_5`$. Smaller
wire-and-star and path caps prove the assertion. It concerns the
unmarked marginal; the joint marked data remain necessary for descent.
For a shore with an internal mark, a
[seven-port partition annihilator](PLATEAU-COMPONENTS.md#a-seven-port-partition-annihilator-forces-a-small-marked-boundary-piece)
would force a bridge after deleting that mark, isolating a specified
one- or two-vertex boundary piece. Existence of such an annihilator
is not proved.
A [connected seven-port cap lemma](CONNECTED-SEVEN-PORT.md) applies
even when the opened shore has bridges. One path cap excludes the
saved nonlinear raw tensor. An exact finite rank certificate also
identifies its nine-dimensional fixed-output space; one common path
cap excludes every completion in that space, including multivalued
previously empty rows. A [mirror construction](CONNECTED-SEVEN-PORT.md#a-deterministic-shore-gives-a-mirror-counterexample)
also excludes any fully raw-deterministic response on a strictly
smaller genuine shore, or on an equal-sized shore whose marked-edge
deletion has a bridge. Shared rows can still be deterministic while
private rows have several outputs; arbitrary coupled responses and
a response-preserving reduction remain open.

A [three-cut localization](PLATEAU-COMPONENTS.md#a-three-edge-cut-localizes-a-rigid-marked-pair)
does preserve a nonphysical rigid pair on a smaller capped shore when
such a cut separates the marks; the cyclically five-connected core
has no such cut.

An [inverse circuit-expansion rule](PLATEAU-COMPONENTS.md#circuit-expansions-preserve-the-pure-four-port-face)
does preserve that pure tensor, using an explicit annular extension and
the five-port positive-pairing theorem. It controls circuit steps in a
generation chain; the handle steps and a uniform core bound remain open.

For a smallest counterexample, at most $`L(w)`$ different vertex counts can have a cut of width at most $`w`$, with the explicit function in IP1. This gives a finite-core criterion from independent cuts of each size and a sharper set-pairs bound for sparse boundary supports. A uniform bound on the edge-isoperimetric peak of one actual smoothing would suffice for finiteness. [Isoperimetric profile and shore splicing](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md).

[Short equal-order reconnections](SHORT-RECONNECTIONS-AND-BOUNDARY-CORRELATION.md)
give quantitative correlation between the two supports of one original
cut whenever matching short port pairs share six-flow colors. Complete
one-color pairings give correlation at least $`1/3`$; with an outside
fixed port they force $`|P||Q|\ge h/3`$. Complete two-color pairings
give at least $`1/2`$. The required shared pairs are not forced by
local maximum-cut component counts and color balance alone, and no
uniform profile or graph-order bound follows.
On every even cut, a common splitting of both shores confines a nonempty
response of each to four choices per port pair, modulo scalar. The two paired
response sets must still agree on one state to give an original flow.
[Common port pairing, SR11](SHORT-RECONNECTIONS-AND-BOUNDARY-CORRELATION.md#5-a-common-pairing-on-every-even-cut).

At every maximum cut of size $`p`$ in the original $`n`$-vertex
counterexample, [common port decompositions give bipartite cubic closures](BIPARTITE-CLOSURES-AND-MAXIMUM-CUT-SECTOR-GAP.md):
use one pairing at even cuts and a shared triple cap at odd cuts.
Their perfect-matching flow sectors remain separated in the original
wiring by at least $`\min\{3n/2-p,p-n\}`$ physical port disagreements,
under every matching change and global scalar. This restriction does
not cover all closure flows or independent component scalars.

The [full maximum-cut reduction](MAXIMUM-CUT-CROSS-CORE-AND-MATCHING-INTERACTIONS.md)
suppresses the cross graph to a smaller simple three-edge-connected
cubic core of girth at least six, with at most two subdivisions per
edge. Its internal matching has a bipartite interaction graph of
maximum degree two. Contracting that matching instead describes
all original flows by independent physical pair-sum constraints;
actual private witnesses make the resulting cover irredundant.
Their simultaneous avoidance and a core-order bound remain open.

A [refinement by maximum-cut ties](MAXIMUM-CUT-TIE-SWITCH-CHARGE.md)
gives $`3k\le8P-2P_1`$, where $`k`$ counts internal matching edges,
$`P`$ counts nontrivial interaction paths, and $`P_1`$ counts one-edge
paths. After minimizing the number of interaction cycles and their
total length, every vertex of an $`r`$-cycle requires a distinct path
of length at least $`r-2`$. The resulting bound is
$`k\ge\sum_C 2r_C(r_C-2)\ge48|\mathcal C|`$. A size bound for the
core still requires control of the supply of short paths.

An [explicit family from finite projective planes](UNBOUNDED-ISOLATED-MATCHING-INTERACTIONS.md)
has unboundedly many one-edge paths even at girth and cyclic edge
connectivity at least twelve. Independent circulations realize every
prescribed subset of the marked edges as their precise zero set.
This identifies a limit of bounds based on the cut geometry and the
individual private witnesses.

The [two-group support reduction](TENSOR-SECTIONS.md#two-flow-groups-give-finite-cores-at-bounded-cutwidth)
preserves both a missing 5-flow and a 6-flow witness, giving an explicit
finite-core bound at each fixed cutwidth. A universal width bound for
the rigid alternatives remains unproved.
A [magnitude-block bound](MAGNITUDE-WIDTH.md) gives
$`\mathop{\mathrm{cw}}(K)\le10k+3h+2`$: $`k`$ counts positive odd
blocks of a chosen five-flow, and $`h`$ counts feedback arcs in its
directed quotient. Restoring the original two vertices adds at most
four to cutwidth. The two-group theorem then gives
$`|V(G)|\le M(10k+3h+6)-1`$ for a smallest counterexample.
A universal bound on $`k+h`$ remains the missing structural step.

A global minimum of the number of magnitude-two edges has only path
blocks, of average order at most four. Its directed quotient cycles
lift to graph cycles with $`\ell\le2r+E\le4r`$, where $`r`$
is the number of quotient arcs and $`E`$ counts endpoint incidences.
Thus the actual girth-ten core has no quotient loops or directed
two-cycles at this minimum. An exact family of potential inequalities
certifies these cycle costs. A second increment gives one integer
height: unit edges increase by zero or one and magnitude-two edges
by at least one in the specified orientation. That orientation is
acyclic, so every quotient cycle must turn at a path endpoint.
Opposite three-vertex charge blocks also have directed
edge-connectivity at most four: five disjoint routes would strictly
lower the magnitude cost. Incoming cut edges remain uncontrolled.
The number of sources is the number of path blocks; these arguments
do not bound $`k+h`$.

**Earlier cut analysis.** Two nonnegative boundary functions satisfy Kochol’s partition-incidence identities, have disjoint supports, and each meets the flow support of every six-terminal cactus with a feasible boundary. Thus the partition identities, positivity, and comparison with cactus replacements alone cannot force gluing at a cyclic six-edge cut. The witnesses are functions on boundary values. Their realization as flow counts of graph fragments is open.

## Target and sources

Tutte asks whether every finite bridgeless graph has a nowhere-zero integer 5-flow, equivalently a nowhere-zero flow over $\mathbb F_5$. Seymour established the universal 6-flow bound. A smallest counterexample would be a cyclically 6-edge-connected cubic graph by Kochol. Kochol proved a girth lower bound of 11; Korcsok's 2015 thesis, Theorem 2.10, strengthens it to 12. The November 24, 2026 search found no full prior resolution. [Tutte (1954)](https://doi.org/10.4153/CJM-1954-010-9) · [Seymour (1981)](https://doi.org/10.1016/0095-8956(81)90058-7) · [Kochol (2004)](https://doi.org/10.1016/S0095-8956(03)00080-7) · [Kochol (2010)](https://doi.org/10.1016/j.jctb.2009.12.001) · [Korcsok (2015), Theorem 2.10](https://dspace.cuni.cz/handle/20.500.11956/62557?locale-attribute=en)

The 2026 proof of the cycle double cover conjecture leaves its orientable five-cover strengthening open. An orientable five-cover would give Tutte’s 5-flow conclusion. Jafari's November revision retains the one-unit gap between its general modulo-five orientation bound and the nine-edge-connectivity of a tripled 3-edge-connected cubic graph. The result below concerns the separate six-cut gluing approach. [Oum's exposition, §9.3](https://arxiv.org/abs/2607.16356v3) · [Jafari, v4](https://arxiv.org/abs/2610.07034v4)

## 1. Six-terminal gluing and the partition space

A fragment has six labeled terminals of degree one, with their incident flows directed into the fragment. A component consisting of one edge between two terminals is also allowed and requires their incoming values to be opposite. A boundary is a vector $s\in(\mathbb F_5^\times)^6$ with total sum zero. For a partition $P$ of the six labels into blocks of size at least two, write $\chi_P(s)$ for the indicator that $s$ sums to zero on every block. Let $W$ be the real span of these indicators.

For any fragment, its count of nowhere-zero extensions of $s$ is a nonnegative function in $W$. This is Kochol's partition-incidence identity. To see it directly, use inclusion–exclusion on internal edges forced to zero. For each subset of such edges, delete those edges and allow arbitrary values on the retained internal edges. The balance equations are solvable precisely when the loads in each retained connected component sum to zero. The number of solutions then equals a fixed power of 5 by the incidence-matrix rank formula. Components with no terminals make no additional boundary demand, and a component with exactly one terminal contributes identically zero. The same count statement applies to a direct terminal pair using its independent opposite-value constraint. [Kochol, *About Counterexamples to the 5-Flow Conjecture*](https://doi.org/10.1016/j.endm.2005.06.004) · [Korcsok, §2.1 and Lemma 2.3](https://dspace.cuni.cz/handle/20.500.11956/62557?locale-attribute=en)

When two fragments represent the shores of a six-edge cut, a nowhere-zero 5-flow on the glued graph exists exactly when the two count functions are positive at a common boundary. Negating the flow on one fragment aligns its incoming values across the cut. Also, if replacing one shore with a smaller fragment produces a bridgeless graph, minimality of a hypothetical smallest counterexample implies that the other shore's count function meets that replacement's support.

**Obstruction theorem.** There exist nonnegative integer-valued functions $F,G\in W$ with $F(s)G(s)=0$ for every boundary $s$. For every finite six-terminal cactus fragment with a feasible boundary, both $F$ and $G$ are positive at some feasible boundary of that fragment. A cactus here is a graph in which each edge belongs to at most one cycle. It may be disconnected.

The comparison tests in the theorem include all forest and unicyclic fragments and impose no restriction on the number of vertices. Neither witness is asserted to be a feasible graph count function. The result blocks an inference based solely on these conditions. Priority for this obstruction is provisional.

## 2. Why the cactus tests are exhaustive

Fix a boundary vector with total sum zero. In a connected cactus fragment, balance first requires the sum of the attached terminal values to be zero. The value across a bridge is forced up to orientation and is the sum of the terminal values on one side. It must be nonzero. A bridge separating no terminals on one side prevents feasibility. A bridge with just one terminal on one side is automatically nonzero.

For a cycle $C$, delete its edges. The remaining components incident to its vertices are disjoint. Otherwise an external path between distinct vertices of $C$ would put a cycle edge in two cycles. Each component assigns its set of terminal labels to one vertex of $C$. Listing the sums of their boundary loads around the cycle as $h_1,\ldots,h_k$, an initial cycle-edge value can be chosen freely, and the other values differ by successive partial sums of the $h_i$. The cycle admits nonzero values exactly when those partial sums omit a residue of $\mathbb F_5$. This condition is independent of other cycles. Indeed, after choosing a spanning forest by deleting one edge from each cycle, the affine space of all flows with fixed boundary is parametrized by adding independent circulations, one supported on each cycle. Loops impose no restriction.

Call a vertex of a cycle active if its attached component contains any terminal. A cycle with at most four active vertices has at most four distinct partial sums, including the initial zero, so it gives no support restriction. Hence every such cycle can be contracted for the purpose of computing the boundary support. Contraction preserves the terminal sets on each side of every remaining bridge and the sets attached to each vertex of every remaining cycle.

Two cycles in the same cactus component can each have at most one attached component leading to the other cycle. The sets of terminals away from those two components are disjoint, since the incidence graph of blocks and cut vertices in a connected graph is a tree. If both cycles had at least five active vertices, their disjoint outer sets would contain at least four terminals each. Two cycles in different components would need at least ten terminals in total. Therefore at most one uncontracted cycle remains.

If no cycle remains, the feasible boundaries are exactly the balances for a partition into connected terminal blocks, plus the nonzero bridge sums for certain splits of each block. Components with no terminals are irrelevant when feasible. Components with a single terminal prevent feasibility. Disregard splits with a singleton part. The remaining splits in a tree are pairwise compatible, meaning that some intersection of a part of one split and a part of the other is empty. There are at most three such splits, since a tree on $m$ terminals, after suppressing degree-two vertices, has at most $m-3$ edges with at least two terminals on each side. The bound follows from the degree sum for a tree with all internal degrees at least three. The checker enumerates every compatible family of at most three splits of the blocks, so it includes every forest support.

If a cycle remains, it has five or six active positions. Every terminal belongs to that component, since any other nonempty terminal block would need at least two labels. If there are six active positions each carries exactly one terminal. If there are five, one position carries two and the others carry one. Suppressing positions without terminals does not change the partial-sum criterion. The only possible nontrivial bridge test is that the sum of the two terminals at the same active position is nonzero. It appears if a bridge separates both of those terminals from the cycle. The checker enumerates all orders of the blocks around the cycle and both possibilities for this extra test. Rotation and reversal preserve the number of distinct partial sums, so it keeps one order per dihedral orbit.

## 3. Exact witness and reproducible checks

The coefficients of $F$ are specified in [verify.py](verify.py) by partitions written with terminal labels $0,\ldots,5$. The coefficient of the one-block partition is $-7$. The code lists the two-block and three-block coefficients explicitly. The companion function is

```math
G = 5+5\chi_{234\mid015}+4\chi_{13\mid04\mid25}-4\chi_{02\mid14\mid35}-5F.
```

The constant function is the indicator of the one-block partition, so both functions lie in $W$. Multiplying a boundary by any nonzero residue preserves all partition, bridge, and cycle tests. The checker normalizes the first entry to $1$ and exhausts the 205 possible normalized vectors using integer arithmetic. It obtains positive support sizes of 82 and 123, respectively, and checks the pointwise product is zero. Among the 741 distinct nonempty supports enumerated for the cactus tests, the respective minimum sums of the values of $F$ and $G$ are 1 and 30. A positive sum gives the required support intersection. The constants were found with floating-point linear optimization and are verified by the standalone exact check without an optimizer dependency.

```sh
python3 research/tutte-five-flow-conjecture/verify.py
```

The conclusion covers cactus replacement feasibility and the partition space. Constraints specific to graph-realizable count functions, or comparison against fragments with overlapping cycles, could still force an intersection. No reduction to cyclically 7-edge-connected graphs follows from this witness.
