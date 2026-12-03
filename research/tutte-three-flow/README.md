# Tutte’s 3-flow conjecture

In a globally vertex-minimum quintic counterexample on $`n`$ vertices, at most eight unordered two-edge paths could have a contraction of circular flow index below $`8/3`$. Every exception forces a nested pair of physical cuts of sizes four and five. [Path contractions and nested cuts](NESTED-CUTS-FROM-CONTRACTING-A-TWO-EDGE-PATH.md).

For arbitrary networks of flow fragments, one minimum cut per boundary current computes a partition into blocks. Any feasible choices inside its blocks can be glued by rescaling them. Every surviving joint obstruction has more than $`t-1`$ crossing forbidden projective tuples across every partition into $`t`$ parts. A complementary random-wiring test takes a fragment with too few *allowed* tuples and constructs a four-edge-connected graph with zero contraction. [Partition theorem and constructive positive criterion](SPLITTING-FLOW-CONSTRAINTS-BY-PARTITIONS-OF-THE-CURRENTS.md). [Random gluing and the exact expected contraction](RANDOM-GLUING-OF-CONNECTED-CAPPED-FRAGMENTS.md).

On a nine-regular quotient with an orientation of outdegrees two and seven, at least $`2^{n/1800}`$ wire orientations survive even after each vertex excludes an arbitrary family of minority triples with pairwise intersections of size at most one. A matroid intersection criterion decides feasibility for each fixed bisection. A spanning cubic bipartite factor also suffices, and full bipartite nine-port caps can be contracted inside a minimum-counterexample argument. [Network theorem and proofs](MATROID-INTERSECTION-FOR-NINE-PORT-NETWORKS.md).

**Current focus: tensor nonvanishing.** The [four-port contraction note](CONE-OBSTRUCTION.md) proves strict positivity when fragments admitting every balanced boundary state are joined along an arbitrary 4-regular quotient. It supplies explicit 5-regular fragment families and quantitative counts. The same construction shows that 4-edge connectivity alone gives no uniform positive angle between boundary tensors, so the general proof must retain more than a fixed closed-cone margin.

The [five-connected concentration family](CORE-CONE-OBSTRUCTION.md) shows that excluding four-edge cuts does not restore such a uniform margin, even for simple 5-regular graphs. Every finite tensor in that family remains positive; the unresolved question is strict nonvanishing, not a uniform angle estimate.

**Partial research.** Every balanced orientation of four boundary edges extends across a shore with at most two odd-degree vertices. In a smallest counterexample, a nontrivial four-edge cut would force a smaller single-type shore with an internal three-edge separation and a constrained five-edge boundary. For the equivalent 5-regular problem, a spanning orientation has an exact description by a pseudoforest bisection and a matching between its tree components. The universal existence step remains open. [Issue #375](https://github.com/1337isnot1337/solved-conjectures/issues/375)

The [tensor-section checkpoint](TENSOR-SECTIONS.md) gives an exact counting formulation and finite certificates, including a positive section of the earlier Hall control. The general nonvanishing step remains open. A November 29 source check identified prior attribution for the pseudoforest matching characterization: [Ahanjideh–Kovács, Lemma 3.2](https://arxiv.org/html/2603.24175v2#S3).

Its [support-replacement reduction](TENSOR-SECTIONS.md#support-replacement-across-four--and-five-edge-cuts)
preserves 4-edge connectivity when replacing a four- or five-port
shore by one with contained boundary support. In a vertex-minimal
counterexample, support size strictly decreases along nested shores
of the same cut size: there are at most two four-cut shores and four
five-cut shores in such a chain. Li's explicit minority-edge gadget
then gives $`|S|\ge(n-1)/5`$ for every such shore in an $`n`$-vertex
counterexample; at most five can be disjoint, and every laminar
family has at most thirty members. It also proves positive contraction
for arbitrary gluings of four-port fragments supporting any two of
the three types. These facts do not bound the sizes of the remaining
parts or control all crossing cuts, so a universal finite-core
reduction remains open.

An [isoperimetric criterion for the original minimum counterexample](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md)
stores each shore's internal cut minima, truncated at four, together
with its projective ternary flow support. It gives an explicit bound
on the number of vertex counts admitting a cut of size at most $`w`$;
the shores may be chosen independently. A uniform isoperimetric peak
bound would therefore bound the original minimum's order. The new
proof awaits independent review, and no uniform peak bound is claimed.

An [original-cut restriction](ORBIT-SEPARATION-FORCES-A-SMALLER-CUT.md)
uses equal-order reconnections in the globally minimum original source.
If both cut sides have repeated port endpoints but their ternary supports
meet no common permutation orbit, a nested original cut has size at most
$`\lfloor p/2\rfloor+1`$. Every nontrivial six-port shore admits a
three--three type; a singleton balanced support yields a restricted
five-cut support or singleton four-cut supports on smaller original
shores. For even cuts, a common connectivity-preserving port pairing
gives a flowable graph after at most $`\lfloor p/4\rfloor`$ pair switches,
and one switch at six ports. The new strengthenings await independent
review. Agreement in the original wiring and iteration are not asserted.

A [rigidity theorem for all pairing closures](ALL-PAIRING-RIGIDITY-OF-A-SIX-CUT.md)
shows that a nontrivial six-cut has complementary pentagon balanced
supports or exposes a strict original four- or five-cut subshore.
When every pairing closes both shores four-edge-connected, all such
cuts share one unordered pair of shore sizes, and their strict nested
chains have at most two members. The disjoint pentagons still pass all
paired-section tests; no bound on their orders or on crossing cut
families follows.

Two physical cut continuations now give uniform counts in the original
minimum: [at most four nontrivial four-cuts](AT-MOST-FOUR-ORIGINAL-FOUR-CUTS.md),
which are mutually compatible, and
[at most ten fully pairable six-cuts](UNIFORM-BOUND-ON-PAIRABLE-SIX-CUTS.md),
including crossing cuts. The six-cut bound improves to two when their
common size pair is a bisection. These counts do not bound the orders
of the remaining regions or other six-cuts.

A [physical-edge signature for all five-cuts](UNIFORM-BOUND-ON-ORIGINAL-FIVE-CUTS.md)
first gave at most 32 nontrivial original five-cuts, including all
crossings. Crossing cuts share at most one physical edge. If they
share one, at least two of their signature coordinates differ. The
nonzero signatures are covered by six compatible chains of size at
most four, and the zero signature has at most eight members.
Deleting all nontrivial four- and five-cut boundaries leaves at most
71 connected regions. Their membership partition has at most 37
atoms. After all four-cuts are recorded, each five-cut splits at
most one existing atom. The sizes of these
parts and their inherited source properties remain open.
The five-cut proof and navigation have an independent written review;
the quotient-degree and indicator-algebra additions await delta review.

The [remote-wall criterion](REMOTE-WALLS-IN-A-MINIMUM-OBSTRUCTION.md) locates a wall subdivision inside one of these regions. For any fixed wall and distance from every nontrivial four- and five-cut boundary, a sufficiently large minimum counterexample contains the wall at that distance or farther. Excluding one fixed wall from those interiors would bound the order. The subdivision may have additional incident edges whose boundary currents must be accommodated.

An [induced wall in a five-regular bipartite graph](BOUNDARY-CURRENTS-ON-INDUCED-WALLS.md) can admit arbitrarily many independent two-edge switches in its exterior, with just one extendible boundary trace among all switch choices. Each active switch forces a zero on a separate three-edge wall link, so some realizable exterior traces require arbitrarily many boundary-current changes before they can extend. The ambient graph admits a three-flow and every nontrivial cut has size at least six.

Allowing the exterior to vary gives a [positive theorem for nearly bipartite quintic graphs](SMALL-ODD-CYCLE-TRANSVERSALS-IN-QUINTIC-GRAPHS.md). A four-edge-connected quintic graph has a three-flow if deleting two vertices makes it bipartite. Three deleted vertices also suffice when every nontrivial four-edge cut keeps them together. Otherwise failure forces separate four-cuts around two of the three marked vertices, each with at least two balanced boundary types on its isolated-member shore.

In a [globally minimum counterexample, deleting any three vertices leaves an odd cycle](FOUR-VERTICES-NEEDED-TO-HIT-ODD-CYCLES.md), even when four-edge cuts separate the three vertices. Every bipartite four- or five-port shore of a four-edge-connected quintic graph realizes every balanced boundary trace. Consequently both shores of each nontrivial four- or five-edge cut in the minimum contain odd cycles.

A [bipartite six-port shore](BIPARTITE-SIX-PORT-SHORES-AND-ODD-CYCLE-PACKING.md) realizes all ten three-in, three-out types if it is bridgeless. When it contains a bridge, exactly the type pointing all three ports on one side of the bridge outward is missing. This forces an odd cycle on each side of every nontrivial six-edge cut in the minimum as well.

A [minimum counterexample contains two vertex-disjoint odd cycles](TWO-VERTEX-DISJOINT-ODD-CYCLES-IN-THE-MINIMUM.md). Any vertex separator of order at most three produces a cut of size at most six with an odd cycle on each shore. The Lovász classification and a degree count show that every four-vertex-connected simple regular graph of odd degree at least five is bipartite or contains a disjoint pair.

If there are no three disjoint odd cycles, [triangle packing bounds the order and a boundary matroid tests prescribed divergences](TRIANGLE-PACKING-GENUS-AND-BIPARTITE-BOUNDARY-MATROID.md). Deleting $`a`$ vertices and $`b`$ edges to reach Euler genus $`g`$ gives $`n\le6a+2b+4g+16`$. In any genus, two odd cycles of total length $`t`$ leave at most $`3t`$ physical ports, and the feasible inward sets for fixed bipartition divergences are exactly the bases of a representable matroid on those ports. Two disjoint triangles require at most 81 field elements over the field of order 59049 plus the pivot labels.

[Every reversal-invariant set of balanced port signs is the complete boundary support of a connected simple quintic fragment](EVERY-BALANCED-REVERSIBLE-SUPPORT-HAS-A-QUINTIC-REALIZATION.md). The explicit replacement uses $`O(p2^p)`$ vertices on $`p`$ ports. Some supports require $`\Omega(2^p/p)`$ vertices. It preserves feasibility under arbitrary gluings, while its interior can contain two- and three-edge cuts.

[The replacement can have a three-vertex-connected interior](THREE-VERTEX-CONNECTED-QUINTIC-REALIZATION-OF-EVERY-BOUNDARY-SUPPORT.md), even after every physical port is erased. The same order bounds hold. A cubic bipartite prism carries the equations, and two simple quintic building blocks preserve the complete boundary support and eliminate all one- and two-edge cuts. The accompanying generator outputs the graph and its labelled port owners.

[Two supported types at four ports are equivalent to Tutte’s three-flow conjecture](TWO-BOUNDARY-TYPES-AT-FOUR-PORTS.md), even for simple four-edge-connected interiors with four distinct port owners and degree five counting ports. A minimum counterexample has a matching of at least $`\lceil(n+13)/8\rceil`$ edges whose simultaneous deletion preserves four-edge connectivity. Opening any two gives a witness on the same vertices. Every nonempty subset of the matching occurs as the exact zero set of a circulation.

[Two copies of a four-port piece missing one type force a closed obstruction](TWO-COPIES-OF-A-MISSING-FOUR-PORT-TYPE.md) on twice its order plus two vertices. Every nontrivial four-cut in a vertex-minimum counterexample lies within one vertex of a bisection. There are at most two such cuts and eight nontrivial five-cuts, using at most 44 interface edges across at most 17 connected regions. If two four-cuts occur, the two smaller shores attach through precisely two outside vertices. The same note gives exact finite representatives for networks of positive four-port pieces with up to six terminals.

For any number of external ports, a network of four-port fragments each supporting two or three types admits a representative with at most a constant times the cube of the port count in four-valent vertices. The representative preserves exactly which boundary assignments extend. [Construction using terminal cuts and balanced orientations](POLYNOMIAL-REPRESENTATIVES-FOR-FOUR-PORT-NETWORKS.md).

A least nonfull four-port fragment with a four-edge-connected cap has no nontrivial four-cut and at most three nontrivial five-cuts, using at most fifteen edges. Every nontrivial five-edge shore away from the cap that leaves at least two ordinary vertices outside carries exactly one forbidden minority label and contains at least half the interior. If two such shores occur they are complementary halves and the four-pole supports exactly two types. If two vertices each own two ports, the four-pole supports exactly one type and its six-port remainder supports at least six of the nine possible exchanges. [Marked four- and five-port reductions](FIVE-CUTS-IN-A-LEAST-NONFULL-FOUR-POLE.md).

With two repeated port owners, at least eight of the nine six-port exchanges extend and those owners have at most one common neighbor. A missing exchange with distinct ordinary owners determines a three-edge cut and a single crossing edge that blocks every all-equal extension after contraction. [Eight exchanges and their physical obstruction](EIGHT-EXCHANGES-IN-THE-SIX-PORT-REMAINDER.md).

On the smaller side outside that pinned cut, exactly seventeen of the twenty-one seven-port boundary types extend. The two unpinned crossing edges end at the same ordinary vertex and the pinned edge ends elsewhere. [Exact seven-port support and two-copy proof](SEVENTEEN-TYPES-OUTSIDE-A-PINNED-FIVE-CUT.md). Replacing the three crossing edges by one now excludes this cut. Thus the six-port remainder supports all nine exchanges when the deleted vertices have distinct neighbors and exactly eight when they share a neighbor. In the latter case its sole defective wiring has a cubic vertex at which each incident edge can separately be the unique zero for the missing prescription. [Replacement and exact exchange supports](A-MISSING-SIX-PORT-EXCHANGE-REQUIRES-COINCIDENT-OWNERS.md).

Deleting the common neighbor and the two double port owners leaves seven ports with **seven distinct owners** and an ordinary odd cycle. A coincidence would create a two-edge cut; merging the coincident labels on its smaller side extends a forbidden boundary pair across the cut. [Seven distinct owners beyond the common neighbor](SEVEN-DISTINCT-OWNERS-BEYOND-THE-COMMON-NEIGHBOR.md). The seven-port remainder has at most one ordinary two-edge cut. If present, its larger side contains the old pair from one double owner and the unique forbidden minority from the common neighbor; both cut edges meet a single vertex on the smaller side. That side supports nine of eleven six-port types, and the whole remainder supports exactly fourteen of twenty-one seven-port types. Removing the shared cut endpoint leaves two three-edge-connected pieces. [Classification of the ordinary two-edge cut](THE-ONLY-TWO-EDGE-CUT-IN-THE-SEVEN-PORT-REMAINDER.md). The smaller piece after removing the cut vertex supports at least fifteen of its twenty-one boundary types. At most one missing pair of new labels is undetermined, and reattaching the vertex gives the same nine-type response for every candidate. Each of the two separated pieces contains an odd cycle, so two vertex-disjoint odd cycles survive deletion of all four marked vertices. [Support and odd cycles on the smaller seven-port piece](THE-SEVEN-PORT-SUPPORT-AFTER-REMOVING-THE-CUT-VERTEX.md).

The missing minority pairs detect that ordinary two-edge cut from the seven-port support alone: it is present exactly when four missing pairs form a star and the two remaining labels form a missing pair. When the cut is absent, at least ten of twelve pairs from the old double owners to the common neighbor's three labels extend, and at least twelve of twenty-one types extend overall. The two forbidden subgraphs exhaust all four-port tests using at most two added ordinary vertices. [Rewiring tests and the twelve-type bound](THE-SEVEN-PORT-TENSOR-DETECTS-THE-ORDINARY-TWO-CUT.md).

Even an exterior with arbitrarily many even-degree vertices extends all root types if it has at most three odd ordinary vertices and any fully reduced wiring differs from the original path. A failing reduced path must attach the seven ports in groups of two, three and two, with both end pairs and the three middle pairs missing. [Classification with three odd exterior vertices](THREE-ODD-EXTERIOR-VERTICES-AT-THE-SEVEN-PORT-REMAINDER.md).

For each fixed Euler genus g, four-port extension reduces to a finite test. Any nonfull four-edge-connected cap of genus at most g yields one of that genus bound with at most B(g+1) vertices for an explicit universal B. Plane shores first contract to fewer than eight ordinary vertices per boundary edge while preserving their full boundary support. Repeated sections of bounded-width annuli can then be removed while preserving four-edge connectivity, the genus bound, and the four root labels. [Linear genus bound and the finite test](A-LINEAR-GENUS-BOUND-FOR-MINIMUM-FOUR-PORT-OBSTRUCTIONS.md).

Every balanced four-port prescription extends on a four-edge-connected projective-plane cap. Deleting the root and, in the two-cubic case, one more vertex reduces extension to a projective-plane orientation theorem with at most one exceptional cubic vertex. Any intervening three-edge cut with two nonsingleton shores would have a fully extendible planar side of boundary five or six. [Four-port extension in the projective plane](FOUR-PORT-EXTENSION-IN-THE-PROJECTIVE-PLANE.md).

The same projective-plane guarantee holds for a root of degree five under four-edge connectivity. Each of its five labels can be prescribed as the minority. When a single port owner joins both cubic double owners, suppressing its remaining two edges gives a four-port problem. [Five-port extension in the projective plane](FIVE-PORT-EXTENSION-IN-THE-PROJECTIVE-PLANE.md).

Every balanced six- or seven-port prescription extends on a five-edge-connected projective-plane cap. Planar examples show that four-edge connectivity fails at six ports and five-edge connectivity fails at eight. In particular the nonfull seven-port remainder in the common-neighbor case has a cap of Euler genus at least two. [Six- and seven-port extension in the projective plane](SIX-AND-SEVEN-PORT-EXTENSION-IN-THE-PROJECTIVE-PLANE.md).

For a [six-port shore supporting at most five balanced types](TENSOR-SECTIONS.md#a-six-port-support-bound-gives-a-four-port-reduction),
closing a suitable port pair gives a four-port fragment with a
missing type and a 4-edge-connected cap. In a vertex-minimal
4-edge-connected counterexample that is also simple, 5-regular and
essentially six-edge-connected, this extends $`|S|\ge(n-1)/5`$
to these shores, whether or not their uniform state is supported.
It includes the specified five-type pentagon family, which reduces
to exactly two four-port types. The reduction below extends the
same size bound to every shore supporting at most six balanced
types. Support replacement bounds a nested six-cut chain by 2046
shores and a laminar family of these small-support shores by 10,230.
Fragments each supporting at least seven balanced types glue
positively under arbitrary
wiring. Safe full pairings bound each shore's balanced support by
eight, with stronger bounds when exterior port endpoints are
distinct. The one-pair reduction also covers six-type supports
except one precisely described configuration with three cubic
boundary vertices. When these three vertices form a path, contracting
it gives the further bound $`|S|\ge(n+14)/5`$ under either
four- or five-connectivity minimality. If the uniform coordinate of
the residual is zero, two copies give $`|S|\ge n/2+1`$ under
four-connectivity minimality. If it is positive, the internal graph
is 3-flow-critical under either minimality assumption. The
uniform-positive case with one edge or no edges among its three
cubic vertices remains unresolved as an existence question.
Kochol's four-copy construction nevertheless gives
$`|S|\ge n/4`$ for every triple-coincident residual under global
four-connectivity minimality, completing the stated
$`(n-1)/5`$ shore bound for all supports of at most six balanced
types. Its constructed counterexample is directly
4-edge-connected and has exactly $`4|S|`$ vertices. Support order
and the 2046 chain bound also hold under minimality among five-edge-connected
counterexamples. The earlier $`(n-1)/5`$ bound for general
small-support shores is also proved under five-connectivity
minimality when the shore is inclusion-minimal and supports either
at most five balanced types or six outside the triple-coincident
exception. The hypotheses are explicit; no
bound on the remaining atoms is claimed.

The [globally minimal marked-core formulation](MARKED-CORE.md)
uses the published Kochol-equivalent class directly, rather than
assuming that a shore inherits marked minimality. It reduces a
minimum to exactly three cubic marks and a quintic interior.
Contracting a cubic--quintic edge gives a cyclically seven-edge-connected
flowable graph with an all-flow opposite-pair constraint. Its
six-port exterior has positive contraction with at least fourteen
of the fifteen full pairings, forcing at least four of its six
permitted balanced types. The full six-type support and absorption
of a fourth cubic defect remain unresolved. A
[three-terminal star construction](MARKED-CORE.md#all-eight-nonzero-terminal-charge-fibres-are-positive)
also forces all eight nonzero zero-sum charge fibres at the three
marks to be positive; the zero fibre remains the missing one.
A [rigid-pair re-split](MARKED-CORE.md#rigid-pairs-permit-a-change-of-marked-vertex)
preserves the marked class and transports a cubic mark when the
chosen pair is opposite in every flow. Such a pair has distinct
endpoints. Maximizing the number of marked edges and then minimizing
the distance between marked components excludes a full-matching
four-type section on the first edge of a shortest path between
components, whenever the marked subgraph is disconnected. The
connected three-mark path instead gives a simple 5-regular,
5-edge-connected flowable contraction with a distinguished edge
outside every directed cycle in every modulo-three orientation.
Splitting off any pair at its root proves that all four other
minority positions occur and gives four smaller graphs with exact
edge-value rigidity relative to their cubic vertex.
A four-cycle through the distinguished edge would give a smaller
marked graph with only two cubic singleton three-cuts and an
additional relation satisfied by all nowhere-zero flows, beyond
the cubic equalities. Across an alternating four-cut, a relative
cap realizes every four-port type and transfers this relation to
a cubic value and a cap edge in a smaller graph. Reversing the
receiving shore while fixing the opposite interior forces the
receiving support to be a singleton. Its ports form two coincident
pairs at ordinary vertices, so the localized relation is nonincident.
Completely splitting one quartic endpoint then gives a smaller
graph retaining both the relation and three avoiding paths.
Three-cut localization reduces it further to a core with two
cubic vertices, one quartic vertex, quintic vertices elsewhere,
and only cubic-star three-cuts. A further split removes the last
quartic vertex, retaining a rigid ordinary-to-ordinary edge and
a relation independent of the ordinary flow equations and both
cubic equalities. Relational caps across the possible new small
cuts would convert to smaller admissible nonflow graphs at a
cost of five in the marked measure, so minimality excludes those
cut cases. Both splitting branches therefore reduce to a flowable
core with exactly two cubic vertices, quintic vertices elsewhere,
only the two cubic-star three-cuts, and three paths between the
cubics avoiding the distinguished edge. No bound on the number
or size of these cores is proved. If the four-cycle exterior has
no four-cut, a complementary degree-six tip split gives the same
core: among at least six loop-free cross choices, at most one
has a bad three-cut, by odd-minimum-cut compatibility in a
5-edge-connected quotient. Thus every four-cycle through the
original distinguished edge yields such a smaller relational
core, without proving a four-cycle exclusion.
A further relation-preserving pruning removes nontrivial four-
or five-cut shores away from the two cubics and distinguished
edge, and ordinary four- or five-cut shores crossed by that
edge. Full boundary support and small forbidden-type caps exclude
four-cuts separating the cubics. Choosing a least-measure
descendant then leaves only the possible four-cut around the
two adjacent cubics. The cubic-star three-cuts and other five-cuts
remain, and no bound on the remaining core is proved. These
reductions use the original marked-minimum budget.
Minimizing edge multiplicity after the marked measure also makes
the distinguished edge simple. Removing a hypothetical double
pair gives a four-cubic nonflow graph; its cut supports permit
a path-preserving pairing, and a switched-cap conversion excludes
the remaining bad three-shores. A further cap reduction shows
that neither cubic can be a common neighbor of the distinguished
edge's endpoints. For an ordinary triangle through that edge,
all three caps obtained by replacing its edges with a parallel
pair are admissible and flowable. A two-type exterior replacement
and a forbidden-pair conversion remove the third cap's five-shore
obstruction. The triangle's three edges are simple, and replacing
the triangle by a cubic star supplies at least one uniform-charge
section after its edges are deleted; both relative signs are not
established. These sections still have three cubic marks; other
ordinary triangles and unbounded core order remain possible.
A separate double-edge contraction followed by complete splitting
preserves the rigid relation and removes doubles away from the
distinguished edge. For an incident double, triangle simplicity
supplies an ordinary pairing partner, and the two-sided five-cut
pruning permits localization and completion of the split.
Thus the minimum relational core is simple; its order remains
unbounded by these arguments.
A full five-port support argument also removes every nontrivial
ordinary five-shore containing the whole distinguished edge.
Each deterministic sign uses at most two minority types; a
three-port reversal and the two-type exterior replacement force
the reduction. Consequently every nontrivial five-cut separates
the two cubics. Their stars and possible adjacent-pair four-cut
remain.
Two-type caps strengthen each separating five-shore's support
to at least four types. Preserving the boundary phase then
excludes both whole-edge placements of the distinguished edge.
Any surviving nontrivial five-cut crosses that edge, and its
opposite-cubic shore supports exactly the four minority types
other than the crossed port. A wire cap selecting the missing
type and one supported type gives a smaller relational core,
excluding this last case. Every cut of size at most five
is therefore a vertex star, except possibly the four-cut around
the adjacent cubic pair. Core order is still unbounded by these
arguments. A separate explicit four-vertex cap extracts the
boundary majority as its cubic phase on all five types.
Every ordinary six-shore in the minimum core is the full
ordinary vertex set, and then the two cubics are nonadjacent.
The proof first obtains at least nine balanced boundary types,
whole-edge containment, and two-star descents controlling the
uniform state. Exterior reversals and equality caps leave at
most two coincident boundary pairs. Pairing closures with at
most one deleted loop then exclude all exterior coincidences.
A symbolic argument with normalized balanced vectors shows
that full pairing coverage and full equality coverage cannot
coexist on a proper shore. No finite sign-family enumeration
is used. The full ordinary shore with nonadjacent cubics,
six-cuts separating the cubics, and unbounded core order
remain possible.
A six-cut separating the cubics is also reduced unless the
whole distinguished edge lies on the side opposite its
distinguished cubic, or one shore is a cubic with an ordinary
neighbour. The one-cubic shore supports either a complete
cubic--quintic equality cap or all balanced types. These give
a smaller relational core or an admissible three-mark
nonflow graph, including when the distinguished edge crosses
the cut. If the distinguished cubic has a boundary port,
its coordinate phase supplies another supported cap and
excludes that case too. A remaining nontrivial separating
six-cut therefore has that cubic entirely inside its shore,
six distinct boundary endpoints on that side, and the whole
distinguished edge on the opposite side. A one-loop closure
proves the endpoint restriction by reducing its cubic phase
to one of two ordinary wire values. On the opposite side, either
all endpoints are distinct, or there are three coincident pairs
and exactly their four all-opposite balanced types are missing.
In the latter case the uniform type occurs and the marked edge
avoids all three coincident vertices. Its pair-charge responses
have one cyclic sign pattern, while each uniform charge permits
both marked-edge values. Consequently the distinguished-cubic
shore has no uniform section and supports all ten balanced types.
The resulting linear relation on the triangle-added cap is only
asserted for nowhere-zero flows. In the distinct case,
the distinguished-cubic shore supports all ten balanced types;
the possible missing opposite-side type and its unspecified phase
are retained. The internal distinguished shore also has a
zero-boundary flow. Every two-charge section has both cubic
phases; for any four terminals all three balanced types occur
and at least two have both phases. These mixed-section results
do not establish the six-charge phase coupling. If the opposite
shore's uniform star cap fixes the ratio of its two cubic phases,
simultaneous splitting and cap localization reduce it to a smaller
core with nonadjacent cubics, only cubic-star three-cuts and no
four-cuts. A [least core in this conditional phase class](MARKED-CORE.md#a-least-phase--phase-core-has-no-nontrivial-five-cut)
is simple and has no nontrivial five-cut. Full five-port support and
a constant cubic phase allow the majority extractor to replace a
proposed separating shore before simultaneous splitting. The
phase--phase core itself is not yet excluded. A
[compatible splitting argument](PHASE-CORE-SPLITTING.md) then gives
a smaller graph with one cubic and two ordinary edges whose normalized
joint values realize exactly three of the four sign pairs. The proof
handles coincident root ports and retains every other flow sector;
this three-corner response remains unresolved. A
[minimum three-corner core](THREE-CORNER-CORE.md) has disjoint marked
endpoints. A [five-cut continuation](THREE-CORNER-FIVE-CUTS.md) excludes
all nontrivial five-cuts, using the intrinsic seven-port flexibility,
phase-cap cleanup and a full-support coordinate cap. Every cut through
size five is a vertex star, and every double edge meets a marked
endpoint. The fork
case returns to the separate two-cubic phase minimum; it does not use
an edge-pair conversion with too many marks.
A [global four-colour network](GLOBAL-WITNESS-NETWORK.md) expands the
three-corner core into a bipartite cubic/quartic factor problem,
preserving its full marked support under every partial restoration.
A uniform matching version retains all zero-valued matching sectors
as an exact family of graphical switches. Routing paired quartics
preserves support by a union, not flow counts. These simultaneous
constraints give a structural compression target; a finite-core or
order bound remains unproved.
A [global single-zero witness](GLOBAL-SINGLE-ZERO.md) gives a forbidden-
corner flow vanishing only on any chosen ordinary edge with both endpoints
away from the marked endpoints. If no such edge exists, the core has at most eight vertices.
The forbidden-corner affine space is therefore covered by cographic
edge-zero hyperplanes with private points outside at most sixteen
exceptions. This bounds defect size, not core order; general
irredundant-cover bounds do not exclude the resulting density.
A [bounded-boundary reduction](GLOBAL-SINGLE-ZERO.md#6-full-partition-criticality-preserves-a-bounded-boundary)
reaches full criticality under arbitrary vertex partitions after at
most four identifications. It retains at most seven boundary vertices
of total degree at most 48, quintic vertices elsewhere, and a private
witness for every edge; the original core has at most five more vertices.
Every pair of quotient vertices admits some nonzero boundary transfer.
For ordinary pairs this transfer can be balanced; adjacent pairs admit
both signs. Each balanced witness gives a zero-outgoing cut in one
direction and a cut with at most one outgoing edge in the other;
incoming edges are uncontrolled.
The [retained cut-packing budget](GLOBAL-SINGLE-ZERO.md#7-disjoint-cut-deficits-and-boundary-support)
bounds the total deficit of disjoint shores by seven, with a stronger
threshold for shores whose original preimages are nonsingletons.
A [bounded cubic closure](GLOBAL-SINGLE-ZERO.md#8-a-bounded-cubic-closure-sharpens-the-boundary-reduction)
uses the same seven deleted incidences to force minimum degree three
and between five and seven nonzero boundary entries. One added tree
and at most one identification give a zero-boundary fully critical graph
with four or five cubic vertices in specified tree positions. The
ordinary order is still unbounded by the argument. The
[separator continuation](CUBIC-FRAME-SEPARATORS.md) shows that this closure
is three-vertex-connected: any separator would force degree five at an
identified tree vertex whose retained incidence count forces degree at
least six. The [global low-cut continuation](LOW-CUT-STRUCTURE.md)
shows that every four-cut of a four-cubic closure has a quartic-singleton
or adjacent-cubic-pair shore. A five-cubic closure has one precisely stated three-versus-two
response exception. Every five-shore without a cubic is a quintic singleton,
including those meeting the exceptional frame. In that five-cubic exception,
the [retained reconstruction yields a smaller four-cubic piece](FOUR-CUBIC-PIECE.md)
that is fully critical and three-vertex-connected, with a controlled frame.
Choosing the closure tree as a path also gives a
[simultaneous three-wire replacement preserving the full marked response](FULL-RESPONSE-WIRE-DESCENT.md).
The smaller one-cubic graph retains all three allowed corners and only its
cubic-star three-cut; possible four-cuts still prevent applying the original
response minimum. A separate
[closed seven-shore descent](SEVEN-SHORE-CRITICAL-DESCENT.md) retains the
prescribed boundary and individual nonzero incidences through arbitrary
critical quotients. The exceptional five-cubic cut reduces within that class
to a five-support bordered core with a four-cubic closure. The old capacity
and order-recovery bounds are not transferred. A subsequent
[connected cubic-tree elimination](CONNECTED-FOUR-CUBIC-ELIMINATION.md)
uses simultaneous degree normalization and a source-matched tame-canvas
theorem to exclude both connected four-cubic trees. The five-support
terminal closure therefore has an isolated old zero-boundary cubic beside
its added three-vertex path; its supported degree-two alternative is
excluded. From that remaining placement, a
[protected-wire normalization](PROTECTED-WIRE-NORMALIZATION.md)
produces a two-cubic phase/edge graph, removes even vertices, and uses a
three-connector expansion to normalize all remaining degrees while retaining
three paths avoiding the distinguished edge. The resulting quintic graph
contradicts the original ordinary-edge minimum. This excludes the five-support
terminal and the exceptional five-cubic four-cut that descends to it.
Its broader placement lemma also excludes seven-support fusions leaving a
three-vertex cubic path plus an isolated cubic, without requiring all five
path attachments to have distinct endpoints. For the two-disjoint-edge
placement, an [exact simultaneous replacement](TWO-PAIR-RESPONSE-DESCENT.md)
retains all three marked responses. The
[original-six-shore extension](ORIGINAL-SIX-SHORE-EXTENSION.md) restricts this
initial graph's four- and five-cuts. A
[two-wire normalization](TWO-WIRE-RESPONSE-NORMALIZATION.md) then gives a
strictly smaller one-cubic/quintic graph with the full response and two
protected connectivity bounds. Every remaining four-cut separates the
cubic from a fixed marked endpoint and crosses at most one marked edge.
Those four-cuts still prevent applying the original response minimum;
the original six-shore extension is not asserted for normalized descendants.
They form a [canonical chain](CANONICAL-FOUR-CUT-CHAIN.md): every intervening
layer is connected with even order and boundary six or eight, and two
interfaces share at most one edge. At most four runs have different marked
endpoint membership. An [exact prefix replacement](FOUR-CUT-CHAIN-PUMPING.md)
now preserves that response, repeated port owners and truncated cut profiles.
It strictly decreases the measure and gives an explicit finite bound on the
number of four-cut interfaces. A [joint shore cleanup](TERMINAL-FREE-SHORE-CLEANUP.md)
interleaves that splice with full-support five-shore contraction and
six-shore removal, retesting the current graph after every strict decrease.
The output has no nonsingleton five-shore or any six-shore avoiding the five
designated vertices, at most two marked-crossing interfaces, and at most
$`2N_0+2`$ interfaces in total. Layers within each terminal-membership run
have boundary eight and disjoint interfaces. Their orders and those of the
end pieces remain unbounded by this argument.
An [arbitrary-boundary patch reduction](FULL-SUPPORT-PATCH-REDUCTION.md)
now gives strict descent whenever a nontrivial region avoiding the five designated
vertices has full balanced boundary support. It preserves the response
and protected cuts through even splitting or an odd-boundary expansion;
a spanning $`\mathbf Z_3`$-connected subgraph is sufficient. A theorem
forcing such a patch in a large cleaned core remains missing.
A [new least-measure choice inside the normalized class](LEAST-NORMALIZED-CRITICAL-REBUILD.md)
rebuilds private edge-zero witnesses and full boundary criticality without
assuming the original reconstruction survives normalization. The quotient
has at most seven boundary vertices of total degree at most 48. Its
disjoint-cut deficit is eight; signed incidence charging gives a four- or
five-cubic closure with measure at most $`\mu(T)+9`$. The four-support
extreme forces an already excluded cubic placement, so support is at least
five and at most one old vertex contributes a cubic. A uniform quartic
count and the protected normalization initially leave five cubics with
$`(a,b)=(0,7)`$ or $`(1,6)`$. The
[completed six-support descent](CENTRAL-SIX-SUPPORT-DESCENT.md) excludes
the latter, so the current alternative is $`(a,b)=(0,7)`$; a later
criticalization may still leave four cubics.
In the intermediate [six-support branch](SIX-SUPPORT-BUNDLE.md), saturation fixes three
boundary signs of each kind and permits an initial cubic $`P_5`$ closure.
The exceptional preimage is a triple-edge pair. An exact equal-measure
rewrite gives a least normalized representative with at most four
four-cut interfaces, while leaving layer and endpiece orders open.
A [one-endpoint patch reduction](ONE-ENDPOINT-PATCH-REDUCTION.md) preserves
the full response and protected cuts with representative orders one or
two according to boundary parity. It proves that one-endpoint five-shores
are singletons and six-shores omitting the cubic and low anchor have order
two. Thus a layer with exactly one of the other three marked endpoints
has order two; multiple-endpoint layers and the endpieces remain open.
A [boundary-cancellation and fusion argument](SIX-SUPPORT-CRITICAL-FUSION.md)
restricts the exceptional vertex's neighbor signs. Any proper criticalization
of the chosen initial cubic path must fuse its central vertex with one
ordinary old vertex. A [strict normalized descent](CRITICAL-FIVE-PATH-DESCENT.md)
now excludes the initial critical five-cubic path: its six-shores have
full support, and retained bag losses pay for a smaller normalized core.
The [central-fusion continuation](CENTRAL-SIX-SUPPORT-DESCENT.md) cancels
within-pair repeated owners and chooses both wire pairings simultaneously,
retaining cross-family repetitions. Its protected-cut proof and original
bag credits give another strict descent in the same normalized class.
Together these exclude the six-support branch. Original port history is
not transferred, and the seven-support branch and ordinary order remain open.
A [seven-port choice](SEVEN-SUPPORT-PATH-CHOICE.md) handles an initially
critical path in that remaining branch. It retains the possible ordinary
quartic in the six-shore proof; at most one majority-port triple can obstruct
the simultaneous pairing choice. The resulting three-corner graph has both
protected bounds and no nonstar four-cut before degree normalization.
A [single-graph normalization](INITIAL-SEVEN-PATH-ELIMINATION.md) then
preserves the small-cut exclusions using local connectivity five between
ordinary vertices and three to the cubic. Direct quartic removal handles
its marked loop by the existing phase converter; shared marked owners
remain allowed. Paid bag credits return a graph below the original
minimum, excluding the initially critical seven-support path. A
[proper-quotient elimination](PROPER-SEVEN-PATH-ELIMINATION.md) then uses
exact bag credits and a simultaneous reference choice to exclude the
remaining four-cubic quotients. This proves that the stated normalized
class cannot have an entry strictly smaller than the fixed original
three-corner minimum, and excludes the particular two-pair reconstruction
that supplies one. An arbitrary three-corner core is not yet shown to
yield such an entry. The earlier marked-path, distinguished-four-cycle
and fixed-phase gates remain conditional; phase freedom at the upstream
uniform-charge cap and the full conjecture are not concluded.
Separately, an [original-seven-shore extension](ORIGINAL-SEVEN-SHORE-EXTENSION.md)
proves that every balanced nonzero boundary tuple extends on a proper
ordinary seven-shore of the original three-corner minimum. Its complement
mass pays the strict return in both path alternatives, without a normalized
entry assumption. Full support and one degree-seven normalization then
force every such shore to contain a whole marked edge. This does not
apply to the seven exposed incidences of a graph with two internally
deleted marks, nor to arbitrary normalized descendants.
A [separate exact-response reduction](GAMMA-ONE-MISSING-TYPE.md) addresses
the exposed seven-port graph when its chosen initial path closure is fully
critical. Direct removal of an even marked owner leaves a source-bag credit
unused, forcing that quotient to have no nontrivial bags. Twenty equal-measure
pairing replacements then force exactly twenty of the twenty-one balanced
boundary types: one original type remains missing. The whole-mark theorem
is used only on a genuine original shore with zero internal marked-edge
contribution. The [boundary-rigidity continuation](GAMMA-BOUNDARY-RIGIDITY.md)
also forces zero bag loss in the proper-cap alternative, within the retained
seven-support case. Original-six-shore extension then excludes every
nonsingleton six-shore of the direct seven-tip graph. It supplies all twenty
pairings and the same exact twenty-of-twenty-one response without an initial
cap criticality assumption. This does not transfer a central fusion's tensor;
the proof returns to actual original shores. No identity excluding the
remaining support pattern or order bound is inferred.
Its [strengthened cut profile](GAMMA-BOUNDARY-RIGIDITY.md#7-the-strengthened-cut-profile)
puts every proper ordinary nonsingleton tip-graph cut at size at least eight.
The exposed graph's only four-cuts are its seven charged singleton stars,
and every nontrivial five-cut splits the labels three versus four. The
checked canvas theorems still fail their singleton degree hypotheses;
their standard repair introduces a tip of unbounded degree.
The [full seven-owner response](SEVEN-OWNER-BOUNDARY-RESPONSE.md) permits
zero boundary entries as well. Two-star caps and exact removal of their
lone quartic prove all balanced six-entry extensions; smaller marked
caps give all supports through five. Thus exactly 727 of the 729 balanced
vectors occur, with only the two globally opposite original vectors absent.
This does not yet produce a switch to either missing vector.
It also [flows the supported-center fusion](SEVEN-OWNER-BOUNDARY-RESPONSE.md#7-a-supported-center-fusion-has-a-six-entry-flow)
directly. A [coupled extension](SEVEN-OWNER-BOUNDARY-RESPONSE.md#8-an-opposite-pair-coupling-excludes-every-proper-cap-quotient)
carries each six-tuple together with some opposite nonzero charges at
the omitted owner and an unsupported vertex, flowing the other center
fusion as well. No proper infeasible cap quotient remains; the initial
forbidden five-cubic path cap is fully critical and remains unresolved.
Its [cyclic six-cuts form two disjoint chains](FIVE-CUBIC-SIX-CUT-CHAINS.md),
located at the two internal cap edges. Layers are connected, have even
order and boundary eight or ten. An
[exact original-prefix replacement](ORIGINAL-SIX-CHAIN-PREFIX-BOUND.md)
bounds each chain by an explicit finite signature count, while layer
and region orders remain open.
Globally there are at most two disjoint three-owner five-cut label sets.
A [choice of the forbidden path cap](FIVE-CUBIC-SIX-CUT-CHAINS.md#7-a-cap-choice-avoids-every-cyclic-six-cut)
avoids both, leaving a fully critical cap with no cyclic cut through
size six. A [stronger simultaneous choice](FIVE-CUBIC-SIX-CUT-CHAINS.md#8-a-simultaneous-choice-raises-every-five-cut-contribution-to-eight)
raises every exposed five-cut contribution to at least eight.
A [six-cut label argument](SIX-CUT-LABEL-PACKING-AND-CAP-CHOICE.md) makes the
choice simultaneous through size seven, up to one majority-owner
configuration. The [exceptional phase return](EXCEPTIONAL-MAJORITY-PHASE-RETURN.md)
excludes that configuration using the original marked minimum.
Thus some forbidden fully critical path cap has no cyclic cut through
seven. A [seven-port minimum transfer](SEVEN-PORT-MINIMUM-TRANSFER.md)
makes the retained exposed graph minimum among all failed quintic
fragments with the same physical tuple and five-connected tip closure,
allowing repeated port owners. A fixed-port contraction excludes every
$`K_4`$, and a [wheel reduction](WHEEL-FREE-SEVEN-PORT-CORE.md) excludes
all remaining wheels from both the exposed graph and selected cap.
Their orders remain open. Each [edge-sharing triangle component](TRIANGLE-COMPONENT-STRUCTURE.md)
is an exact triangle-tree, with at most two components through a vertex;
the attachment structure is not bounded. Separately, a
[unit-defect boundary formulation](UNIT-DEFECT-BOUNDARY-BISECTION.md)
gives connected extremal negative shores and a bipartite subcubic
support graph. Its [balanced support exchanges](UNIT-DEFECT-BOUNDARY-BISECTION.md#6-one-missing-incidence-still-permits-full-augmentation)
show that every $`k+k`$ vertex set spans at most $`3k-2`$ support
edges; at equality, the exchange preserves the weak class with exact
new-shore conditions. A [physical component matching](MONOCHROMATIC-COMPONENT-MATCHING.md)
then gives an exact orientation with two signed component defects for
every member of that weak class. At a monochromatic-edge minimum,
[two excess components force a nonempty middle](TWO-EXCESS-MIDDLE-EXCHANGE.md).
A [cubic patch exchange](EXCESS-CORE-CUBIC-EXCHANGE.md) from an excess
core to the opposite colour filters the full negative family and
strictly decreases a separate potential counting the middle.
Its minimum excludes such patches; their existence is not forced.
A [directed extension](DIRECTED-EXCESS-CORE-EXCHANGE.md) allows
selected trees and unicyclic pieces with neutral paths of either
colour. Both orientation errors and all unused physical incidences
remain; the middle decrease pays the path cost in the same potential. The [rooted quintic extension](DIRECTED-EXCESS-CORE-EXCHANGE.md#9-rooted-full-quintic-merges-outside-the-core) permits full four-in, one-out merges outside the core, with a strict decrease that pays all physical incidences. A rooted support is still required.
An [orientation-free criterion](ORIENTATION-FREE-RELAY-CRITERION.md) is exact for each fixed balanced support choice: outside Hall inequalities produce the full physical relay packet. Selecting the required triples remains open.

A [collective component selection](COLLECTIVE-EXCESS-COMPONENT-CONGRUENCES.md) places the eligible excess-core vertices on at most eight paths. When at least thirty-two are present, it selects balanced support satisfying all outside-component totals and avoiding the negative pole. Singleton and proper-shore Hall conditions, and an order bound, remain open.
A [selected-relay augmentation](SELECTED-RELAY-RANK-AUGMENTATION.md) gives a sufficient rank threshold for a complete packet satisfying all Hall conditions. Physical predecessor basins provide its arms at all but at most three eligible vertices. The exact rank inequality at a potential minimum is proved; forcing a violation remains open. Its [physical path-column refinement](SELECTED-RELAY-RANK-AUGMENTATION.md#8-physical-path-columns-remove-relay-interior-rank-cost) removes the cost of long selected relay interiors, retaining directed branch vertices and the same forcing gap. A [weighted basin extension](WEIGHTED-ROOTED-BASIN-TENSORS.md) uses higher augmentation order and proves that every port-overlap connector graph is a path forest without a selected directed return. Its incoming-basin transfer retains all physical roots and incoming incidences in two states; the actual support-rank and disconnected-overlap gaps remain explicit. The [all-choice continuation](ALL-CHOICE-ACYCLICITY-AND-INCOMING-FUSION.md) proves simultaneous directed separation and a two-root incoming fusion; packing these fusions and controlling the three-way interface remain open. A [three-root fusion](THREE-ROOT-FUSION-AND-RANK-GAIN.md) removes two actual support coordinates and absorbs terminal incoming paths; its weighted gain is exact for a fixed sector, with no packing or order bound. The [recursive private-core reduction](PRIVATE-CORE-HEAD-ELIMINATION.md) retains three socket families and balanced selected sharing while eliminating all shared double and full two-plus-one-plus-one heads. Its compatible-sector excess does not decrease; the remaining three-way interface and original order are unbounded. A [whole-island reversal](TIGHT-MIDDLE-ISLAND-REVERSAL.md) excludes, at the refined minimum, an arbitrary owner-free middle region whose entire boundary lies in C and has exactly three incidences at every touched vertex. The [two-sided extension](TWO-SIDED-MIDDLE-ISLAND-REVERSAL.md) permits the entire boundary to lie in R union C and proves the same exclusion with both extremal shores retained. At the same refined minimum, every nonempty union of owner-free middle components must expose a one-or-two-incidence neighbor; the residual interface and order bound remain open.

The [middle-first retained-path theorem](MIDDLE-FIRST-RETAINED-TRANSFER.md) uses a separate minimum that prioritizes middle size. Rooted packets then have a strict return without monochromatic cores. A one-to-one island transfer would also shrink the middle, so every island with the stated residual boundary has an exact internal tight separator. Path existence, separator absorption and an order bound remain open.

The [global middle-response theorem](GLOBAL-MIDDLE-BINARY-RESPONSE.md)
allows arbitrary binary modulo-three reversals on the entire middle,
including all seven owners. Any reversal using a complete triple
terminal would shrink the middle. A physical spanning forest gives
$`b_{\mathrm{low}}+o+2h\ge5c-6r_c`$; certified cactus pools strengthen this
boundary budget. Owner endpoints, mixed internal color changes and
all unused edges remain explicit. A sufficiently dense nonzero pool
and an original graph-order bound are still unproved.
A [forced nonzero spanning pool](NONZERO-SPANNING-MIDDLE-POOLS.md)
now permits overlapping cycles: a connected deletion order retains at
most two co-oriented later edges at each vertex, giving an empty-only
binary null response. Its exact branching credit strengthens the same
whole-star inequality. A sufficient lower bound on that credit and an
original-order bound remain open.

The [anchored private-response family](ANCHORED-PRIVATE-PAIR-RESPONSES.md)
keeps the actual weak orientation fixed while making every private
reference difference binary-indecomposable. The resulting physical pools
have signed zero-response coefficient one on every restriction. Complete-pair responses and
the two actual fillings of each private edge retain the full source;
useful density and simultaneous terminal selection remain unproved.
The [pair-supported induced restriction](PAIR-SUPPORTED-CRITICAL-RESTRICTION.md)
removes nonpole degree-two support vertices while preserving an absent
pushed boundary, the two pole errors, the actual private family and full
vertex-identification criticality. Every omitted edge keeps its literal
reference current. The abstract restriction alone does not assert
preservation of the original owner pattern or weak-set minimum, and the
remaining higher-degree core is not bounded.
The [reanchored three-cut restriction](THREE-CUT-CRITICAL-RESTRICTION.md)
then changes the actual reference while shrinking the common support,
allowing every degree-two support vertex and nontrivial three-cut to be
removed. Full pushed-boundary criticality and all literal exterior data
survive. The terminal support and physical graph are essentially
four-edge-connected, or the two-vertex exception. The reference may change;
preservation of the old weak minimum is not guaranteed, and the core order
remains unbounded.
The [original-coordinate ledger and two-state compression](ORIGINAL-MINIMUM-AND-TWO-STATE-COMPRESSION.md)
now retain the original seven-owner data through each recorded physical
return. An exact pole rectangle preserves a fixed original selected set.
For a three-cut with both poles on the retained shore, a two-state exterior
is represented by one labelled nonzero edge with two complete physical
branch realizations. The original minimum is exactly the minimum of the
objective evaluated after that return; it is not asserted to be the ordinary
unweighted minimum of the compressed graph. Accumulated boundary charge,
state weights and the remaining core order are not bounded.
A [directed-path continuation](ORIGINAL-MINIMUM-AND-TWO-STATE-COMPRESSION.md#18-the-exact-directed-path-criterion-for-a-two-state-branch)
characterizes when the two branch states preserve every omitted selected
bit. In that case, recursive original physical paths retain the exact
fixed-selected-set orientation fiber and pole rectangle. The required
path and a bound on its zero-outgoing obstruction shores remain unproved.
The [internal-release and selected-transfer theorem](INTERNAL-RELEASE-AND-SELECTED-TRANSFER.md)
enlarges that criterion to all internal comparison edges. A failed branch
has a simultaneous transport with exactly one unit of three-unit-flow
deficiency and a connected core realized by two original pair references
with one common exterior. Their exact energy and negative-family formulas
retain the uncontrolled exterior contribution; no minimum descent or
order bound is inferred.
The [complete common-family comparison](COMMON-CORE-NEGATIVE-FAMILY.md)
shows that shared negative shores avoid or contain the entire reversal
core. It gives an exact reachability test and closed-set product for that
family. The integral interpolations generally have many boundary defects,
so neither an original weak-set realization nor a minimum descent follows.
The [minimal-transfer rank and charge bound](MINIMAL-TRANSFER-RANK-AND-CHARGE.md)
suppresses all neutral path vertices using the original minority-degree
profile. With $`2k`$ changed selected vertices, at most $`k-1`$ have
the larger used degree. It bounds the compressed cycle rank and forces
unused original incidences, counting unchanged internal edges twice.
Its [whole-cut private-row continuation](MINIMAL-TRANSFER-RANK-AND-CHARGE.md#8-one-affine-cographic-code-for-every-edge-subset)
retains the exact three-defect midpoint on every cographic quotient.
With $`z`$ neutral path vertices, independent connections supplied by
unused original edges have rank at least $`\lceil(5k+6z)/8\rceil`$.
This uses the full original cut and seven-owner profile. An upper bound
on that attachment rank, control of the shared exterior and a bound on
$`k`$ remain open.
The [unused-path packing and fiber detours](UNUSED-PATH-PACKING-AND-FIBER-DETOURS.md)
give at least $`\lceil(5k+6z)/32\rceil`$ vertex-disjoint unused
original paths. A joint refinement preserving the old selected set
gives two integer potentials: every unchanged, free, directed connection
between comparable core endpoints is at least as long as each directed
core path between them. Paths with turns have no switch state when
their other incidences stay fixed. The required orientation, free-domain
and comparability selection is not forced by the undirected packing.
The [simultaneous coherent-path criterion](COHERENT-PATH-FIBER-CUTS.md)
replaces an entire edge-disjoint path family by endpoint edges while
retaining every interior vertex and unused incidence. One integral cut
system decides coherence in the original selected-set fiber. Restricting
to the exact closest-state face also preserves physical distance and a
designated transfer core. Failure gives a canonical family of minimizing
shores; attachment rank does not yet exclude those certificates.
The [fractional coherent-path packing](FRACTIONAL-COHERENCE-AND-TIGHT-COMPONENTS.md)
couples all candidates in one optimization. At an extreme solution,
the number of fractional paths is at most the increase in tight
strongly connected components. Dropping those paths gives an actual
coherent family in the same original fiber, with the corresponding
weight loss. An optimal cut dual can be chosen laminar when its
saturated-path charges are retained. Bounding this new component
fragmentation from the original critical source remains open.

The [full-change attachment bound](FULL-CHANGE-SUPPORT-AND-COMMON-PATHS.md)
includes both changing ports and supplies at least
$`\lceil(5k+6z+2)/32\rceil`$ vertex-disjoint paths unchanged in
both states. Their common orientation fiber preserves the original
selected set; preserving the former fixed exterior still requires a
separate argument. In a fiber allowing both endpoints on every free
edge, the [tight-component turn criterion](TIGHT-COMPONENT-TURNS-AND-FRACTIONAL-COHERENCE.md)
shows that each connected fractional block of an extreme point contains
a path with net multiplicity at least two at one tight component or nonzero turns
at at least four components. Otherwise an integer forest-incidence
system forces integrality. The original private family has not yet
excluded or bounded these exceptional paths.

For [freely paired common-fiber paths](FREELY-PAIRED-COMMON-FIBER-PATHS.md),
the original minority table gives a stronger integral statement.
After fixing the incidences at at most four exceptional vertices, each
terminal bipartition has an exact vertex-disjoint directed-path minimum-cut
formula, invariant throughout the common original selected-set fiber.
The undirected packing loses at most four paths, but no directed lower
bound follows yet. A [bipartite orientation-fiber diagnostic](UNBOUNDED-TURNS-IN-BIPARTITE-ORIENTATION-FIBERS.md)
has arbitrarily many independent half-integral fixed-path obstructions
despite bounded degree and an actual closest-state face. It does not
supply the original missing boundary or private-response family.
The [private-row bottleneck comparison](PRIVATE-ROWS-WITH-A-SINGLE-DIRECTED-BOTTLENECK.md)
retains a zero-private row at every edge of a simple quintic graph,
a connected atomic change and growing unused attachment rank. Yet its
freely paired directed packing is one throughout the common integer
fiber. Its zero boundary is flowable: the original absent-boundary,
criticality and seven-owner minimum hypotheses remain essential.

No general repairing choice or size bound is forced.
The earlier
closure placement and order conclusions are not transferred.
Five-cubic closures with only standard four-cuts and ordinary order remain
open. A
[classical critical-chain comparison](CRITICAL-CHAIN-COMPARISON.md)
shows why criticality and balanced transfers alone do not bound order:
that unbounded family has deficit eight and is excluded by the original
reconstruction's budget seven. Its [closest-response calculation](CRITICAL-CHAIN-COMPARISON.md#5-the-actual-critical-source-and-two-pair-rows)
retains absence, full criticality and ordinary quintic poles, yet has
growing unused attachment rank and zero directed packing throughout its
common integer fiber. The transfer is neutral, so it does not supply the
original selected three-unit core. The chain's exclusion is not inherited
from the new deficit-eight bound alone. An order bound or a feasible flow from the full simultaneous
hypotheses remains open.
In the original relational core, adjacent-pair shores remain; no
core-order bound is asserted.
Eliminating this all-flow restriction, or proving an effective
response-preserving compression to bounded cores, remains open.
The [bounded venue refresh](venue-refresh-20261130.json) records
the November 30 eligibility searches and their limits; no full
resolution was identified. The note uses the
published cyclic-seven conclusion, not the thesis's cyclic-eight
claim.

The [support-uncrossing note](FIVE-PORT-EXTENSION.md) proves a forbidden configuration of three six-edge cuts and an affirmative contraction criterion: submodularity of the rounded terminal cut capacities guarantees a positive prescribed five-port coordinate. It also records full prescribed support with at most six odd vertices as a supporting corollary using Mader splitting-off, without a new-discovery claim. Its [maximal-choice reduction](FIVE-PORT-EXTENSION.md#a-failed-maximal-choice-forces-a-crossing-with-at-most-one-edge) shows that a failed maximal selection produces tight witnesses whose exclusive shores have at most one connecting edge. These can be chosen to supply an [exchange triple](FIVE-PORT-EXTENSION.md#the-crossing-can-supply-a-candidate-exchange-triple) that repairs the four associated inequalities. Controlling all other blocking cuts, and hence proving universal augmentation, remains open.

The [exchange attempt](EXCHANGE-ATTEMPT.md) and [frozen-bisection certificate](FROZEN-BISECTION.md) record why single-vertex exchanges and a bipartite cubic factor do not supply the missing universal section-selection argument.

On any paired set of quintic vertices, the induced cut and its isolated vertices bound how many assignments of opposite divergence signs extend. The fraction can be exponentially small for every pairing in a nonbipartite nine-port graph with a feasible prescription and all nontrivial cuts of width at least eight. [Paired divergence signs and an exact cut criterion](INDEPENDENT-PAIRS-OF-QUINTIC-DIVERGENCE-SIGNS.md).

After contracting matched vertex pairs, a zero current on a pair of parallel wires leaves a sign to choose. A theta among these zero bundles guarantees extension for every residual current on its component, and cactus components have a linear-time test. For two-sheet Cartesian bundles the resulting three-flow criterion depends only on bridges and cycle parity in the signed base. [Matched current lifting and the two-sheet classification](A-THETA-SUBGRAPH-LIFTS-MATCHED-CIRCUIT-CURRENTS.md).

A single directed-cycle reversal can restore an edge whenever its contraction has circular flow index below three. At two adjacent quintic vertices, a connectivity-preserving removal and rewiring always exists. Every such smaller rewiring of a vertex-minimal counterexample has circular flow index exactly three. [Cycle reversals and four-edge-connected rewirings](CYCLE-REVERSALS-AND-FOUR-EDGE-CONNECTED-REWIRINGS.md).

For a simple core whose five-edge cuts all isolate vertices, the
[balanced-blocker reduction](FIVE-PORT-EXTENSION.md#in-a-simple-essential-core-all-balanced-tight-blockers-can-be-repaired)
chooses an exchange satisfying every tight constraint with equal
selected and unselected counts. Its proof uses the nested six-edge
cuts separating the minority edge and a pairing inside their layers.
The [simultaneous zero-residual reduction](FIVE-PORT-EXTENSION.md#zero-residual-tight-constraints-can-be-repaired-simultaneously)
also satisfies every tight constraint with residual zero. Tight
constraints with a strict selected majority and residual one or two,
and slack-one constraints, still prevent a general augmentation conclusion.
Independently of the simple-core hypotheses, a terminal lying outside
all sets with residual at most one admits a
[globally feasible single swap](FIVE-PORT-EXTENSION.md#a-terminal-outside-all-residual-one-sets-admits-a-feasible-swap)
with any selected terminal in its minimum tight set. This relocates a
selected terminal; a terminating augmentation procedure remains open.
For 5-regular cores, the
[residual-one decomposition](FIVE-PORT-EXTENSION.md#residual-one-swap-blockers-split-into-disjoint-pieces)
also identifies every feasible swap inside a minimum residual-one
region. If no nonempty set has residual zero, every unselected
terminal except the minority neighbor admits a feasible single swap.
The proof uses disjoint blocking pieces and the degree-five equations.
The [internal-state reduction](FIVE-PORT-EXTENSION.md#internal-swaps-reduce-a-zero-shore-to-connectivity-one-two-or-four)
shows that an internal selected-to-unselected connectivity of exactly
three permits a feasible swap that splits a minimal zero shore.
Repeating these swaps reaches a three-port release or a mixed shore
with only connectivities one, two, and four. Connectivity-four swaps
preserve its zero-shore family; forcing a further split or a net
augmentation remains open.

An independent [variational initial section](FIVE-PORT-EXTENSION.md#an-unrooted-variational-section-excludes-all-supercritical-modulo-three-packets)
chooses balanced divergences $\pm3$ satisfying every cut inequality
of size at most twelve. Global weighted energy minimality excludes
every modulo-three packet among edges carrying current magnitude
greater than one; those edges consequently form a union of two
forests. The proof uses finite equal-marginal weights and a correlated
charge transfer. Larger cut inequalities and compatibility with a
prescribed root boundary remain unresolved.

The [one-hole linkage argument](FIVE-PORT-EXTENSION.md#protected-linkages-in-a-one-hole-section)
simultaneously reduces a smallest 5-edge-connected counterexample to a
5-regular contraction-critical graph. A flow after deleting one edge
has two balanced endpoints. Two directed paths from the first endpoint
and two directed paths into the second give an explicit repair whenever
their remote ends are adjacent. Thus the corresponding two-path sets
must have no connecting edge in an unrepairable section. Protected
three-fans also give repairs. Forcing one of these configurations by
changing the missing edge remains open; reversing cycles within a fixed
outdegree section cannot change the relevant directed cut capacities.

## Target and sources

Tutte’s conjecture asks whether every finite 4-edge-connected graph admits a nowhere-zero 3-flow. The equivalent modulo-three form is an orientation with outdegree minus indegree divisible by three at every vertex. Parallel edges are allowed, with no effect from deleting loops. The planar dual background is in Tutte’s chromatic-polynomial paper. Prałat and Wormald state the unrestricted conjecture and its known equivalence to the restriction to 5-regular 4-edge-connected graphs, and prove an asymptotic result for that restriction. [Tutte](https://doi.org/10.4153/cjm-1954-010-9) · [Prałat–Wormald](https://arxiv.org/abs/1503.03572)

The November 24, 2026 source check found the 2013 six-edge-connectivity theorem, separate work on almost-even graphs, and 2026 results for forbidden cuts and for modular spanning-tree packing. Those sources leave the unrestricted 4-edge-connected statement open. The cut extension below uses prescribed divergence on a shore, which is stronger than finding some flow when no boundary directions are prescribed. Priority for the exact boundary conditions and the descent is provisional; the matching characterization has the prior attribution recorded above. [Lovász–Thomassen–Wu–Zhang](https://www.math.wvu.edu/~cqzhang/Publication-files/my-paper/JCTB-2013-3-flow-LTWZ.pdf) · [Almost-even graphs](https://www.sciencedirect.com/science/article/pii/S1877050921021748) · [Li et al., forbidden cuts](https://arxiv.org/abs/2609.08377) · [Modular Nash–Williams theorem](https://arxiv.org/abs/2610.07034)

## Prescribed orientation at a boundary vertex

For an undirected graph $H$, an integer vector $d$ with $\sum_v d(v)=0$ is the outdegree-minus-indegree vector of an orientation exactly when

```math
d(v)\equiv\deg_H(v)\pmod2,
\qquad
|d(S)|\le |\delta_H(S)|\quad\text{for every }S\subseteq V(H),
```

where $d(S)=\sum_{v\in S}d(v)$. Necessity follows from counting the oriented cut. For sufficiency, give each vertex capacity $(\deg_H(v)+d(v))/2$ and assign each edge to one endpoint as its tail. The bipartite assignment criterion says that the capacity in each set $S$ must cover the edges with both ends in $S$. To see it, any subset of edge nodes has all its endpoints in some $S$ and has size at most $|E(H[S])|$. The cut inequality gives the needed capacity bound and the total capacity is the number of edges.

**Four ports.** Let $J$ be 4-edge-connected, $w$ a vertex of degree four, and suppose $J-w$ contains at most two vertices of odd degree as measured in $J$. Prescribe an arbitrary two-in, two-out orientation at $w$. Write $H=J-w$. For $S\subseteq V(H)$ put $`k=|E_J(S,\{w\})|`$, $c=|\delta_H(S)|$, and let $b$ be the prescribed net divergence at the $S$ ends of its ports. For a nonempty proper $S$, using the cuts on either side of $w$ gives

```math
c\ge\max(4-k,k),\qquad |b|\le\min(k,4-k),\qquad
c+k\equiv |S\cap T|\pmod2,
```

where $T$ is the odd-degree set. It has size zero or two since $w$ is even. Seek total divergence zero at the even vertices and opposite divergences $+3,-3$ at the two odd vertices if present. The required internal divergence at each vertex is its sought total divergence minus its prescribed port divergence. This internal vector has the right parity and sums to zero.

When $|S\cap T|$ is even the desired total divergence on $S$ is zero, and $|b|\le c$. For a cut separating the two odd vertices, let its desired divergence be $3\varepsilon$, with $`\varepsilon\in\{1,-1\}`$. For $k=0,4$ one has $b=0$ and $c\ge4$. For $k=1,3$ one has $|b|=1$ and $c\ge4$ by parity. For $k=2$, $c\ge3$ and $c$ is odd. The only possible constraint on the sign is when $c=3$ and $b=2$ or $-2$, in which case $\varepsilon$ must have the sign of $b$.

Choose the shores of such constraining cuts to contain the first odd vertex and exclude the second. If one constraining set $S$ carries the two positive ports and another $S'$ the two negative ports, their intersection carries no port and their union all four. Both still separate the odd vertices. Their internal cut sizes are at least four and odd, so at least five. This contradicts submodularity since $c(S)+c(S')=6$. Thus all sign constraints are consistent, and the orientation criterion completes the extension.

Consequently any four-edge-cut shore with at most two odd vertices can be replaced by a single degree-four vertex. A flow on the resulting graph extends to the original graph, because contracting the opposite shore also gives a 4-edge-connected graph and a boundary with two edges of each sign. This can be iterated, allowing arbitrarily many odd vertices across multiple such shores.

**Five ports.** If $J$ has exactly two odd vertices and $w$ is one of them with degree five, every prescribed modulo-three orientation at $w$ extends. Its net divergence is $+3$ or $-3$, so prescribe the opposite divergence at the other odd vertex and zero elsewhere. For $S$ containing no odd vertex of $J-w$, the same cut argument gives $c\ge k-1$ and $c\equiv k\pmod2$. Thus $c\ge k\ge|b|$. A cut containing the other odd vertex is the complement of one just treated. The internal divergence vector again has the correct parity and zero sum.

The exact controls in [verify.py](verify.py) exercise all six four-port and all ten five-port prescriptions on two multigraphs. In the four-port control the two odd vertices are separated by three internal edges, and the port prescription forces the choice of the vertex receiving divergence $+3$.

## Descent in a smallest counterexample

At a four-edge-cut shore, contract the exterior to a vertex $w$. Up to reversing the whole orientation of this contracted graph, a feasible boundary type is the unordered partition of the four ports into the two sign pairs. Two shores can be joined if and only if their feasible type sets intersect. The following observations refer to types of modulo-three orientations.

First, in any 4-edge-connected $J$ at a vertex $w$ of degree four, at most one of the three port pairings fails to preserve 4-edge connectivity when $w$ is removed and the two pairs are joined by new edges. For any cut of $J-w$ with $k$ ports on one side, splitting preserves its size at least four automatically if $k=0,1,3,4$. When $k=2$, the cut gains two edges if both pairs cross it. A bad pairing thus separates its own two pairs by an internal cut of size at most three. Suppose two different pairings are bad, witnessed by cuts $S,S'$. The four quadrants have one port each, with internal cuts of size at least three. Cut submodularity for both $S,S'$ and $S,V(H)\setminus S'$ gives equality throughout, each quadrant has internal cut size three, and the two pairs of opposite quadrants have no connecting edges. The numbers of edges between consecutive quadrants then alternate $a,3-a,a,3-a$. The sizes of the two witnessed cuts are even, contradicting their required sizes of three. This also treats coincident port endpoints, since two witnesses for different pairings would have to put the four ports into distinct quadrants.

Now suppose $G$ is a vertex-minimal 4-edge-connected graph with no modulo-three orientation and has a four-edge cut whose shores each have at least two vertices. Each contracted shore has a flow by minimality. Their feasible type sets are disjoint, so one is a singleton. Choose an inclusion-minimal proper shore $A$ of a four-edge cut with a singleton type $P$. A one-vertex shore has all three types, and a shore missing only one vertex would contradict the choice of $G$, so $A$ and its exterior each have at least two vertices. If splitting the pairing $P$ in the contracted shore preserved 4-edge connectivity, minimality would give a flow after splitting. Lifting across each split pair gives opposite signs within that pair, hence a type different from $P$. Thus $P$ fails the splitting test.

Let $S$ and $A\setminus S$ separate the two pairs of external ports of $A$, with at most three edges between them. There are at least two such edges by 4-edge connectivity. If there are two, each subshore has four ports. A flow of type $P$ uses the grouped type at each subshore, with its two external ports on one side of the sign partition and its two internal ports on the other. Indeed, when the two external signs agree, the two internal signs must both be the opposite to attain zero divergence modulo three. If each subshore also admits a type splitting the external signs, each splits the two internal signs. Reverse one whole orientation if needed to join the two internal edges consistently. This gives a second feasible type on $A$. Hence at least one smaller subshore has only the grouped type, contrary to the choice of $A$.

There must therefore be exactly three edges between $S$ and $A\setminus S$. Both are five-edge-cut shores of $G$. In any modulo-three orientation of one of these shores, its boundary has a unique minority sign. If each shore can put this minority on one of its two external ports, its three internal ports point uniformly, and reversing one orientation if needed gives a consistent join. This would split the two external signs on each subshore and give a second type on $A$. Thus at least one of the five-edge shores can put its minority only on the three internal edges. A single vertex would permit all five positions, so this gives a nontrivial five-edge cut with constrained orientations. The argument localizes a possible obstruction without excluding it.

## Matching criterion for the 5-regular formulation

For simple graphs, this characterization is already [Ahanjideh–Kovács, Lemma 3.2](https://arxiv.org/html/2603.24175v2#S3). The argument below records the component formulation used by the controls, allowing parallel edges. No novelty claim is made for the characterization.

Every modulo-three orientation of a 5-regular graph has divergence $+3$ or $-3$ at each vertex. Their sum is zero, so the signs give a bisection $(A,B)$. Within $A$ every vertex has indegree at most one, and within $B$ every vertex has outdegree at most one. Each induced component therefore has at most as many edges as vertices, so is a tree or unicyclic. For a tree in $A$, exactly one vertex has internal indegree zero, and for a tree in $B$, exactly one has internal outdegree zero. Every unicyclic component uses up the corresponding quota at every vertex. The edges directed from $B$ to $A$ must therefore form a matching between tree components, meeting every tree component in exactly one edge.

Conversely, take a bisection in which both induced subgraphs are pseudoforests. Form the bipartite graph whose vertices are the tree components of the two sides, joined when there is an edge between them in the original graph. If it has a perfect matching, choose one edge realizing each match, directed from $B$ to $A$, and direct the remaining crossing edges from $A$ to $B$. Orient the $A$ trees away from their chosen endpoints and the $B$ trees toward theirs. On $A$ unicyclic components, orient the cycle consistently and the off-cycle trees away from it. On $B$ unicyclic components use the reverse rule. Then each $A$ vertex has indegree one and each $B$ vertex has outdegree one. This proves the equivalence. The number of tree components is the same on both sides since the bisection and 5-regularity give $|E(G[A])|=|E(G[B])|$. In particular the matching is guaranteed if all monochromatic components are trees of one common order, since the contact multigraph is then regular bipartite.

The matching condition can fail on a particular pseudoforest bisection even in a simple 5-edge-connected graph. The exact control in [verify.py](verify.py) uses two blocks of 13 vertices, each with five vertices on one bisection side and eight on the other. In a block, each of the five vertices $i=0,\ldots,4$ has neighbors $5+(5i+k)\bmod8$ for $k=0,\ldots,4$, and the eight vertices are paired consecutively by four edges. The second block uses the opposite bisection labels, and its seven degree-four vertices are joined to their respective copies in the first block. Exact enumeration verifies that the only cuts of size four inside either block isolate a single degree-four vertex. Hence a cut splitting both blocks has size at least eight, and a cut splitting just one block has size at least five after the interblock edges are included. The cut between the intact blocks has size seven. In the prescribed bisection the five isolated tree components of the first block are adjacent to just its four opposing two-vertex trees. This violates Hall’s condition. It rules out treating an arbitrary pseudoforest bisection as a flow certificate. The existence of a bisection with the matching property in every 5-regular 4-edge-connected graph remains open.

For a cap whose only four-edge cut isolates its four-port root, every root prescription extends in every ternary homology class when the cellular dual has sufficiently large edge-width. Five-edge connectivity gives the same conclusion at five through seven ports, and exact chord and three-neighbor tests at eight and nine ports. On the torus and Klein bottle, dual edge-width 800,000 suffices. [Root prescriptions in every surface homology class](ROOT-PRESCRIPTIONS-IN-EVERY-SURFACE-HOMOLOGY-CLASS.md).

A failed four-port prescription on any fixed surface, or without a genus restriction, forces failure of a single nine-port test: all nine currents directed out of the root. The witness is simple and five-edge-connected with quintic ordinary vertices, nine distinct owners and no nontrivial cut smaller than eight. Keeping near-planarity throughout adds only the case of an eight-port root whose sole minority is also its unique planarizing edge. [Reduction to nine equal ports](NINE-EQUAL-PORTS-SUFFICE-FOR-THE-FOUR-PORT-PROBLEM.md).

All nine root currents can be directed outward if the ordinary graph becomes bipartite after deleting at most one edge. Every remaining nine-port obstruction must have interior odd cycles that no one edge meets. [Matching proof for nearly bipartite interiors](BIPARTITE-INTERIORS-AT-NINE-EQUAL-PORTS.md).

Both intraclass edges may lie in the smaller class. When they form a two-edge path in the larger class, every failed prescription forces two or three disjoint shores with specified widths between eight and eleven. A path meeting two root ports always permits the prescribed flow. [Two-edge matching and cut theorem](TWO-INTRACLASS-EDGES-AT-NINE-EQUAL-PORTS.md).

If deleting one ordinary vertex makes the nine-port interior bipartite, every root edge can point out. The three surviving cut patterns split into bipartite pieces whose orientations can be matched across every boundary. Thus each nine-port obstruction retains an ordinary odd cycle after any one ordinary vertex is deleted. [One-vertex odd-cycle transversal theorem](ONE-VERTEX-CANNOT-HIT-THE-ODD-CYCLES-AT-NINE-PORTS.md).

For an internally four-connected ordinary graph with no two disjoint odd cycles, the remaining case has a triangle whose edge deletion leaves a bipartite graph. The nine-port prescription extends when all root ports lie on the triangle side of the partition, or when all three triangle vertices own root ports. Every unresolved arrangement forces one of a short list of cut widths. [Triangle reduction and exact matching tests](THE-TRIANGLE-ALTERNATIVE-FOR-TWO-DISJOINT-ODD-CYCLES.md).

The case of exactly two port owners on the triangle also extends. Switching one outside marked vertex when necessary forces more edges across the candidate shores than their combined degree budget permits. [Two marked triangle vertices](TRIANGLES-WITH-TWO-ROOT-PORTS-ALWAYS-EXTEND.md).

A triangle with one root port also permits the nine outward currents, eliminating both the eight- and thirteen-edge cut alternatives. A remaining failed triangle test must have all three triangle vertices unmarked. [One marked triangle vertex](TRIANGLES-WITH-ONE-ROOT-PORT-ALWAYS-EXTEND.md).

For the unmarked triangle, its eleven-edge shore accepts a single minority current at any chosen port and either global sign. These orientations always extend across the bipartite exterior under the original nine root signs. The remaining cut patterns have width sixteen or three individual width-nine shores. [Sewing the eleven-port triangle shore](SEWING-AN-ELEVEN-PORT-TRIANGLE-SHORE.md).

In the full-rank case of three width-nine shores, coincident projected lines among the four marked vertices allow only three patterns up to relabelling. Two imply a pair of additional width-twelve shores. The third pairs the four marks by the three different perfect matchings. A constant coordinate gives an actual orientation across another nine-edge shore. [Proof and finite verifier](THREE-COORDINATE-PATTERNS-FOR-AN-UNMARKED-TRIANGLE.md). At most three of the six intersection lines in the perfect-matching pattern can contain physical vertices. Equality forces seven disjoint shores with specified cut widths. [The incident-edge count](THREE-OCCUPIED-LINES-IN-THE-FOUR-MARK-PATTERN.md).

Switching an unmarked vertex with neighbor rank at least four gives the original nine-port orientation. In the remaining four-mark perfect-matching pattern, all but at most fourteen bipartite pieces can be oriented simultaneously. Their union has at most 114 boundary edges, and compatibility at the exceptional pieces is open. [Switching unmarked vertices](SWITCHING-UNMARKED-VERTICES-IN-THE-FOUR-MARK-PATTERN.md).

In the first and third coordinate patterns, any two vertices on the opposite side from the triangle can be deleted before perfectly matching the exterior of the triangle. A neighborhood attaining rank three in the reversed matching yields a full orientation. A ten-port bipartite shore also accepts five incoming and five outgoing edges under a Hall surplus condition that allows repeated outgoing owners. [Matching in the opposite direction and sewing the ten ports](FIVE-INWARD-AND-FIVE-OUTWARD-PORTS-IN-A-TRIANGLE-PLANE.md).

The reversed matching also exists in the second full-rank pattern. Across all three patterns, at most four nontrivial projective point classes occur outside the zero columns. The graph then splits into simultaneously orientable eight-port pieces and at most 81 exceptional bipartite pieces, in addition to the triangle and root. At most 765 edges join the orientable union to its exterior. [Finite interfaces in all three triangle patterns](FINITE-INTERFACES-IN-ALL-THREE-TRIANGLE-PATTERNS.md).

Each exceptional bipartite piece has at most 68 ports. A sufficiently large component without a cyclic bond of the specified width has an exact forest test with at most 33 constrained vertices. If each owner has at most two ports, every balanced sign prescription extends in this regime. [Forest response and explicit cyclic-cut thresholds](EXACT-FOREST-BOUNDARY-RESPONSE-FOR-BIPARTITE-PIECES.md).

Repeated splits can be made with a fixed ceiling of 68 ports. After exact replacement there are boundedly many pieces, and every unbounded nonfull one has 66, 67 or 68 ports, remains terminal-linked after at least one internal edge deletion, and contains a bounded-width cyclic bond. Full pieces have bounded physical replacements preserving the cut requirements. [Bounded interfaces and terminal linkage](BOUNDED-INTERFACES-AND-STRICTLY-LINKED-BIPARTITE-PIECES.md).

For dispersed owners and high cyclic connectivity, the sharp worst numbers of switches needed away from the owners are two, three and fourteen at those three arities. With a free choice of global default the numbers are zero, zero and nine. The lower bounds also occur with an actual cyclic eight-bond and all physical cut conditions. [Switch costs and fixed-mode terminal matroids](SWITCHES-AWAY-FROM-THE-PORTS-OF-A-STRICTLY-LINKED-PIECE.md).

A linear-size auxiliary network now chooses internal switches across compatible small cyclic cuts. With nonadjacent monochromatic owners and internal cyclic connectivity at least eight, every balanced prescription extends unless two of the specified cuts cross. With sufficiently separated owners the tree test covers arbitrary signs and either allowed mode at a double owner. Even without compatibility, failure in the guarded fractional setting forces two cuts with four fractional corners and at most one edge between their two differences. [Choosing switches across cyclic cuts](CHOOSING-SWITCHES-ACROSS-COMPATIBLE-CYCLIC-CUTS.md).

Every fractional vertex of the full guarded cut polytope forces an odd cycle of tight cuts. For a cycle of length $`l`$, at most $`2l`$ edges break the inclusion order between the resulting vertex classes in an integral partial solution. A two-tree flow chooses exact modes when deleting a bounded number of compatible cyclic cuts makes the remaining small cuts compatible. This includes strictly linked pieces with crossing eight-bonds. One weighted contraction with $`O(q^3)`$ edges tests all choices of switches confined to port neighbors. At cyclic width ten these choices always admit a fractional solution. A fractional vertex then gives at most $`4q-1`$ spanning tight cuts, at most $`8q-2`$ exceptional edges between their classes, and at most one fractional site per class. [Odd cycles of tight cuts and two trees of switches](ODD-CYCLES-OF-TIGHT-CUTS-AND-TWO-TREES-OF-SWITCHES.md).

For every boundary prescription, a single list of $`O(q^3)`$ physical vertices suffices for all feasible switch counts with unmarked switches in one color class. A weighted contraction of $`O(q^5)`$ edges tests those choices. At high cyclic connectivity immediate neighbors of the owners suffice for monochromatic port groups. At cyclic connectivity four a strictly linked 68-port example forces nine switches arbitrarily far from every owner. [Three-path exchanges and representatives for remote switches](THREE-PATH-EXCHANGES-AND-PHYSICAL-REPRESENTATIVES-FOR-REMOTE-SWITCHES.md).

Fix a budget of $`h`$ switches in the less-used color outside $`b`$ specified boundary and interior sites. All boundary traces and exact counts at that budget admit a common list of $`O_h((b+1)^{9h})`$ physical sites and a weighted contraction with $`O_h((b+1)^{27h})`$ edges. At cyclic width eight a minimum extension using both colors has a bond with at most two outgoing residual arcs between each opposite pair, with at least two independent cycles on each side for guarded owners. A four-port chain of cyclic width two requires arbitrarily many neutral pairs. [Physical representatives for switches of both colors](NEUTRAL-PAIRS-AND-PHYSICAL-REPRESENTATIVES-FOR-TWO-SIDED-SWITCHES.md).

Every balanced prescription extends at a simple bipartite nine-port cap with quintic ordinary vertices and every nontrivial cut of width at least eight. A matching uses at most one exceptional vertex, which is sharp on 16 vertices. Such a cap therefore glues under any port bijection to every shore with nonempty support. [Full-support theorem and sharp example](ALL-PRESCRIPTIONS-EXTEND-AT-A-BIPARTITE-NINE-PORT-CAP.md). The earlier argument gave an independent 82-state bound and classified the four-plane equality case. [Four-plane sewing](AT-MOST-THREE-EXCEPTIONS-AT-A-BIPARTITE-NINE-PORT-CAP.md).

With a single ordinary edge inside a color class, at least 67 of the 85 prescriptions extend when that edge is in the larger class, and at least 76 when it is in the smaller class. Thus any two such shores share at least 49 states under every port bijection. Seven minimum-order caps with a designated larger-class defect realize all 595 of their projective prescriptions. [Mixed nine-port states with one edge defect](MIXED-PRESCRIPTIONS-WITH-ONE-ORDINARY-EDGE-DEFECT.md).

For grouped boundary currents a matching realizes every aggregate residue without any switches at widths three, six, and eight for two, three, and four groups respectively. Strictly linked leaves also permit seven groups of at least nine ports each. [Aggregate cut and rounding theorem](ZERO-SWITCH-RESPONSES-ON-GROUPS-OF-PORTS.md).

On the Klein bottle, a one-sided dual loop, or a one-sided digon crossing edges with a common endpoint, permits a projective-plane drawing of the original graph. In a cap with only the root four-cut, a planarizing edge whose endpoint shares a face with the root after deletion can be directed either way while every root prescription extends. [Short dual curves and the cofacial extension](SHORT-DUAL-CURVES-AND-A-COFACIAL-PLANARIZING-EDGE.md).
