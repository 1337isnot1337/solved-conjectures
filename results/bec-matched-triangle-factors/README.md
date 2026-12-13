# Bollobás–Eldridge–Catlin conjecture

**Lean status:** none.

**Unranked structural partial.** For sufficiently large even class size s and even class count L at least s + 2, arbitrary red graphs of maximum degree at most s pack against blue matched-cluster cycle factors. The cycle length profile, cluster interiors, and interface matchings may be arbitrary within this model. At L = s + 2, full interfaces and clique-minus-perfect-matching interiors reach the exact degree-product threshold with both degree caps s. A separate proof covers every prescribed quotient forest of fixed maximum degree, including branching trees, under the same conditions. Neither proof covers general branching quotients with cycles or settles the unrestricted conjecture.

- [Arbitrary cycle factors: theorem and proof](CYCLE-FACTORS.md)
- [Arbitrary bounded-degree forests: theorem and proof](FORESTS.md)
- [Triangle-factor case](GENERAL.md)
- [Sparse cuts and reservation transfer](CUTS.md)
- [Triangle product lemmas](ROTORS.md)
- [Original extremal-cut proof](PROOF.md)
- [Sources, priority, and verification scope](AUDIT.md)

Direct written self-audit. No independent review or Lean formalization.

## Red-side criteria and arbitrary blue interfaces

These are separate sufficient conditions within the equal-size clustered model. They do not impose the even-class assumptions of the cycle and forest theorems above.

- [Bounded external degree and bounded quotient degree](BOUNDED-INTERFACES.md): arbitrary interface shapes; red may be bipartite, have the stated chromatic bound, have constant degree slack, or satisfy the stated local degree or component criterion.
- [Unrestricted blue quotient, bipartite red](BIPARTITE-UNRESTRICTED-QUOTIENT.md): bounded blue external degree is enough, without an interface-size or red divisibility hypothesis.
- [Sparse blue interfaces, arbitrary red](SPARSE-INTERFACES.md): the quotient degree may be proportional to its order under the stated per-interface edge and external-degree bounds.
- [Large red color pools, growing blue external degree](LARGE-COLOR-POOLS.md): unrestricted quotient and interface shapes, no divisibility, and both actual graph maxima may grow.
- [Macroscopic red colors, linear blue external degree](LINEAR-EXTERNAL-DEGREE.md): a fixed positive fraction of blue neighbors may lie outside each vertex's own cluster.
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

## Hard placement-list complexity

[Proofs and scope](CYCLE-LIST-COMPLEXITY.md). For two matchings, the hard-list problem is polynomial-time solvable with four-vertex blue list components and NP-complete with a six-vertex cap on both sides. This does not resolve unrestricted BEC.

## Forest and larger-kernel phase criteria

- [Rainbow-forest completion](RAINBOW-FOREST-PHASE-COMPLETION.md): the signed clauses can be solved under a strict expansion test even with high-incidence affine components.
- [Larger-kernel block obstructions](LARGER-KERNEL-BLOCK-OBSTRUCTIONS.md): the exact blockwise obstruction for single omissions comes from balanced cliques; other blocks under the local degree bound lift. No independent review or Lean.
- [Weighted coset-block obstructions](WEIGHTED-BLOCK-COSET-OBSTRUCTIONS.md): classifies the obstructions with several forbidden shifts and distinct subgroup fibers across shared vertices.
- [Forest resampling for broad omissions](FOREST-RESAMPLING-BROAD-OMISSIONS.md): a constructive coarse-phase test for several maximizing omission classes per edge and growing shared incidence.

## Initial candidacy beyond the clustered model

- [Candidacy density and local edit stability](INITIAL-CANDIDACY-DENSITY.md): the estimate holds for one tentative bijection of arbitrary graphs under the stated logarithmic-degree condition. It does not show that a packing exists.
- [Compatible-pair overlap reserve](COMPATIBLE-PAIR-OVERLAP-RESERVE.md): establishes an aggregate saving from nonconflicting neighbor pairs after clean fixing, jointly with published first-round concentration estimates.
- [Uniform residual candidacy](ONE-ROUND-UNIFORM-RESIDUAL-CANDIDACY.md): the pointwise reserve holds on both sides for every residual bijection after one fixing round, subject to the common-neighborhood and degree hypotheses.
- [Exact packing under robust common-neighborhood cuts](ROBUST-COMMON-NEIGHBORHOOD-PACKING.md): proves a packing at the exact threshold, including infinite examples with growing degree maxima. The stated structural hypotheses are on F; H has no mean-degree requirement.
