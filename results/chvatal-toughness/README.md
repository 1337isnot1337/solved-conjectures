# Chvátal’s toughness conjecture

**Status:** Partial result on an open problem.

**Lean status:** none.

**Unranked partial result; the conjecture remains open.** For the stated composition of rooted graphs, weighted cuts in the assembly graph exactly characterize toughness. Independently, Euler degrees constrained by terminal path covers exactly characterize Hamiltonicity. The criteria yield a local sufficient condition for non-Hamiltonian examples, but the proof does not produce examples of unbounded toughness.

[Proof, prior-art receipt and scope](PROOF.md) · [Replay](check_port_substitution.py) · [Tracking issue #390](https://github.com/1337isnot1337/solved-conjectures/issues/390)

The [Hall padding theorem](HALL-PADDING.md) gives a separate exact extension test for a specified skeletal walk. It excludes an identical-block obstruction over a 2-tough skeleton whenever a terminal cover with at least three paths exists, or when both one and two paths are feasible.

The [exact split-family walks](EXACT-SPLIT-WALKS.md) classify all exact visit counts in Chvátal’s split construction and give a lower obstruction approaching 5/4 for exact two-visit walks. The Hamiltonicity case recovers Chvátal’s prior obstruction.

The [subcubic tree completion theorem](TUTTE-PADDING.md) gives an exact two-visit walk in every 3-tough graph, as well as all higher visit counts under the stated toughness ratio. It resolves the singleton-two port spectrum over 3-tough skeletons, not Hamiltonicity of those skeletons.

The [prescribed single-visit extension](PRESCRIBED-SINGLE-VISITS.md) allows any chosen set of at most t vertices to be visited once in a t-tough graph, for t at least three, with exactly two visits elsewhere.

The [integral separator theorem](SEPARATOR-ATTACHMENTS.md) allocates distinct ports and stitches Hamilton paths under its local hypotheses. The [rotation–matching theorem](ROTATION-MATCHING-CLOSURE.md) gives Hamiltonicity under an explicit toughness bound when a clique has a low-chromatic complement. The [nonclique core extension](NONCLIQUE-CORES.md) allows a matching-preserving degree-sum or connectivity certificate and gives Hamilton paths with prescribed core ends. These are not the unrestricted conjecture.

[Independent cuts](INDEPENDENT-CUT-HYPERTREES.md) give deletion-resilient hypertree packings and an exact Euler lifting criterion for uniformly attached cliques. [Tight cuts](TIGHT-CUT-SUPPRESSION.md) characterize one-vertex toughness repair and exhibit an unbounded repair cost on Hamiltonian graphs.

[Outerplanar support](OUTERPLANAR-SUPPORT.md) shows that 1-toughness suffices for Hamiltonicity in the uniformly attached clique model when the support is outerplanar, with no minimum clique-size requirement.

[Bounded quotient trees](BOUNDED-QUOTIENT-TREES.md) handle arbitrary support when labels see at most two components. [Bounded-rank lifting](BOUNDED-RANK.md) allows any fixed rank at an explicit toughness threshold and constant minimum clique order.

[Pruned expander cores](PRUNED-EXPANDER-CORE.md) give a non-partition Hamiltonicity criterion and a unique-geodesic obstruction to preserving excluded terminals. [Clique-boundary compression](CLIQUE-BOUNDARY-COMPRESSION.md) reduces joined tough counterexamples under an explicit routing budget; a [sharp-order pair-budget obstruction](PAIR-BUDGET-BARRIER.md) limits arbitrary prescribed pairings.

[Dense receivers](DENSE-RECEIVERS.md) preserve prescribed actual port pairs in nonclique components. [Universal-core capacity](UNIVERSAL-CORE.md) gives a rank-free sufficient theorem when universally seen cliques can pool enough capacity.

[Simultaneous sparse cores](SIMULTANEOUS-SPARSE-CORES.md) preserve toughness under local torso contraction; the lift charges virtual visits to independence of the real boundary.

[Flexible excursions](FLEXIBLE-EXCURSION-ROUTING.md) replace the logarithmic visit budget by a linear one when the exterior order may change. [Matched expander blocks](MATCHED-EXPANDER-BLOCKS.md) separate quotient port packing from receiver routing.

[Separator signature circuits](SEPARATOR-SIGNATURE-CIRCUITS.md) gives an exact Euler realization and conditional connected-reserve theorems for complete interfaces.

Written self-audit, 645 exact cut comparisons and 5,921 residual-degree comparisons; no independent mathematical review, Lean verification, or priority claim.

[Arbitrary two-pole protections](SEPARATOR-THETA-HOST.md) cannot span a failed terminal quotient under the width bound in the balanced complete-interface model. No length bound on the channels, no independent review, and no resolution of the general conjecture.

## Routing through separators

[Non-universal core routing](ROUTED-CORE.md) and [parity-block compression](PARITY-BLOCKS.md) relax core incidence and raw rank constraints. [Matching separators](MATCHING-SEPARATOR.md) and [path/cycle separator packets](SEAM-SEPARATOR.md) permit physical edges within the separator. [Local seam load](SEAM-LOAD.md) permits unbounded individual seam degrees and nonclique segments under the stated excess budget.

[Channel quotients](CHANNEL-QUOTIENTS.md) give exact private-clique equivalences and a 4-tough sufficient theorem for arbitrary-order channel-local clique partitions, without a separating vertex set.

[Topological quotient lifting](TOPOLOGICAL-QUOTIENT.md) allows arbitrary cross edges and port overlap under receiver partition hypotheses. [Slot and connectivity receivers](PORT-SLOTS.md), [bounded port overlap](PORT-OVERLAP.md), [high-girth barriers](HIGH-GIRTH-BARRIER.md) and [local expansion](LOCAL-INDEPENDENCE-EXPANSION.md) map the reach and limitations of the methods.

[Shared clique port slack](CLIQUE-PORT-SLACK.md) gives a sharp joint entrance/exit lift and an exact reversible threshold. [Robust torso obstruction](CLIQUE-SEPARATOR-OBSTRUCTION.md) shows why independent tests on two sides cannot replace the shared budget; [nearly complete separators](DENSE-SEPARATOR-SLACK.md) also admit a slack criterion.

[Separated shore charge](SEPARATED-SHORE-CHARGE.md) excludes universal clique separators in smallest integer-tough counterexamples; [split port demands](SPLIT-PORT-DEMAND.md) distinguish slot flow from one spanning cycle. [Crossing loads](CROSSING-PORT-LOAD.md) and [integer interface thresholds](EXACT-INTERFACE-THRESHOLDS.md) further constrain the same separator problem.

### Physical ports and equality shores

[Defect-tolerant interfaces](DEFECT-TOLERANT-INTERFACES.md) and [rotating difficult entrances](ROTATING-DIFFICULT-ENTRANCES.md) handle incomplete and asymmetric physical port lists.

[Equality shores and anchors](EQUALITY-SHORE-ANCHORS.md) impose size and count constraints and close the two-shore case under complete interfaces. [Balanced circulation](EQUALITY-SHORE-CIRCULATION.md) excludes complete-interface three-shore separators and proves recursive tree-support closures.

[Block-supported routing](BLOCK-SUPPORTED-ROUTING.md) uses physical articulation slots and folded cycle blocks to close cactus reach supports, under full stated interface assumptions.

### Templates and circular boundaries

[Actual endpoint matching](ENDPOINT-TEMPLATE-MATCHING.md) transfers separator templates to imperfect attachments under a two-sided Hall bound.

[Template port repair](TEMPLATE-PORT-PERMUTATIONS.md) repairs incomplete interfaces by jointly assigning real ports and witnessed path options without adding slots.

[Actual-boundary compression](ACTUAL-BOUNDARY-COMPRESSION.md) proves an unbounded cost for faithful comparison graphs and gives exact direct routing with fixed anchor pairs.

[Circular boundary routing](CIRCULAR-BOUNDARY-ROUTING.md) handles mixed incomplete anchors and crossing circular receiver boundaries with strict terminal budgets, plus pure fully charged circular receivers.
