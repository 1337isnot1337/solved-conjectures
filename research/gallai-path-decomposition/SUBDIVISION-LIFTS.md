# Private subdivisions of arbitrary multigraphs

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). In a connected host with a nonempty set of shared terminals, the shared-terminal rate is at most $`N/2`$ if each private component after bridge deletion is among the previously covered types or a subdivision of a connected multigraph in which every route has at least two internal vertices. Loops and parallel core edges are permitted. The resulting private graph is simple. It is also enough that any route with exactly one internal vertex has that vertex of odd bridge-forest degree or positive odd terminal degree. No unsubdivided core edges are used in this theorem.

This extends the [cactus](FULL-CACTUS.md) and [theta](THETA-LIFTS.md) cases to arbitrary core topology with sufficiently long routes. The [alternating-spoke theorem](ALTERNATING-SPOKES.md) gives the same finite even-copy bound before restoring shared edges. If the shared subgraph has a Gallai partition, the finite lift meets the ordinary Gallai ceiling.

## Cut the routes and pair distinct arms

Let $`F`$ be the forest of private bridges. On each route select one internal mark, preferring a vertex of odd degree in $`F`$, then one with a terminal neighbor, then any other. Cutting at the mark gives two arms, one for each core incidence, including when both arms of a loop reach the same core vertex.

At each core vertex, pair incident arms from distinct routes, leaving one unpaired arm if the degree is odd. The only repeated route labels are pairs of loop incidences. For even degree $`2s\ge4`$, sort the arms by route label and pair positions that differ by $`s`$; labels occur at most twice, so opposite positions have distinct labels. For odd degree at least five discard one arm from pairing and apply the even rule. At degree three leave an arm of the repeated route unpaired if necessary. At degree two the only obstruction is a single loop; if it accounts for the whole degree at its core vertex then the connected component is itself a cycle, already handled by the cactus theorem. Degree zero and one require no pair.

Join each pair through the core and retain each unpaired arm as one path. Each joined path is simple: it traverses only one core vertex, and the two routes have disjoint interiors. These paths cover every edge exactly once. The local endpoint multigraph has degree two at every mark and at most one at each core vertex.

## Endpoint charges

Write U, O and E for zero, positive odd and positive even terminal degree. Any mark that is even in $`F`$ and U comes from a route whose interiors are all even in $`F`$ and U, by the priority rule. It has another internal vertex on its route to serve as a spare: a once-subdivided route allowed by the hypothesis cannot have such a mark. These spares are even in $`F`$ and unused as local endpoints, and no routes compete for them.

Apply [bridge gluing](BOUQUET-BRIDGES.md#gluing-across-bridges). After the odd-forest splices, any internal U of an endpoint path must be an even-forest mark, so its spare pays the extra unit. A surviving local endpoint cycle consists only of marks even in $`F`$. If it contains U marks, its exact cost is twice their number and the same spares pay beyond their own units.

A surviving all-dominated endpoint cycle costs one precisely when it has an odd number of E marks. All interiors of its marked routes are even in $`F`$, by the priority rule. If any such route contains an unused U, charge the unit there. Otherwise take any E-marked route. It has at least two interiors, since a permitted one-interior mark even in $`F`$ must be O. If an O interior exists on this route, move its mark there without changing any pairing of route labels. This changes one E to O. If none exists, all its interiors are E; split the local path through a second E interior at that vertex. This subdivides the affected endpoint edge and adds one E. Either repair flips parity and leaves a cost-zero endpoint cycle. Unused interiors on one route cannot be claimed by another endpoint component, as the two arms belong to paths incident with the same original mark. The endpoint cap, simplicity and coverage survive both repairs.

The combined shortage is at most the number of private U vertices. The argument places no bound on core degree or treewidth. Arbitrary once-subdivided routes remain outside the theorem: an even U mark can lack its own spare, or an even E mark can be unable to repair an odd cycle. These are obstructions to the present certificate, not counterexamples to the Gallai conjecture.

[Reproducible checks](verify_subdivision_lifts.py) verify exact coverage, simplicity, endpoint cap and budget across 6,000 sampled fixtures (94,729 paths, 27,352 splices, 6,291 loops and 6,760 one-interior routes), plus two explicit parity-repair witnesses. The unrestricted conjecture remains open.
