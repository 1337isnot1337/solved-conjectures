# Recursive complete-interface stitching

**Partial result for Chvátal’s toughness conjecture.** The [mixed-shore theorem](MIXED-CLIQUE-SEPARATOR-SHORES.md) extends to arbitrary finite depth. Start with connected chordal or induced-2K2-free graphs. Recursively allow a connected graph with a clique separator S whenever each shore is already in the class and is complete to its own neighborhood in S. Every 2-tough graph of order at least three in the resulting class is Hamiltonian. If a graph has a nontrivial decomposition of this kind at the root, then toughness **strictly greater than two** makes it Hamilton-connected. At toughness two, endpoints in distinct root shores or the stated eligible separator-end cases of the mixed-shore theorem still work. No bound on the depth, width, number of shores, or incidence excess. This is not Chvátal's general conjecture. Uses the same [Chen–Tang](https://arxiv.org/html/2612.16583v1) and [Chen–Fan–Liu](https://arxiv.org/html/2612.05315v2) theorems as inputs, not independently reverified. See the [internal review](ENDPOINT-TRANSFERS-AUDIT.md#review-and-order-restriction) for the order restriction. No priority claim.

## Invariant for each recursively built shore

For any connected H, put
```text
r(H) = max over U with c(H−U)≥1 of [2 c(H−U) − |U|].
```
In particular r(H)≥2. A covering family consists of vertex-disjoint nonempty paths covering H. We prove the following invariant by induction on the decomposition:
- no marks: at most r(H)−1 paths;
- one marked vertex: at most r(H) paths, with the mark an endpoint;
- two distinct marks: at most r(H)+1 paths, with both marks endpoints on **different** paths.

For a chordal base, join to r(H) dummy clique vertices; the join is chordal and 2-tough because every disconnecting cut removes all dummies and the definition of r(H) pays for the surviving components. Apply the Hamilton-connectedness theorem with both ends dummies, one dummy and one mark, or the two marks, respectively. Removing the dummy vertices gives the three bounds; in the last case a dummy between the endpoints guarantees separate pieces. For a 2K2-free base use the dummy clique size r0 from the [mixed-shore proof](MIXED-CLIQUE-SEPARATOR-SHORES.md). Its Hamilton cycle produces at most r0 paths, and r0+1≤r(H). Split at most once for the one-mark case, and at most twice for two marks, separating them even if they are in the same original path. The singleton base is immediate.

## The inductive separator budgets

Write r=r(H) and set b_i=r(H_i) for each child shore. Fix cuts U_i attaining b_i. Write B(I) for the union of the neighborhoods in the separator of a nonempty collection I of children. Deleting B(I) and these U_i from H leaves at least the sum of the selected local component counts. A proper I also leaves at least one other shore. The maximality of r thus gives
```text
|B(I)| + r ≥ sum b_i over I,              for every I,
|B(I)| + r ≥ sum b_i over I + 2,          for proper I.
```
If an original separator vertex belongs to no B_i it survives even the full-family cut and supplies the same two-unit extra for that family. These bounds depend on the component count and do not assume H itself tough.

In each construction below adjoin either r or r+1 **global** dummy vertices forming a universal clique. They may serve as ports for every child. Use the inductive covers to build one chain per unmarked or one-mark child, or two chains for a child with the two marks, as in the mixed-shore proof. Their demands are at most b_i for zero or one mark, and at most b_i+1 for two marks. For a chain ending in a marked child vertex the opposite end is an assigned separator vertex; every unmarked chain has both ends in the separator. We may prescribe distinct ports at chain ends, then run Hall on the residual demands. Preassigning a port to a child removes one admissible port from the pool and one unit from that child's demand. Filling a prescribed end never constrains the covering paths: the relevant interface is complete. The remaining chains can be ordered freely in the separator clique.

## Constructing the three covering families

**No marks.** Use r dummies. Preassign two chosen dummies as chain ends in different children. Removing both costs at most two ports on a proper family, paid by its extra two; for the full family the two reduced demands pay. Make those the endpoints of the global Hamilton path in the augmented graph. Removing r dummies from its two ends and interior gives at most r−1 original paths.

**One mark s.** Use r dummies and designate one t as the other endpoint.
- If s is in a child j, use its one-mark chain and preassign t as an end of an unmarked child distinct from j. Removing t from the residual pool is covered by the proper extra or its own full-family reduction.
- If s is in the original separator and eligible to at least one child j, preassign s as an end in j and t as one in a different child. Same budget as the no-marks case.
- If separator mark s sees no child, reserve it as a standalone endpoint, and either preassign t or leave it standalone. The extra full-family component just noted pays for the reservation.
Removing r dummies from the resulting path, which has one dummy endpoint, leaves at most r pieces and preserves the marked endpoint.

**Two marks s,t.** We construct an augmented spanning path with those endpoints. With r dummies, deletion gives at most r+1 pieces. In the cases needing r+1 dummies, arrange **two specified dummies consecutively**; the number of dummy runs is at most r, so the same bound on original pieces holds. In either construction there is a dummy on the path, so the marked ends lie in distinct pieces.
- If s,t lie in distinct children, use r dummies and two one-mark chains. No extra above the b_i charges is needed.
- If both lie in a child j, use r+1 dummies to cover j's extra unit. Preassign dummy d1 as the exterior end of its first marked chain and dummy d2 as an end of an unmarked child different from j. Use d1d2 as the connection from that first chain. Hall on proper families has two spare units after the one possible extra child demand, and on the full family the preassigned ports pay their own reduction. Put j's second marked chain last.
- If one mark is in the separator, the other in a child j, use r+1 dummies. Reserve the separator mark as standalone. Preassign d1 to the marked chain in j, and d2 to a different child, and make those chains consecutive at the marked-child end of the global path via d1d2. For a proper family the extra one dummy plus the usual two cover all three withheld ports. For the full family two of the withheld ports are preassigned and the spare dummy pays for the remaining one.
- If both marks are in the original separator and have distinct eligible children, use r dummies and preassign them in those different chains as in the no-marks budget. If one sees no child, r suffices using the extra full-family component (reserve marks or preassign the other). Otherwise both marks are eligible only to the same single child j. Use r+1 dummies. Keep s standalone, preassign t and d1 as opposite ends of j's unmarked chain, and d2 as an end in another child. Make d2d1 the connection into the chain ending at t. For a proper family excluding j neither s nor t was in its neighborhood, so at most two dummy ports are withheld. For a proper family containing j the two assigned ports in j reduce its demand, yielding net loss at most two. For the full family three of the four withheld ports are preassigned and the extra dummy covers the last.
This proves the invariant.

## Top-level consequences

With a real clique separator, no dummy augmentation is needed. When the whole graph is 2-tough, the same simultaneous cut count gives |B(I)|≥sum b_i, with two extra for proper I, and the invariant gives every local cover charge needed by the [integral mixed-shore proof](MIXED-CLIQUE-SEPARATOR-SHORES.md). Allocate p_i+1 real ports by Hall and concatenate the cyclic chains. At a base graph of order at least three the cited Hamiltonicity theorem applies directly. The order restriction is necessary here. The complete graphs on one and two vertices have no disconnecting vertex cuts and no simple cycle. Both are still allowed as shores since the path-cover invariant holds for them. For prescribed ends at the root, replace its two child-cover assertions in the [marked stitching proof](MIXED-CLIQUE-SEPARATOR-SHORES.md#prescribed-ends-in-the-mixed-shore-theorem) by the invariants just established: at most b_i ports for one mark, b_i+1 for two marks (two chains), and b_i unmarked. Toughness greater than two supplies a single extra full-family port by integrality. This proves the endpoint statement with an actual root separator, without assuming 2K2-free base graphs Hamilton-connected.

The decomposition and complete interfaces are hypotheses; this does not assert that arbitrary tough graphs have such a decomposition. The numerical invariant is a cut maximum, and the proof covers any finite depth rather than a finite order experiment. The Hall bookkeeping is audited by direct replay; no claim that these composition rules characterize all Hamiltonian graphs.
