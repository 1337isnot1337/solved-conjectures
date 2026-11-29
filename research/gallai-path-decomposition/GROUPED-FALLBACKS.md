# Grouped fallback hubs

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). For pending one-interior cycles in an unsubdivided forest, the [standalone fallback theorem](SPLICE-FALLBACKS.md) does not require the cycles to have distinct fallback vertices. It suffices that each pending cycle has some individually eligible dominated fallback. There is also an exact linear-time algorithm, for a fixed set of leftover cycles, that uses some vertices that cannot serve a single cycle.

As before, the pending cycles are edge-disjoint from each other and from the fixed baseline paths. Each consists of a direct path in the unsubdivided forest and a closing two-edge route with a private midpoint. Those distinct midpoints are U, even in the bridge forest, and are not baseline endpoints. Two pending cycles share at most one vertex, since a second common vertex would force their direct paths to share the unique connecting subpath in the forest.

## Groups and the pooled optimum

Consider k pending cycles assigned to the same core vertex h. If k is at least two, split each cycle at h and its midpoint. Join one arm of cycle i to the opposite arm of cycle i+1 at h, in cyclic order. Each resulting path is simple because its two original cycles meet only at h. This covers all arms exactly once and gives an all-U endpoint cycle on the k marks, with a parallel pair for k=2. Its shortage is 2k and the marks contribute k credits. The net increase is k. No endpoint is added at h, so groups can use a hub of any vertex type, even one occupied by old endpoints or having odd bridge-forest degree.

A singleton at a dominated, even-bridge-degree vertex with no baseline endpoint uses the old two-arc split, of net cost one. A set of leftover cycles can therefore choose eligible dominated singleton reserves with repetitions allowed, grouping cycles that choose the same hub. Different groups have distinct hubs and distinct marks; intersections at internal vertices do not affect the endpoint calculation.

Run the [two-matchings optimizer](POOLED-INSERTIONS.md#exact-optimization-by-two-unweighted-matchings) on all individually legal splice options. Its discount witnesses use distinct final baseline edges, so those splices remain compatible. Send all unmatched cycles to their grouped fallbacks, as above. Each contributes one net unit, regardless of the group size. The discount-witness lower bound from the standalone theorem still applies, so the exact optimum for this scheme remains n − v − v2, with n marks, full matching rank v, and reward-two-only matching rank v2. No matching to distinct reserves is needed.

For instance let the two pending cycles be h–a_i–b_i–x_i–h, with only h dominated, and no private bridges. The distinct reserve matching fails because both cycles have only one dominated candidate. The grouped fallback uses x₁–h–a₂–b₂–x₂ and x₁–b₁–a₁–h–x₂. If h is instead U and has an odd bridge-forest degree, a group still works and leaves the old bridge path untouched; that h is not an eligible singleton.

## Exact fixed-leftover assignment

For a fixed subset assigned to fallbacks, form the bipartite incidence graph of leftover cycles and all their allowed core hub vertices. This incidence graph is a forest. If it contained a cycle, two distinct hub vertices would be selected on each participating direct path. The connecting segments in the original forest concatenate to a nonempty closed trail, using distinct edges since distinct pending cycles are edge-disjoint. A forest has no such trail.

Each leftover cycle must select exactly one incident hub and pays one unit. At a hub, the surcharge for zero or at least two assignments is zero. For one assignment the surcharge is zero if the vertex qualifies as a dominated singleton; two if it is an otherwise unused even-bridge U singleton; and infinity when it does not qualify. The U singleton splits into a U–U parallel pair of shortage four, and only its private mark is a new credit; the old U hub is already counted in the baseline. Candidate hubs are core vertices, not private marks.

Root the incidence trees. For each node store the minimum subtree costs with its parent-edge bit zero or one. Combine child messages in three states for the count of selected child edges: zero, one or at least two. Include the parent bit, enforce exactly one at cycle nodes, and apply the surcharge at hub nodes. The state set is constant, so the running time is linear in the supplied incidence graph. Store a minimizing choice to reconstruct the groups and then their paths. This optimizes only a fixed leftover set; it does not settle joint splice selection when some cycles have only group-eligible hubs.

The [checker](verify_grouped_fallbacks.py) verifies a cyclic join and compares the tree recurrence against all assignments in 5,000 generated incidence forests, including 2,631 feasible cases. The unrestricted Gallai conjecture remains open.
