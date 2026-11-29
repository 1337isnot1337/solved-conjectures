# Forest of unsubdivided edges

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). In the [shared-terminal lift setting](SHARED-TERMINALS.md), consider a bridge-deleted private component obtained from a connected simple core by replacing every edge by a route. The routes have positive length and disjoint fresh interiors. The component satisfies the alternating-spoke certificate under these conditions:

1. The routes of length one form a forest J in the core.
2. The subdivided edges joining two even-degree **core** vertices form a matching.
3. A route of length two whose endpoints are in the same component of J has a midpoint that is O or odd in the private bridge forest F. Here U, O and E denote zero, positive odd and positive even terminal degree.

The other bridge-deleted components may be any previously certified types. The shared-terminal rate is at most N/2, where N counts private vertices. The [usual finite even-copy conclusion](ALTERNATING-SPOKES.md) applies, with the separate requirement on the terminal subgraph. Condition 3 is automatic for arbitrary terminal neighborhoods if all such within-component routes have length at least three. In particular, a core with all degrees odd may leave any entire spanning tree unsubdivided while giving every nontree route at least two interiors.

## A mark on a cycle

Use the [core path-and-cycle partition](ONCE-SUBDIVIDED.md#core-paths-and-cycle-pairs); its lifted paths have one end at each odd core vertex and none at the even vertices. Every core cycle has a route interior, since J has no cycle. If it has only one interior, that route has length two and the rest of the cycle is a path in J. Condition 3 guarantees an O or odd-F mark.

With at least three candidates use the usual two-mark rule, deferring only the three-candidate case where all are even in F and U. With exactly two candidates, split directly at both if both are odd in F or both are even in F and dominated with the same type. For a remaining two-candidate cycle choose a mark by the [short-cycle rule](SHORT-SUBDIVISION-CYCLES.md): choose an odd-F mark if available, otherwise O, E with a U reserve, or U with the other U as reserve. For a deferred three-candidate cycle choose any interior, reserving another. A one-candidate cycle uses its O or odd-F mark. This produces an affordable interior mark for every deferred cycle.

## Choose an odd core host or two even core candidates

For each deferred cycle, let x be its selected mark and let a,b be the two endpoints of its route.

If one endpoint, say a, has odd core degree, use the existing local path ending at a. The arc from a to x staying inside the selected route has no vertex in that path other than a: all its interiors are fresh. Extend the path with that arc and keep the complementary cycle arc as a separate path. Those two simple paths preserve the old endpoints and subdivide the old endpoint edge at x. This works even if the host path meets every core vertex of the cycle.

Otherwise a,b are even in the core and have no lifted core-path endpoint. Add them to the cycle's candidate set and use a two-mark split instead of inserting it. By condition 2 all such added candidate sets are disjoint; all ordinary candidate sets are disjoint collections of route interiors. There are now at least four candidates unless the cycle started with one. In that case the original O or odd-F mark ensures that its three-candidate set is not the three-even-F-U exception. The usual budget pays every such split.

Make all the base splits first. The insertions always have a host because each required odd core endpoint already exists and all insertions preserve old endpoints. No seed is needed. After bridge gluing, the [short-cycle budget](SHORT-SUBDIVISION-CYCLES.md#odd-marks-and-the-global-budget) still applies: newly inserted odd-F marks become final degree-one endpoints, and newly inserted even-F marks add at most zero, one or two to shortage for O, E or U respectively. The initial cycle budgets give each original even-F U mark its own spare if it becomes internal in an endpoint path. All new credits are fresh route interiors. The alternating-spoke bound follows.

## A weaker check for a supplied core partition

The global matching condition is sufficient, not required by the proof. Once the host insertions are chosen, one can allocate distinct even core vertices on the remaining deferred cycles, whether or not they are adjacent to a marked route. Reserve two vertices for a cycle that starts with one candidate, two for a two-candidate cycle with both candidates even in F and U, one for any other deferred two-candidate cycle, and one for a deferred three-candidate cycle. The resulting candidate sets satisfy the same two-mark rule. The existence of these disjoint allocations is a bipartite matching test: replace each cycle by as many copies as its demand, and join each copy to every even core vertex on that cycle.

The [checker](verify_forest_subdivisions.py) verified 4,718 generated cores with varying route lengths and bridge parity, including 1,569 one-interior cycles, 2,385 odd-end insertions and 106 even-end repairs. It also exercises a forced single-interior triangle and a forced two-even-end square. The 58,102 resulting paths and 17,538 bridge splices passed exact coverage, simplicity, endpoint-cap and shortage checks. Samples use bridge leaves; the proof uses arbitrary bridge forests. The unrestricted conjecture remains open.
