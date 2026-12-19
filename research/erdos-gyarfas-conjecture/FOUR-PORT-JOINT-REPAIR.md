# Erdős–Gyárfás conjecture: a joint repair across the four-port split

**Status:** partial comparison, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Uses the [four-port bridge structure](UNMARKED-BRIDGE-PORTS.md) of the spanning tie.

Suppose the unmarked graph $`U`$ has a nontrivial bridge. On each shore label its own bridge endpoint 0 and the three marked endpoints 1,2,3 according to corresponding markers. The all-one-color shore is $`X`$, and the shore where only 0 has the opposite color is $`Y`$. Write $`\mathcal D=\{4,8,\ldots\}`$.

For every prescribed pair $`j,\ell`$ of the three ports of the bipartite graph $`F`$, write $`k`$ for the omitted one. One of the following holds:
1. A simple cycle of $`F`$ has length in $`\mathcal D+2`$, uses exactly ports $`j,\ell`$, and avoids the bridge.
2. A simple cycle of $`F`$ has length in $`\mathcal D+4`$, uses all three ports, and contains the bridge.
3. There are **two vertex-disjoint cycles** in $`F`$ whose lengths sum to $`d+4`$ for $`d\in\mathcal D`$. One uses the bridge and just one of $`j,\ell`$; the other uses no bridge and uses $`k`$ and the other of $`j,\ell`$.

This tightens the earlier independent-shore composition: the total in cases 2 and 3 involves one dyadic value, not a sum of two unconstrained ones. It still does not imply that case 1 holds.

## Proof

Start with the suppressed graph $`Q`$. Delete the unmarked bridge and marker $`k`$. Keep markers $`j,\ell`$ as edges linking the two shores. In $`X`$ add an edge between 0 and $`k`$, which is absent because those ports have the same color. In $`Y`$ identify 0 and $`k`$, contracting their edge if present. Opposite colors imply no common neighbor in that shore. There is no parallel edge involving its other shore, since the repaired pair is disjoint from the two surviving cross endpoints on its side. Every defect is repaired except possibly the merged vertex when 0 and $`k`$ were adjacent, and that vertex has degree two. The new graph has $`h-4`$ vertices, where $`h`$ is the order of $`F`$; even doubling at the lone possible defect is strictly smaller than the original minimum order $`2h-1`$. Thus it contains a simple dyadic cycle.

An even cycle confined to one shore cannot use that shore's repair actively: the added edge in $`X`$ closes an even old path with one edge; the active identification in $`Y`$ opens the cycle into an odd old path without changing the length. An unmodified cycle confined to a shore already belonged to $`F`$. Therefore the dyadic cycle uses both surviving shore-crossing edges.

From the original bipartition, the two surviving marks each switch the parity rule (they join same-color vertices); so do the added same-color edge in $`X`$ and an active opposite-color identification in $`Y`$. The total number of these switches on an even cycle is even, as can be seen by counting original color changes after opening the cycle at any active identification. Since there are two surviving marks on the cycle, the within-shore repairs are either both inactive or both active. In the inactive case the cycle already exists in $`Q`$; expand the two marks to get case 1.

If both repairs are active, each shore portion of the cycle splits into two disjoint old simple paths. The endpoints on each shore are exactly its four distinct original terminals. The two paths match each of $`0,k`$ to a different one of $`j,\ell`$. If the dyadic comparison cycle has length $`d`$, then the total of the four old path lengths is $`d-3`$, since the two retained markers and the added edge in $`X`$ contributed three edges and identification contributed none. Restore the original bridge and the three two-edge port paths linking matching indices of the two shores. These add seven edges, so the resulting union has total length $`d+4`$. All vertices have degree two in the union, and the internal port vertices of the three original connectors are distinct from the shore paths. If the two matching patterns in the shores differ, the union is one simple cycle, giving case 2. If they agree, the union is two vertex-disjoint cycles, one corresponding to the pair containing 0 and one to the pair containing $`k`$; this is case 3. This argument uses compatible disjoint paths from a single witness in the comparison graph, rather than matching exponents across independent repairs.

## A separate avoidance check

For either endpoint $`x`$ of the bridge there is an exact-two-port $`\mathcal D+2`$ cycle in $`F`$ avoiding $`x`$, although the pair is not prescribed by this check. Delete the bridge in $`Q`$ and suppress just the endpoint $`x`$, adding an edge between its two remaining neighbors within its own shore. They share a color, so the edge is new (all existing marked edges cross the split). Only the other endpoint of the bridge remains defective. Duplication again gives a strict comparison and forces a dyadic cycle. The cycle uses zero or two of the three shore-crossing markers. The sole new within-shore marker cannot occur on an even cycle with that parity count. The cycle then uses two of the original markers (zero would already give a dyadic cycle in $`F`$) and avoids $`x`$. Expand those two marks.

Credits: this uses Ducoffe–Dumitru's minimum-counterexample and duplication framework, and the earlier four-port tests. Searches for the specific paired repair across the marked bridge did not verify an identical result. No priority claim.
