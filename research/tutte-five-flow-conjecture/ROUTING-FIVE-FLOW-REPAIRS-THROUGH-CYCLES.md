# Routing five-flow repairs through cycles

Fix a circulation $`f`$ over $`\mathbb F_5`$ on a graph $`G`$. Its exact set of zero edges is $`R`$. Work in $`H=G-R`$, with the nonzero currents inherited from $`f`$. A single-path repair sends a fixed nonzero increment through $`H`$ between the endpoints of a zero edge. Disjoint cycles can allow this transfer even when neither arc of a cycle accepts the full increment.

## Exact transfer through one cycle

Orient a cycle $`C`$ cyclically and read the signed original values $`f_i`$ in this order. Distinct vertices $`s,t`$ divide it into an arc $`I`$ oriented from $`s`$ to $`t`$ and the complementary arc $`J`$ oriented from $`t`$ to $`s`$. To send $`c`$ from $`s`$ to $`t`$ while preserving all other divergences, add $`a`$ on $`I`$ and $`a-c`$ on $`J`$. These are all possible corrections using just the cycle edges: each arc must have constant increment, and the difference at $`s`$ is prescribed. The exact number keeping all edges nonzero is
```math
 5-\left|\{-f_i:i\in I\}\ \cup\ \{c-f_i:i\in J\}\right|.
```
In particular, if at most two distinct signed values occur around the entire cycle, a transfer is possible for any two vertices and any $`c`$. At most four of the five choices of $`a`$ are forbidden. Cycles of constant absolute magnitude have this property, as do some cycles using two different magnitudes.

For example, on a four-cycle with signed currents $`(1,-1,1,-1)`$ take opposite vertices and request $`c=1`$. Sending one unit on either single arc would create a zero. The two-arc formula gives exactly one choice, $`a=3`$, which keeps all four currents nonzero.

## A sufficient condition for simultaneous restoration

Contract any vertex-disjoint collection of cycles having at most two signed values. For a requested nonzero increment $`c`$, allow each remaining edge to be traversed in exactly those directions for which adding $`c`$ in that direction keeps its current nonzero. The rule uses the old currents on the uncontracted edges.

For each selected zero edge choose an orientation and the nonzero increment to put on it. Seek a simple directed return path with that increment from its head to its tail in the contracted graph. A path of length zero is allowed when both endpoints lie in one contracted cycle. Suppose these paths use disjoint uncontracted edges and no contracted cycle is used by two paths, including at their endpoints. They may share ordinary vertices. Then all the selected zero edges can be restored simultaneously without creating any new zeros.

To lift one path, record its entry and exit in each contracted cycle, using the actual endpoint at a starting or ending cycle. If they differ, the transfer formula realizes the desired increment. If they agree, leave that cycle unchanged. Along the uncontracted edges use the chosen path increment. Adding this correction and the return along the selected zero edge preserves divergence at every vertex. The disjointness hypotheses keep the separate corrections from altering each other's edge values. In particular a family covering $`R`$ gives a nowhere-zero five-flow on the original wiring. The [removable matching theorem](A-LARGE-MATCHING-CAN-BE-REMOVED-FROM-THE-PHYSICAL-GRAPH.md) supplies base circulations with any prescribed nonempty zero subset of its matching; this criterion tests how those zeros can be restored together.

## Consequences for every one-zero flow in a cubic obstruction

Suppose $`G`$ is a connected bridgeless cubic graph with no nowhere-zero five-flow and $`R=\{e\}`$ for $`e=uv`$. Take any family of disjoint cycles as above. In the contracted graph the images of $`u,v`$ are distinct. Along **every** simple path from the image of $`u`$ to the image of $`v`$, the signed currents read in the path direction include all four nonzero residues. Otherwise select an increment whose negative is absent and lift the path to repair $`e`$.

For every $`c\ne0`$ there is also a bond through $`e`$ whose shores do not split any cycle in the family and whose other edges all carry outward value $`-c`$ on the $`u`$ side. To see this, take the vertices reachable from $`u`$ in the contracted residual graph with increment $`c`$. They form a connected set excluding $`v`$. Keep the connected component containing $`v`$ in its undirected complement and add all other complement components to the reachable shore. The new shore remains connected, and every edge of its boundary in $`H`$ already left the original reachable set. Each has outward value $`-c`$. Lift the two connected shores and restore $`e`$ to their cut. This is a bond; the number of its edges other than $`e`$ is a positive multiple of five by conservation. The two choices $`c`$ and $`-c`$ give distinct bonds saturated on the same chosen cycles.

In a cubic graph one can take **all** cycles of constant absolute magnitude simultaneously. A vertex has at most two nonzero incident edges of either magnitude: three values from $`\{\pm a\}`$ cannot sum to zero modulo five. Thus cycles of a given magnitude are vertex-disjoint, and cycles of different magnitudes cannot meet in a cubic graph. In this choice the vertices off all these cycles, excluding $`u,v`$ themselves, separate $`u`$ from $`v`$ in $`H`$. Indeed a path avoiding those vertices projects to a walk with only contracted cycles as internal vertices, from which one can extract a simple path. At any such cycle each nonzero external edge has the other magnitude, since the two cycle currents at its endpoint have equal magnitude and the third is nonzero. The entering and leaving edges of every internal contracted cycle therefore have the same magnitude. Induction along the path gives only one magnitude on all its edges, contrary to the four required residues. The same contradiction holds for a single-edge path; if the images coincide, the exact transfer already repairs $`e`$.

These cut and separation conditions hold for each actual one-zero circulation, irrespective of the lengths of its cycles. They provide obstructions to the repair criterion. They leave open whether every smallest counterexample admits a choice of circulation and paths giving a simultaneous repair.
