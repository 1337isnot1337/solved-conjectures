# Matching of unsubdivided edges

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). Let the host be connected, with a nonempty marked terminal set. Suppose each component after deleting private bridges is a previously certified component, or is obtained from a simple core by replacing each edge by an internally disjoint route of positive length. The routes of length one must form a matching in the core. There is no girth restriction. For arbitrary terminal neighborhoods and bridge attachments, the shared-terminal rate is at most N/2, where N is the number of private vertices. The [finite even-copy conclusion](ALTERNATING-SPOKES.md) still applies, with the usual separate requirement on the terminal subgraph.

## Disjoint short squares

Use the [core path-and-cycle partition](ONCE-SUBDIVIDED.md#core-paths-and-cycle-pairs). Its lifted core paths have exactly one endpoint at each odd core vertex and none at any even core vertex. Any core cycle has at least two route interiors; if it has exactly two, it is a triangle or a square. Use the [existing cycle rules](SHORT-SUBDIVISION-CYCLES.md) for triangles and every cycle with at least three interiors.

A square with two interiors has two opposite unsubdivided edges. Any two such squares of this edge-disjoint partition are vertex-disjoint. A shared core vertex would force both squares to use the unique unsubdivided matching edge at that vertex, contrary to edge-disjointness.

## Choose the host or enlarge the reserve

Let F be the bridge forest; use U, O and E for zero, positive odd and positive even terminal degree. For a short square already paid by two odd-F marks or two even-F same-type dominated marks, split at both midpoints. Otherwise choose a midpoint x by the [short-triangle mark rule](SHORT-SUBDIVISION-CYCLES.md#prescribed-midpoint-insertion). Prefer odd F degree, then O. If the types are E,U, choose E and reserve the U; if they are U,U, choose one and reserve the other.

Let a and b be the core neighbors of x.

- If a or b is odd in the core, choose that vertex, say a. One current local path ends at a. Extend it across the single edge ax, and use the long square arc from a to x as a separate path. The extension is simple because x is a fresh interior; the long arc may meet the old path, but it is a separate simple path. In the endpoint graph this subdivides the old edge at x, preserving the old endpoint a. The [established budget](SHORT-SUBDIVISION-CYCLES.md#odd-marks-and-the-global-budget) pays for the inserted mark, including when it is odd in F and gets spliced there.
- If both a and b are even in the core, neither has a core-path endpoint. Use a, b and the two midpoints as four candidates for the [two-mark rule](ONCE-SUBDIVIDED.md#core-paths-and-cycle-pairs). These candidates cannot conflict with other short squares, whose vertices are disjoint, or with other cycles, which choose only route interiors. The four-candidate rule pays the split for all terminal types and bridge parities.

First add the short squares handled by splitting, then insert those using a core-path endpoint. Each available odd core endpoint is preserved by these operations. Incorporate the deferred triangles and larger cycles by the usual growth along the intersection graph of the core pieces. If no initial piece is available, there is no deferred short square requiring insertion: any such square would already have a host at an odd core endpoint. Seed with a remaining lifted cycle using all its vertices, as before. Every remaining insertion uses only fresh route interiors for new endpoints and credits, so it preserves the square budgets. Apply bridge gluing and then the alternating spokes.

The earlier [fixed-host square obstruction](SHORT-SUBDIVISION-CYCLES.md#what-fails-at-an-alternately-subdivided-square) still holds. This proof does not require inserting a square at a prescribed midpoint into a prescribed path. It uses a specifically chosen host ending at a contact, or it pays for two new paths using disjoint core reserves.

The [checker](verify_matching_subdivisions.py) tested 5,000 generated cores, covering 456 short squares, 280 odd-core-end insertions, 120 four-candidate repairs, 29,787 bridge splices and 86,063 final paths. Two forced fixtures exercise the odd-core host and the all-U four-candidate budget. The unrestricted Gallai conjecture remains open. Adjacent unsubdivided edges can create single-interior triangles and are not covered here.
