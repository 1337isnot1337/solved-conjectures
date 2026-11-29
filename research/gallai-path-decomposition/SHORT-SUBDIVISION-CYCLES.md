# Short mixed subdivision cycles

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). In the [simple-core subdivision lift](SIMPLE-CORE-SUBDIVISIONS.md), allow an arbitrary matching of unsubdivided edges if the simple core contains no 4-cycle. In fact, it suffices that the chosen core path-and-cycle partition contains no 4-cycle with exactly two route interiors. The shared-terminal rate is at most N/2 under the same connected-host and bridge assumptions, with the same finite even-copy conclusion.

Use the previous core partition: add a dummy adjacent to the odd vertices, partition into simple cycles and remove the dummy to get paths and cycles. The odd core vertices are path endpoints once each. Lift the paths and apply the previous two-mark rule to cycles with at least three interiors. The three-even-U exceptions still admit first-contact insertion: the unsubdivided edges form a matching, so every core vertex of a cycle is adjacent to an interior. Every cycle of length at least five has at least three interiors. The only new case under the hypothesis is a triangle with two interiors.

## Prescribed midpoint insertion

Fix either midpoint x of the short triangle and a current path P touching the triangle. The midpoints are fresh. With one or two contacts, split P at a contact and assign the two arcs from it to x so that each half of P avoids the other vertices of its assigned arc. At most one extra contact needs to be avoided. With three contacts, at least one of the two core neighbors of x is extreme in their order on P. Split there. Attach the one-edge arc to the half that may have other contacts and the long arc to the half that has none. Empty halves are allowed. The new simple paths preserve both old endpoints and subdivide the endpoint edge at x.

Write U, O and E for zero, positive odd and positive even terminal degree. Choose the mark as follows:

- If either midpoint is odd in the bridge forest F, choose it.
- Otherwise, if either midpoint is O, choose it.
- For E,U choose E and reserve U. For U,U choose one and reserve the other.
- For E,E use the two arcs as a separate zero-shortage parallel pair.

A new even-F O mark never raises shortage. A new E mark raises it by at most one, charged to the reserved U in the E,U case. A new even-F U mark raises it by at most two, paid by the mark itself and the second midpoint in the U,U case. These are the exact [endpoint word increment bounds](ROOTED-CACTUS.md). The credits are disjoint.

## Odd marks and the global budget

Perform all insertions before [bridge gluing](BOUQUET-BRIDGES.md#gluing-across-bridges). The two local endpoint occurrences at a new odd-F mark become one final endpoint occurrence: glue one of the two occurrences to the forest endpoint there. Original local endpoint multiplicities are unchanged by insertion. A final endpoint cycle cannot use a path that traverses a bridge. Moreover, no odd inserted mark can be on a final endpoint cycle, since its final endpoint degree is one.

To bound the shortage, temporarily suppress the new even-F marks in the final endpoint graph. Each surviving cycle is then an intact original local cycle and has its original paid shortage. Every other component is a path. Give each U endpoint-graph vertex one credit from itself; charge an additional unit only for an internal U, using the path shortage upper bound. A new odd-F U mark is never internal. An old internal U must have even F degree and two old local endpoint occurrences, since forest odd endpoints are spliced and old core path ends have local multiplicity one. Such an old U lies on an originally split local cycle and has the same reserved spare as in the existing two-mark budget. An originally split cycle with two even-F marks can also break at a newly inserted odd mark. Its old budget already provided one extra credit for each U mark (two credits for U,U and one for a mixed pair), so it can pay the same path charges without assuming the cycle stays intact. Finally restore the new even-F marks, paying their incremental charges from the distinct credits above. Suppression creates no loop: within a block, a newly inserted chain subdivides a path with distinct ends, and a forest-containing closed endpoint walk cannot arise. It also does not remove old vertices or change their endpoint multiplicities.

To order the insertions, grow from the covered pieces in their connected core intersection graph. If every piece is deferred, partition any one lifted cycle using all its vertices as candidates; it has at least five vertices and is the only seed. Insert the remaining cycles using their own interiors. The resulting cap-two partition satisfies the alternating-spoke budget.

## What fails at an alternately subdivided square

This does not show that the lift inequality fails for squares. It does show that a particular midpoint may be impossible to prescribe, even allowing arbitrary switching rather than a single splice. Let a host path from s to t visit four contacts 1,2,3,4 in that order, with separate intervening vertices and nonempty tails. Add the cycle on the same contacts in the same cyclic order, with midpoints x on 23 and y on 41. A partition of this union into paths from s to x and x to t must have each path pass through all four contacts: each has degree four. Strip the tails and the two arms incident to x. The compressed multigraph has edges 12 twice, 23 once, 34 twice and 41 once. The first path starts at 1 and must end at 2 or 3. Its only such Hamilton vertex order is 1,4,3,2, and the unused edges are disconnected. In contrast, y is accessible by splitting at the first or last contact. A square for which both midpoints are affordable can therefore still be inserted, because each contact is adjacent to a midpoint. Here “affordable” means odd in F, O, or backed by the same distinct even-F U credits just described.

The [checker](verify_short_subdivision_cycles.py) independently enumerates contact splices, checks endpoint-word increments and enumerates all two-path replacements in the square fixture. The 5,000 assembled-piece tests covered all four mark choices, 3,815 three-contact insertions, 13,787 bridge splices and 49,242 resulting paths. These are tests of the construction. The full conjecture remains open.
