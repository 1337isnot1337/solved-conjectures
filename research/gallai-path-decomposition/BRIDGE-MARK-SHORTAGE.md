# Three-state shortage for bridge splices

Partial research on [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). Under the [selectable-mark hypotheses](BRIDGE-MARK-PROFILES.md), exact optimization needs only three arm states and two local mark counts. This works directly with shortage; the twelve ownership profiles remain useful when working with prescribed ownership masks.

## Global dominance and canonical order

Every endpoint component affected by a variable bridge route is a path. It contains the full chain of route pieces joined at inserted marks, since all those marks are fresh and have endpoint degree two. One of those pieces contains a real private bridge. A cycle in the endpoint graph would concatenate distinct edge-disjoint pieces into a closed trail traversing that bridge once. No such trail exists. The [cap-two shortage formula](ALTERNATING-SPOKES.md) therefore applies to the affected components in its path form, even when several variable trees are joined by fixed links. Unchanged endpoint cycles can be charged separately.

A path avoiding U has shortage zero. Otherwise it pays two for every gap between consecutive U vertices, and one for each exterior branch containing E. Thus replacing E by O cannot increase shortage. Replacing U by E cannot increase shortage either: if it was the last U, shortage vanishes; otherwise one gap disappears and at most one exterior indicator increases. For a selectable mark, it is therefore safe to choose the highest available label in the order O, E, U. This is a global comparison of complete paths, not an inclusion between the local ownership rules.

Inserting an internal O does not change any of these terms. Temporarily omit all cycles assigned O marks, optimize the rest, then restore the omitted cycles on arbitrary routes through their anchors. Every anchor lies on a route, and the original geometric hypotheses make the combined splices legal. The restored partition has more pieces, but the extra pieces do not change the shortage.

At a given route and anchor, let u and e count the U and E cycles assigned there. If u is at least two, use U, then all E, then the rest of the U marks. This puts all local E marks between U marks, so no exterior-E indicator can increase. If u equals one and e is positive, it suffices to try all E marks before or all after that U: either exterior side turned on by a one-sided order also had its local E marks in any split order. A single label has only one label order. These substitutions are valid in the completed word for every context. They prove the existence of a global optimum with canonical orders, even if a particular prescribed ownership assignment would prefer another order.

## Three states and a scalar

Process an open arm from its far end toward the join. In a first description, track whether a U has occurred and whether an E has appeared since the last U (or anywhere if no U has occurred). Charge each completed U gap by two and the far exterior penalty at the first U. A join between two arms with U pays two for the new gap. A join between exactly one arm with U and one without U pays one if either arm has a pending E. A join with no U pays zero.

Two of the four states merge. The state with a U and a pending E has exactly the same future costs as the state with no U and a pending E, plus one already owed. For joins this follows from the preceding rules. An appended U leaves both in the U-with-no-pending-E state, at the respective costs two and one; appended O or E leaves their states unchanged. Charge the difference immediately and use the following three states:

- 0: no U or E;
- 1: a pending E, with the extra unit already charged if a U preceded it;
- 2: a U, with no pending E.

Transitions are (new state, added shortage). O is the identity at cost zero.

| State | Append U | Append E | Close against 0 / 1 / 2 |
| --- | --- | --- | --- |
| 0 | (2,0) | (1,0) | 0 / 0 / 0 |
| 1 | (2,1) | (1,0) | 0 / 0 / 1 |
| 2 | (2,2) | (1,1) | 0 / 1 / 2 |

Start with state 0 at the empty word. An arm alone finalizes by closing against 0. The three closure rows are distinct even up to additive constants, so no two of these states can be identified by another scalar shift preserving all joins. One can apply a repeated E in constant time because further E's in state 1 cost zero; a run of U's charges two for each U after the first.

## Combine variable trees and fixed links

Retain the [interaction forest proof](BRIDGE-LINKS.md): each two-token fixed link joins different variable trees and the graph of these links is a forest. Root each of its components. Process a variable tree with a parent link from its parent-link token as its internal root. Among canonical choices, a message gives the minimum cost for each of the three states of the sole arm exported at that token, including the shortage of closed paths and the scalar already accrued on the exported arm. Append the fixed link toward the receiving tree, excluding the source token already processed and including the receiving token. This gives a three-state input row for the corresponding dummy arm. For a fixed one-token tail, scan its labels from the far end through the token. An isolated token is its own one-letter word. Fixed components without tokens are independent.

Inside a variable tree, each child supplies a row of three optimal costs. Combine rows by aggregating counts of the three types and retaining minimum scalar cost per count vector. Include every odd token as a dummy arm with its row, except at the internal root that exports to a parent link. At each vertex, pair all arms except one if there is an outgoing edge. At the exporting root, the omitted dummy is precisely replaced by the exported open arm. Allocate exact U/E substocks to each pair and the outgoing arm, applying the at-most-two canonical words. On a pair append the allocated word to one arm and close against the other. On the outgoing arm append the allocated word; at the exporting root append its own token label as well. A root with no parent link pairs everything and closes. Store choices for reconstruction.

All costs now count shortage directly and need no ownership total or restoration correction for O cycles. The recursion is exact by restriction of a canonical optimum and by reconstructing the routes and ordered splices from its witnesses. Each count-vector table has only three arm counts and two explicit stock counts. All transitions enumerate only constantly many state types, two mark counts per allocation and at most two orders, so the running time is polynomial. This formulation does not impose a prescribed ownership mask or a prescribed noncanonical order.

## Checks

The [three-state implementation](bridge_mark_shortage.js) is compared with both the earlier twelve-profile implementation and direct enumeration in [the integration checker](verify_bridge_mark_profiles.js). All 2,200 generated forests and the fixed-link, two-tail and order-sensitive fixtures agree. Separate exhaustive checks passed on 132,496 word joins and 25,600 comparisons of canonical orders with every local order. The generated physical graphs are trees; the proof also allows general fixed physical paths and independently charges unchanged endpoint cycles. Choosing the initial pieces in bridgeless regions and the unrestricted conjecture remain open.
