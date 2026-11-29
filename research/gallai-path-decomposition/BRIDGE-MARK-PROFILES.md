# Selectable marks in bridge-forest splices

Partial research on [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). The [fixed-link bridge-forest optimizer](BRIDGE-LINKS.md) extends from U-only cycle marks to fresh marks of all terminal types. It can choose a mark from a list on each cycle and can optimize the order of cycles sharing an anchor.

## Scope

Keep the supplied variable forest of actual private bridges, fixed paths, and jointly legal splice geometry of the previous theorem. Every pending cycle touches the forest only at its own anchor. Distinct-anchor cycles are disjoint; same-anchor cycles meet only at their shared anchor. Each cycle has a nonempty list of permitted marks off the forest, away from the anchor. Each permitted mark has no old endpoint occurrence and satisfies the previous even private bridge-degree hypothesis. Cycles and fixed pieces are edge-disjoint, so these mark choices and all orders at tied contacts realize simple paths as before. In particular a mark choice on one cycle cannot conflict with a mark choice on another. This allows U, O or E labels from the [two-copy ownership model](ALTERNATING-SPOKES.md).

## The profile of an open arm

A mask is one of the four subsets of {A,B}. Keep the token reservation cardinality and fixed-tail credit in the already-earned score. Parameterize an open arm by a profile g(b) indexed by the exact mask b owned by its last vertex on the unclosed edge toward the join. The profile includes the credit for that mask when the last vertex is a mark, and otherwise includes only ownership at previously appended marks. A bare arm with token reservation S has profile zero at S and minus infinity elsewhere.

Let an appended mark have label L. At the newly closed edge the old arm's last vertex owns mask c and the new mark owns mask a. The new mark reserves b toward the new opening. The transition is

~~~text
g_new(b) = |b| + max(g(c) + |a|)
                 over c ∩ a = ∅ and L permitting (a,b).
~~~

U permits only empty masks; O permits disjoint masks; E permits masks whose union is contained in a single copy type. The pair closure between arms with profiles g and h earns max(g(b)+h(c)) over disjoint b,c. Every internal ownership is counted once, and the only new edge collision is exactly the disjointness test. Normalize a profile by subtracting its maximum and add that maximum to the already-earned score. This discards no relevant information, since append and closure are additive under scalar shifts.

Exactly twelve normalized profiles are reachable. Here are all transitions, with outputs written as (new profile, added scalar). Columns in the profile vector are empty, A, B, AB. All U transitions are (0,0): at a U mark both masks must be empty, and the previous normalized profile can realize its maximum.

| ID | Normalized profile | Append O | Append E |
| --- | --- | --- | --- |
| 0 | (0,−∞,−∞,−∞) | (4,2) | (5,2) |
| 1 | (−∞,0,−∞,−∞) | (6,2) | (7,2) |
| 2 | (−∞,−∞,0,−∞) | (8,2) | (9,2) |
| 3 | (−∞,−∞,−∞,0) | (10,2) | (5,1) |
| 4 | (0,0,0,0) | (4,2) | (5,2) |
| 5 | (−1,0,0,−∞) | (11,2) | (5,2) |
| 6 | (−1,0,−1,0) | (6,2) | (7,2) |
| 7 | (−1,−1,0,−∞) | (8,2) | (9,2) |
| 8 | (−1,−1,0,0) | (8,2) | (9,2) |
| 9 | (−1,0,−1,−∞) | (6,2) | (7,2) |
| 10 | (−2,−1,−1,0) | (10,2) | (5,1) |
| 11 | (−1,0,0,0) | (11,2) | (5,2) |

Substitution into the four-mask recurrence gives each row. The first four states start bare, states 4 through 10 occur in one step from them, and state 11 occurs by appending O to state 5. The table is closed, proving exactness of the twelve-state enumeration.

## Integration and choice of mark

Replace the old eight arm types by these twelve profiles in the count-vector recursion. Keep the four-mask tables for fixed path links and their factor forest unchanged. The local input stock has one class for each of the seven nonempty subsets of {U,O,E}. A cycle belongs to the class of labels occurring among its permitted marks. Only this class affects ownership. Since geometry guarantees any choice on any cycle of that class is legal, a witness can translate chosen labels back to actual cycles and marks.

For a fixed substock assigned to a paired route or an outgoing arm, memoize the best added scalar for every input and output profile. Take a remaining cycle class, choose any label in the class, apply its transition, and recurse on the smaller stock. At closure all local marks on that route can be appended to just one of the joined arms, in order from that arm toward the other; this realizes every order at the common anchor. On an outgoing arm update the profile and carry its scalar along. Split the remaining stock among the other pairs and require it to be exhausted. Each count vector retains the best already-earned scalar; equal normalized profiles are interchangeable at the join, regardless of their histories. Recover all choices from witnesses. Twelve arm counts and seven stock counts are constant dimensions, so exhaustive count-vector recurrences are polynomial in the explicit forest and list of cycles. The number of path occurrences is fixed, hence maximizing ownership gives exact minimum shortage for the supplied scheme.

A U choice can be discarded whenever the same cycle offers an O or E choice with the same splice geometry: either positive type permits the empty ownership used at U, so replacing U cannot decrease the optimum. One cannot similarly infer an ordering between O and E from their local rules.

For example, on one bridge with an O end and an E end, put a U-marked cycle and an E-marked cycle at the same anchor. The words O–U–E–E and O–E–U–E have shortages one and two respectively by the exact path formula. Both orders use the same bridge, cycles, and marks. A mark count alone cannot distinguish them.

## Checks

The [checker](verify_bridge_mark_profiles.js) enumerates all reachable profiles, then compares the full linked-forest recurrence against explicit incidence pairings, route tracing, allocation to routes, insertion in every order at each anchor, selection of concrete terminal labels, and the endpoint-word shortage formula. All 2,200 generated cases agreed; 123 had two-token fixed links, 1,580 had a multi-label choice and 1,245 had colocated cycles. It also checks separate fixed-link, two-tail, and order-sensitive fixtures. The supplied geometric and cap-two hypotheses remain essential. The unrestricted conjecture remains open.
