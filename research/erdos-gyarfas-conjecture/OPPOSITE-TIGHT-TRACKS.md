# Opposite tight tracks: overlap budget and a nested-cycle test

Erdős–Gyárfás conjecture, follow-up to [the same-direction track calculation](TIGHT-TRACK-CUT-WIDTH.md) and [the tight-ear exchange](REVERSE-TIGHT-EXCHANGE.md). These are conditional structural results, self-audited, not independently reviewed or a resolution.

Take a minimum conformal odd K₃,₃ subdivision H in a simple cubic bipartite graph and fix an exterior matching. Work on one arm. Let P be a tight alternating ear from a to b, increasing in arm coordinates, and Q a tight ear from d to c, decreasing, with a,d left-colored and b,c right-colored. Tightness means that the physical lengths of P,Q are b−a,d−c. Internally the ears use whole matched pairs. If they share a block, write x for the coordinate of its right vertex along P (using P's tight coordinate map) and y for the corresponding coordinate along Q (using Q's decreasing map). Their sum S=x+y is even.

## Opposite-track overlap invariant

Cross prefix P with suffix Q at this block, then likewise prefix Q with suffix P. After loop erasure these are alternating paths; the lengths before loop erasure are S−a−c and d+b−S. The same-arm minimum comparison gives
```text
2 max(a,c) ≤ S ≤ 2 min(b,d).
```
In particular disconnected arm intervals share no matching block. Both routes are shortest in the matching-block digraph between their own designated ports: a shorter alternating path would shorten the core. Hence any subpath between two prescribed blocks on either route is a shortest directed path. (Replacing it by a shorter path and erasing loops would otherwise shorten the whole route.) If two common blocks occur in the same directed order in P and Q, their intervening arc counts coincide, so S is the same at them. If they occur in opposite orders, S strictly increases moving along P: x increases and y increases too.

For the following preliminary observation ignore the option of equal-order promotion. Consequently the common blocks split into groups of equal S. Each group has consistent order on the two routes, and different groups appear in reverse order. Suppose successive groups have values S₁<S₂. Choose the last common block of the first group and the first of the second group along P. The P subpath between them contains no other common block. The backward-in-group-order Q subpath therefore has no interior intersection with it. Joining the two gives a simple directed cycle, and reinstating its distinct matched pairs gives a physical simple cycle of length S₂−S₁. In particular a dyadic-free host has no gap four or dyadic gap at all, and an overlap of coordinate length L permits at most 1+floor(L/3) distinct groups. This last statement concerns groups, not individual shared blocks.

The cross routes for the two extreme sums can be used without any loop erasure: use a prefix of P and suffix of Q at a common block of smallest S, and a prefix of Q and suffix of P at one of largest S. Their opposite tails do not meet, by the group order just proved. Thus when the endpoints are distinct these yield ordinary simple closures of lengths S_min−2 min(a,c) and 2 max(b,d)−S_max, respectively. They may share vertices with one another; no simultaneous disjointness is claimed.

## Equal promotion eliminates reversed common order

In the actual minimum-core setting the common blocks in fact occur in the same directed order. Suppose instead there are consecutive sum groups A,B in P order, with B before A on Q. Let α and β be the arc length from first to last common block within each group. These lengths agree on P and Q by shortest-path optimality. Let p be the number of arcs on P from the last of A to the first of B, and q the number of arcs on Q from the last of B to the first of A. These two connecting pieces are each free of any other common block, because the groups are successive on each path.

Promote the whole tight ear Q into the arm at no net change of order: the old odd arm segment has an even number of inner vertices and can be matched in consecutive pairs. The P connecting piece of p arcs, read from its left block vertex to its right block vertex, is a genuine (2p−1)-edge alternating path in the new exterior between two promoted vertices. Its intermediate matching blocks are unaffected. Its endpoints occur in reversed order on the promoted Q, where their coordinate separation is 2(α+q+β)+1 (the plus one is the difference between the left endpoint at the later block and the right endpoint at the earlier block). Minimality gives p≥α+q+β+1. Promoting P instead and testing the other connecting piece gives q≥α+p+β+1. The two inequalities are incompatible. This eliminates all reverse groups, not merely large jumps, without a dyadic assumption.

A useful equivalent local rule: after promoting a tight ear, no nonmatching edge can connect two of its promoted vertices except one of the already used arm edges, since any other would be a chord with span greater than one. If all the blocks of a second tight ear are supported by the first one, the shared blocks therefore form one consecutive directed segment. The arithmetic below also analyzes a reverse-order local prism to identify what the promotion argument rules out even when the bare path union has no dyadic cycle.

## Nested intervals with a common-order corridor

Suppose the intervals are strictly nested, with outer span D=max(b,d)−min(a,c), and all common blocks occur in the same directed order. Let the shared corridor length s be the physical length from the right vertex of their first common block to the left vertex of their last common block on either route. The two lengths agree by shortest-path replacement. One may also reroute Q through P on this corridor; it remains tight, since the tails have no other common blocks. In either presentation the four tails beyond the corridor are mutually internally disjoint and use no old arm vertices other than their prescribed endpoints.

At the right vertex of the first common block join the two incoming tails; at the left vertex of the last common block join the two outgoing tails. Use the two disjoint old-arm connectors joining the lower endpoints to each other and the upper endpoints to each other. They give one simple cycle, because the two source endpoints a,d lie on opposite ends of the nested coordinate interval, not at the two lower endpoints. Its length is
```text
(b−a)+(d−c)−2s + (distance between lower endpoints)
                  + (distance between upper endpoints)
= 2(D−s).
```
Thus D−s dyadic is forbidden. This calculation uses neither a common edge beyond the corridor endpoints nor an assumed lift of a contracted walk. In particular, a strict nested opposite-direction length-three ear cannot share its one block with a tight length-(2^k+1) ear in a dyadic-free graph. A strict nested opposite length-five ear supported by two blocks of a tight length-(2^k+3) ear is also prohibited: equal promotion gives the same order, the blocks must be consecutive in P (the intervening directed distance is one), and s=3.

## Opposite length-five returns on two reversed blocks

The reverse order is impossible in a true minimum core by equal promotion. Here is an exact local model showing why absence of dyadic cycles in the mere path union, without the minimum-core requirement, would not suffice. The calculation allows arbitrary long-ear span. Translate the increasing tight ear P to [0,D], D=2m+1. Its blocks in order have right/left vertices R_i,L_i at coordinates 2i−1 and 2i. The decreasing length-five ear Q has [c,d] strictly inside, d=c+5. Suppose its two blocks are those at indices v,u on P with u<v. Thus Q is the path old d–R_v–L_v–R_u–L_u–old c. Its nontrivial new edges are the two attachments and the backward edge L_vR_u. The opposite-track sum bound gives 2u≥d−6 and 2v≤d+2, so the backward jump has gap at most four. The alternating cycle through this back edge and the long track has length 2(v−u+1), so only gaps two and four can survive 4 and 8.

The graph consisting only of the old arm, P and Q has an exact weighted prism spectrum. Along the old arm and P, the six marked junctions in cyclic order are
```text
old c, old d, L_v, R_v, L_u, R_u.
```
The six polygon edges in this order have lengths
```text
5, 2D−d−2v, 1, 2(v−u)−1, 1, 2u+c−1.
```
The additional edges join junctions 0–4, 1–3 and 2–5, each of length one. Thus suppression of the unmarked degree-two vertices gives a triangular prism. Its triangles are (0,4,5) and (1,2,3). All simple cycle lengths in this graph are exactly the two triangle perimeters and the twelve lengths obtained as follows: choose two of the three edges between the triangles, and on each triangle independently choose either the direct edge or its other two-edge path between the two endpoints. The list is complete because a cycle crosses the cut between triangles an even number of times and that cut contains three edges. All listed weighted cycles lift to actual simple cycles, and any tails beyond the marked interval do not add cycles.

**The same prism handles any two reversed shared blocks, not only a length-five ear.** Suppose the increasing ear is outer [a,b], and P and Q share exactly the blocks U,V, in P order U,V and Q order V,U. Write x_U<x_V for their right-vertex coordinates on P and y_V>y_U for their right-vertex coordinates on Q. Before suppression the same six junctions are old c, old d, L_V, R_V, L_U, R_U. The weights around the polygon are
```text
d−c, 2b−d−x_V−1, 1, x_V−x_U−1, 1, x_U+c−2a,
```
and the three connecting paths 0–4, 1–3, 2–5 have lengths y_U−1−c, d−y_V, y_V−1−y_U respectively. The intervening portions of Q have no extra common vertices with P, by the exactly-two-block premise. The same fourteen-cycle rule is therefore exact for this general weighted prism; it does not depend on the lengths of the three attachments being one. Reflect the arm first if the decreasing ear is outer.

For the bare path union in the tight eleven-edge case, the only dyadic-free configuration of this reversed supported pair is c=3,d=8,u=1,v=5. This is a consequence of the reusable prism test, not a numerical version of the conjecture. For c=1 the allowable pairs before the dyadic test are (1,2),(1,3),(1,4),(2,3),(2,4),(3,4), and the prism contains respectively a cycle of length 4,4,8,4,16,4. The c=5 cases reflect those for c=1, interchanging the colors in the reflected coordinates. For c=3 the gap-two candidates (1,3),(2,4),(3,5) all have an 8- or 16-cycle, and the only remaining gap-four pair is (1,5); its prism spectrum contains no dyadic length. The survivor is a subcubic local model, not a counterexample to Erdős–Gyárfás. Promoting P exposes the backward edge L₅R₁ as a shortening chord, so this survivor is not compatible with minimum-order choice.

The matching viewpoint and alternating comparison are from the earlier core notes and the broader [conformal-cross framework](https://doi.org/10.1007/s00493-026-00211-4). The current open full target and earlier finite/structural results are documented by [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594) and [issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296). No exact prior resolution or priority claim is made. The new test constrains an actual nested pair; it does not force an opposite tight ear inside an extremal longer ear.

## Cross-arm overlap of tight ears

The same promotion idea also improves the older short-ear overlap bounds for **arbitrary** tight ears on different arms. Suppose tight ears P on A and Q on B share matching blocks. Promote P. Take the prefix of Q to the right vertex of its first common block and the suffix from the left vertex of its last common block. Each is now an alternating route with no promoted internal block. If k is the number of directed arcs between those two common blocks along Q, their two lengths sum to |Q|−1−2k. This can be compared to the required old core distances in the new witness.

For nonincident arms A=(L_i,R_j), B=(L_u,R_v), the two minimum comparisons are the corner lengths w_(u,j) and w_(i,v). Thus |Q| is at least their sum plus 1+2k, and the analogous bound holds for P after interchanging roles. In particular nonincident tight ears cannot share a block in a uniform-arm core: each tight ear between internal ports is shorter than an arm, whereas the two corner lengths sum to twice that common arm length.

For incident arms with common left branch, the suffix comparison alone requires its length to be at least the distance from the common branch to Q's right port b_Q. If Q travels away from the common branch, its entire length is already smaller than b_Q's distance, giving a contradiction. Thus both ears must travel toward the common branch in this case. More explicitly, writing ρ for the promoted right endpoint at the first common block, the prefix comparison gives at least the arm distance of ρ from the branch; hence the sum of those two distances is at most |Q|−1−2k. Interchange colors and reverse the arm ordering for a common right branch. These restrictions are about shared matched pairs, not about arbitrary H-intersecting walks.

## Reproduction

Run `python3 verify_opposite_tight_prisms.py`. The checker directly builds the original arm and both paths, enumerates its simple cycles, and compares their lengths against the weighted prism rule. It verified 22 length-eleven supported-pair fixtures and 1,800 general weighted prism spectra. The equal-promotion exclusions use the written minimum-core argument and are not inferred from absence of a cycle in these local fixtures.


## A directed cycle needs at least four orientation changes

Fix any collection of same-arm tight ears; allow both spatial orientations. Label an exterior nonmatching arc by an orientation if it occurs in at least one of the chosen ears of that orientation. An arc may carry both labels. Within either orientation the aligned-track lemma assigns a consistent coordinate to each used block and its two vertices. The arcs go strictly in the permitted spatial direction.

Any directed subpath of arcs of one orientation extends to a tight ear of that orientation: take a prefix of an ear of that orientation containing its first block, use the given subpath, and take a suffix of an ear containing its last block. The coherent coordinate order makes this concatenation simple (the interior coordinates strictly progress in one direction), the entire matched pairs are used, and the physical length equals the old span. The prefix and suffix may originate in different ears; this does not affect the placement of the endpoints, which are the original left and right core ports.

Now take a simple directed cycle entirely made of these arcs and label each of its arcs by either available orientation. It cannot have no sign changes: all arcs of a single orientation progress strictly along that coordinate. If it has two sign changes, the two monochromatic segments go from X to Y and from Y to X. Extend each to a tight ear as above. In that pair of tight ears the common blocks X,Y occur in opposite directed orders, contrary to equal promotion. Thus **every** available labeling of the cycle has at least four changes. This obstruction is about cycles in the contracted matching network, not an assertion that all cycles in the original graph contract to directed ones. It is a next-case filter after the two-ear obstruction: a search for a genuinely mixed tight-ear return can restrict attention to at least four orientation changes.


## Directed cycle travel budget along a tight ear

There is also a quantitative projection that does not assume the cycle's arcs come from tight ears. Let P be any tight ear with blocks numbered in its directed order. Let an arbitrary simple exterior directed cycle C meet at least two of its blocks. Split C into excursions between consecutive visits to P. For an excursion of r arcs from block i to block j, promote P. The excursion becomes a (2r−1)-edge alternating path between promoted vertices at separation |2(j−i)−1| along the arm, since its interior avoids all P blocks and the old core. Therefore an increasing jump costs at least j−i arcs and a decreasing jump costs at least i−j+1. If V is the sum of the increases in the cyclic list of visited indices and D₋ is the number of decreasing jumps, the total directed cycle length R obeys
```text
R ≥ 2V + D₋ ≥ 2(max visited index − min visited index) + 1.
```
Opposite directions must balance their total index displacement on a cycle. This proof is independent of any orientation labeling, loop erasure, or assumption that an entire cycle lifts with an arbitrary substituted matching. It gives a necessary projection bound, not the existence of such a return or a contradiction at arbitrary depth.
