# Partially subdivided cubic cores in a protected terminal host

**Scope.** In the balanced complete-interface slot model with integer reserve t and total brick width at most 2t+1, a failed terminal host cannot have a spanning protection obtained from a loopless cubic 3-edge-connected multigraph by subdividing every edge once. The same holds if at most four edges are left unsubdivided and there is at least one midpoint, or if five are left unsubdivided and the exterior forest is nonempty. More generally the inequality below is necessary for failure. This is not a resolution of Chvátal's conjecture. No independent review or priority claim.

Let the core have h vertices and m=3h/2 edges. Each edge has either no new vertex or one new midpoint. Write J for the number of midpoints, d=m−J for the number of unsubdivided edges, and u for the number of edges in the protected exterior forest. The resulting protection R is simple, as a spanning subgraph of the actual simple brick quotient. The total protection count and width reserve give
```text
|P|=m+J+u,     sigma=2t−h−J−u≥0.
```
If J≥1, then |P|<3t by this inequality (the same strict bound holds if u>0). Therefore there can be at most two terminal SCCs, each with protected degree at least 2t. Assign each exterior brick to a terminal it reaches and choose a reach group with most protected incidences; let W be its predecessors and K its terminal. Put beta=ceil(d_P(W)/2). The groups partition all 2u exterior incidences, so beta≥ceil(u/2). Here d_P is incidence sum, not cut size.

Mark every host slot visible to W; there are q≥t−u+beta. A hub is *covered* if it belongs to K or is adjacent to a K midpoint. No marked edge can touch a covered hub. One can depart directly from a K endpoint or first arrive at the hub by a half-edge on a different core channel. Such two releases are safe: removing at most one edge from each of two channels leaves every midpoint attached and the remaining intact channels connect all hubs, by 3-edge-connectivity. If the arrival uses the departure's channel, its K midpoint is already an endpoint of the departure and needs no arrival release. This includes the direct-edge case.

Let z be the number of covered hubs. The actual hubs of K contribute at most 3z to its protected degree. Each K midpoint belongs to a distinct core edge with both ends covered. Since q>0, Z is proper; it is nonempty by the terminal degree bound. Its core cut has at least three edges, so there are at most (3z−3)/2 core edges within Z. Thus 2t≤d_R(K)≤6z−3 and z≥t/3+1/2. Assign every marked slot to an uncovered hub incident with it, arbitrarily choosing one for an unsubdivided edge. Each uncovered hub receives at most three slots from distinct channels. Consequently at least r≥(q−(h−z))/2 hubs are assigned two or more slots: without these r hubs the remaining h−z−r can each receive at most one. Write B for these r rich hubs.

Every K-incident protected slot is invisible to Pred(B). Otherwise release it to reach a rich hub, then use one of its assigned marked slots on a different channel to return via W. This retains connectivity and gives a forbidden mixed SCC. The case B empty gives the same numerical bound using reverse reserve at W. The slots touching K number at least t+2. Indeed, if K contains a hub, it contains a nonempty proper hub family and at least three core channels cross that hub cut, each contributing a distinct R cut edge. Then the touching count is at least ceil((2t+3)/2). If K contains no hub, its midpoints are independent, so at least 2t slots touch K, and t≥2 when J≥1. Reverse reserve for Pred(B) requires at least t+3r/2 slots. Combining,
```text
3h/4 + (−t) + 3(u−beta)/4 − 3/8 + (3r/2) ≥ 0,
t + 3r/2 ≤ |P|−(t+2),
12t ≤ 9h+4J+7u−3beta−10.
```
The first line is just the bound on r written with all terms on the left. The final line uses integer rounding (the raw subtraction is 19/2). Substitute the exact width slack sigma to obtain the particularly simple obstruction
```text
2d ≥ 10+3beta−u+6sigma.
```
As beta≥ceil(u/2), this rules out d≤4, and d=5 when u>0 (or sigma>0), provided J≥1 as used above. The case J=0 is not part of the theorem.

The proof adapts the [joint cut-pair reserve](SEPARATOR-JOINT-SERIES-RESERVE.md): a richly marked branch vertex gives a return avoiding any given first channel. It uses no claim that general tough graphs have cubic cores, no numerical assumptions on h, and no assumption of equal original slot eligibility. For classical edge-pair structure see [Pritchard and Thurimella](https://arxiv.org/abs/cs/0702113). The recent [asymptotic cycle theorem](https://arxiv.org/abs/2609.30165) does not prove exact unrestricted Hamiltonicity.

The supporting `check_cubic_core.js` replays 213,357 arithmetic profiles and checks 60,960 distinct-channel deletion pairs in 68 cubic core examples, including the non-simple three-edge core on two vertices without parallel protected edges after subdivision.
