# Return exclusion at arbitrary depth on a saturated arm

Erdős–Gyárfás conjecture, structural research checkpoint. This extends the earlier [first-layer](SHORT-EAR-BLOCK-SEPARATION.md) and [second-layer](SECOND-LAYER-SHORT-EAR-SEPARATION.md) tests beyond fixed radii. It does not resolve Erdős–Gyárfás. Written self-audit, no independent review, Lean verification or priority claim.

## Statement and conventions

In a simple cubic bipartite graph G without cycles of power-of-two length, fix a minimum conformal odd subdivision H of K₃,₃, and a perfect matching M of its exterior. On one arm take a consecutive gap-two run of m short same-arm ears. Each of them uses a single edge of M. Choose the direction of numbering so the earlier endpoint of each ear has the right color, and number the ears 0,…,m−1. Their blocks are pairwise disjoint by the [minimum-core splice lemma](NEAR-SATURATED-ARM-DEFECT-INTERVALS.md). A whole saturated arm is one such run, but that is not required. Direct every exterior nonmatching edge from its left endpoint's block to the right endpoint's block.

Consider a directed excursion of r≥1 arcs from short-ear block i to short-ear block j, with all intermediate matching blocks distinct and outside the run. Its endpoints may agree, in which case the excursion returns to its starting block and has no other repeated block. Suppose m≥3r+6. Then:
- If r is even, no such excursion exists.
- If r is odd, only j=i or j=i−1 can survive this test. The predecessor case j=i−1 is also impossible when r+1 is a power of two.

The even-depth exclusion is the useful conclusion; the two remaining odd cases are not asserted realizable. The proof works more locally: for separated distinct indices, m≥r+2|j−i| suffices. These are armwise restrictions, not an upper bound for the graph or a proof that a suitable run always exists.

## Ladder calculation

Place the run into a weighted ladder of m faces. Its columns 0,…,m are the two consecutive positions starting at the first start and then every two positions. Denote the earlier (right-colored) vertex of a column by coordinate 0, the later (left-colored) vertex by coordinate 1. A rung joins the two at unit length. Face x contains a length-three rail from coordinate 0 of column x to coordinate 1 of column x+1 (through L_x then R_x of the matching block), and a unit rail from coordinate 1 of x to coordinate 0 of x+1 (an old arm edge). Thus the two rails together have length four per face. The weighted rails stand for genuinely internally disjoint paths. This is a chain of hexagons joined along rungs; neither end tail of the original arm is needed.

An exterior detour of r arcs gives a physical path of length 2r−1 from L_i to R_j with no other vertex in this ladder. It includes the r−1 intermediate matching edges. When i≠j, adding the two endpoint matching edges and their boundary attachments gives an alternating a_i–b_j path of length 2r+3; its internal vertices are whole matching pairs. The old-arm segment has length |2(j−i)−3|, so minimum-core replacement gives |2(j−i)−3|≤2r+3. In particular |j−i|≤r+3. The alternating path would replace an odd segment, whose omitted interior has an immediate matching; thus this use of minimality has the same conformality justification as the previous short-ear comparisons.

Let δ=|j−i| and h=max(min(i,j), m−1−max(i,j)), the number of faces available on the larger outside side. The next paragraph builds ladder paths of every odd length from 2δ+3 through 2δ+5+4h if i<j or if δ≥2. The exception is the immediately preceding block j=i−1. In that case there is a length-three ladder path, plus ladder paths of lengths 5+4q for 0≤q≤h. The statement only concerns built paths, not equality with the ladder's full path spectrum.

## Explicit paths

Use the left outside side first. A cap excursion of q faces at the lower indexed column enters one coordinate, walks along one track for q faces, crosses the rung there, and returns on the other track. It connects the two coordinates in length 4q+1. It is simple and uses no other rung. For q=0 it is just the rung. Reflection swaps block vertices L and R and reverses the order of the blocks. Reversing the resulting path interchanges its endpoint roles again, so the two orientation cases below are unchanged with a right outside cap. This permits every q between zero and the larger outside depth h.

In the forward case i<j, travel from L_i backward one edge to coordinate 0 of column i. Take the cap there, then the unit rail to coordinate 0 of column i+1. This costs 4q+3 and arrives at the left end of n=δ−1 full intervening faces. Starting at coordinate 1 costs one more (one rung). The end R_j costs two from coordinate 0 of column j via its own long rail, and three from coordinate 1 either by the rung (when unused) or via the short rail of face j, the next rung and one edge back along the long rail.

For n≥1, start the intervening faces at coordinate 1, take all unit rails and the one rung between each two such rails, and finish from coordinate 0. The total is 4q+2n+5. For a total two longer, change only the final rail to a long rail: omit the preceding rung (or the initial optional rung when n=1), add two rail edges, and pay one extra edge at the final column. When n=0, take the initial cap into coordinate 0 and finish directly for length 4q+5; or use the optional rung to coordinate 1 and finish via the short rail of face j and the next rung for length 4q+7. This avoids returning along the initial optional rung.

In the reverse case i>j read the ladder path from R_j to L_i. Reach coordinate 0 of column j in two edges through L_j, take the cap at j, then the unit rail to coordinate 0 of column j+1, costing 4q+4. The optional rung costs one. At the final column i, coordinate 0 gives L_i in one edge; coordinate 1 costs two by the rung. For n≥1, taking all unit rails again gives 4q+2n+5, and changing the last rail (with the same rung accounting) gives two additional edges. For n=0, directly finish from coordinate 0 for length 4q+5. A separate length-three path crosses just the rung of column i between the two long-rail vertices, using one edge at each end. In all variants, each intermediate column is visited only once apart from an explicitly traversed rung; the cap uses columns outside the intervening range, and all rail interiors are disjoint. Hence each path is simple.

For i=j, the matching edge supplies ladder length one. The boundary of any run of z consecutive faces that contains face i is a simple cycle of length 4z+2: it consists of the two outside rungs and the two tracks, which traverse each face once in total length four. It contains the matching edge L_iR_i. Deleting that edge gives length 4z+1. Such a subrun exists for every z=1,…,m. Thus lengths 1+4z for 0≤z≤m are available.

## Hitting a power of two

Add the excursion length 2r−1 to the ladder paths. In the ordinary distinct case this yields every even length in [A,A+2+4h] for A=2r+2δ+2. If m≥r+2δ, then 2h≥m−1−δ≥r+δ−1. Therefore the upper endpoint is at least 2A−2, which contains the smallest power of two at least A. The original assumption m≥3r+6 suffices because δ≤r+3. The resulting closed cycle is simple: the excursion is internally disjoint from the ladder, with distinct original vertices for L_i and R_j even when the indices agree.

If i=j and r is even, the available cycle lengths 2r+4z include the next power of two, since the starting value is divisible by four and m≥3r+6. In the immediately preceding case with even r, the available lengths 2r+4+4q similarly reach the next power: 2h≥m−2≥r, so 4h≥2r, and the starting value is divisible by four. With odd r the predecessor still gives the cycle length 2r+2 from the three-edge path, excluding r+1 dyadic. This completes the stated exclusions.

## Attribution and gap

The argument uses the previous same-arm splicing and the textbook admissible-path idea of combining compatible length choices; see [Gao–Huo–Liu–Ma](https://par.nsf.gov/servlets/purl/10219091) and [Montgomery](https://ems.press/content/serial-article-files/52107) for the broader context. The result here is about a specified matching strip, not a general degree-three admissible-path theorem. [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594) is a current primary source for earlier structural and finite results on the full conjecture. The step still missing is forcing long short-ear runs or deriving a contradiction directly from the high-defect alternative. It also remains to turn these restrictions on individual directed excursions into a global obstruction in the exterior graph.

## Consequences for short directed cycles

Fix R≥1 and suppose m≥3R+6. A simple directed cycle of at most R arcs that meets this run can meet only one run block, and has odd length. Otherwise split it into the excursions between consecutive visited run vertices. These have distinct endpoints, and the main conclusion makes each visit move to its immediate predecessor, which cannot persist around a cycle. Similarly, a simple path of at most R arcs visits run blocks in decreasing consecutive index order. Between distinct consecutive run blocks within this path there are at least five arcs: even lengths are forbidden, and odd lengths one and three have r+1 dyadic. This does not assert disjointness of arbitrary forward and backward *walks*; loop erasure can change parity or the length under inspection.

## Replay

Run `python3 verify_saturated_strip_excursions.py` with assertions enabled. The replay constructed 43,593 actual ladder paths and 18,298 explicit dyadic closures over its finite test range, and also replays the separate small-pack second-layer case. It checks vertex distinctness and edge membership for the ladder, with distinct fresh vertices for each excursion fixture. The written cap argument, not the finite range, gives arbitrary r.
