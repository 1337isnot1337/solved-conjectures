# Full protection of the terminal quotient

Scope: balanced complete-interface slot assignments with positive integer reserve t and q≤2t+1 labels. This is a proved obstruction on a minimum-component support, not a proof of Chvátal's toughness conjecture. Written self-audit, no independent review or priority claim. It uses the distinct-slot protected-forest switching lemma in [Protected forests](SEPARATOR-PROTECTED-FOREST-SWITCH.md) and the classical two-tree bricks of [Jackson and Jordán](https://doi.org/10.1016/j.disc.2008.09.034).

## Result

For every choice of one protected spanning tree per old support quotient, the protected digraph of a disconnected minimum-component support has a unique terminal strongly connected component. Let C be its old support component, b the number of bricks in all old components, k the number of old components, and g_C the cycle rank of the connected quotient of C (number of edges minus number of bricks plus one). Then
```text
b - k + g_C  ≥  2t + 2.
```
In particular the terminal host has cycle rank at least three, even at the maximum allowed q. This excludes every unicyclic or bicyclic quotient as a host, regardless of its length or order. The theorem does not assert that every old component is a possible host. The key step rules out equality at the preliminary bound 2t+1 by allowing two nonseparating departures.

## Two opposite reserve counts

Use the protected digraph with physical slots P excluded as departure witnesses. For a set U of bricks, write d_P(U) for the sum of protected endpoint incidences at them and inc_P(U) for the number of protected slots incident with at least one of them. Support cut edges and eligibility count distinct physical slots.

- If U is a proper nonempty successor-closed set (all its arcs stay in U), every support slot crossing its cut belongs to P. All unprotected slots internally assigned to U are confined to it. With L its label set, their count is p(L) minus half the support cut minus protected slots wholly in U, i.e. p(L)−d_P(U)/2. Complement reserve gives d_P(U)≥2t.
- If W is a proper nonempty predecessor-closed set (any brick with an arc into W is already in W), an unprotected slot eligible for a label in W must have both chosen endpoints in W. The number of unprotected, wholly assigned slots is p(W)−d_P(W)/2−r/2, where p(W) is the demand of its label set and r counts unprotected slots crossing its support cut. In particular at most p(W)−d_P(W)/2 visible slots are unprotected. Reserve for W shows that at least t+d_P(W)/2 protected slots have eligible labels in W. This bound need not be integral as written; the actual count is integral.

Initially let F be one quotient spanning tree per old component, so |F|=b−k≤2t−1. Every terminal SCC in a disconnected minimum-component support is contained within one old component, since a mixed SCC gives a protected switch. It is therefore proper. Each such terminal uses at least 2t protected incidences by the first count, and their sets are disjoint, giving uniqueness. Denote its host by C. Its tree has at least t edges, so C has at least t+1 bricks. The equality-shore bound q≤2t+1 and k≥2 imply that the total number of protected slots outside C is at most t−1.

Now enlarge protection to P by keeping **every** cross slot in the quotient of C, leaving the other components' protected trees unchanged. Every new terminal lies in C: mixed SCCs again give a repair, and a terminal wholly in any other old component would already be terminal before, since its outgoing arcs are unchanged. Choose any exterior brick z, and choose one terminal K reachable from z in this more protected digraph. Write W for all bricks that can reach z. The terminal property and z exterior give K disjoint from W. If a protected slot incident with K is visible to W, it is in C and can be released alone: the connected even quotient has no bridge. Its arc leads from K into W, thence to z, which can still reach K via the original protected digraph. This yields a mixed SCC with protected spanning trees intact, a contradiction.

Consequently all protected slots visible to W are **not** incident with K. The second reserve count gives
```text
|P| - inc_P(K) ≥ t + d_P(W)/2.
```
If K is all of C the left side is at most t−1 (only other protected trees), impossible. Thus K is proper in C, and its quotient cut size c is positive even, since C is connected and even. All its quotient edges are protected and
```text
inc_P(K) = (d_P(K) + c)/2 ≥ t + 1.
```
This already gives |P|≥2t+1.

## Excluding equality by two independent releases

Assume |P|=2t+1. The inequalities give d_P(W)=0, d_P(K)=2t, c=2 and inc_P(K)=t+1. This applies for every exterior z, so every exterior brick has protected degree zero and every exterior quotient is a singleton. Thus P is precisely the edge set of the quotient of C. Let O be the complement of K within C. Since the cut has two edges and each connected side fragment needs at least two cut edges by evenness, the subgraphs on K and on O are connected. They have t−1 and t edges, respectively. The predecessor count for W requires t visible protected slots; there are exactly t slots not incident with K. Hence **every** quotient edge with both endpoints in O is eligible for a label in W. All W bricks are exterior, as d_P(W)=0 and the quotient of C is nontrivial connected.

We will release two protected slots e and f, not a whole cut. In an even connected multigraph, the deletion of two distinct edges can disconnect it only if they form a two-edge cut. A cycle containing exactly one of them rules out that cut, since each cycle meets any cut in an even number of edges.

**If the subgraph on K has a cycle**, choose f on a cycle inside K. Let W_O be all bricks that can reach some brick of O in the fully protected digraph. K is terminal, so W_O is proper and does not meet K. It contains O and has d_P(W_O) at least d_P(O)=2t+2. The predecessor reserve implies that **every** protected slot is visible to W_O. Releasing f therefore lets a brick of K reach a brick of O. Upon reaching an O brick, choose any incident edge e wholly inside O (such an edge exists at every O vertex by connectivity and its positive edge count). On release that edge can reach W, then z, then K again. The chosen cycle through f lies wholly in K and avoids e. Thus P minus the two slots retains a spanning tree of C and creates a mixed SCC, contradicting minimality.

**If the subgraph on O has a cycle**, let J be its vertex set and W_J all bricks that can reach J in the fully protected digraph. It is proper and disjoint from K. The positive degree of at least one brick in J gives d_P(W_J)>0. More than t protected slots are visible to W_J, and only t slots are not incident with K. Choose a visible slot f incident with K, release it and follow a path into J. There release an incident edge e of the selected cycle in O; this reaches W, then z, then K. The cycle through e avoids f. As above the residual protection allows a mixed switch.

There must be a cycle on at least one side. Otherwise the two connected sides are trees; with the two cut edges the whole quotient has as many edges as bricks, hence C alone has 2t+1 bricks. That is impossible with at least one exterior label and q≤2t+1. Thus equality is excluded, and |P|≥2t+2 as asserted. Since |P|=b−k+g_C, the claimed cycle-rank obstruction follows.

The remaining gap is the genuinely higher-cycle-rank terminal host. This result does not show that the arbitrary tough graph has a complete clique separator, nor that this restricted model is always routable.

## Restriction on a maximal terminal host

Suppose b−k≤2t−2. For any initial F and any single additionally forbidden f, there is still a unique terminal SCC S_f since the total protected degree is strictly less than 4t. It lies inside S. For a non-tree slot f in C, and an edge e in the old protected tree such that the basis exchange e→f is valid, a directed forbidden-slot move using e from S_f to a brick in a different old component is impossible at minimality: after the swap the entire more-restricted digraph is allowed, every brick reaches S_f, and the new move would give a mixed strongly connected component. In particular, choose F maximizing the size of its unique terminal S. For e in the quotient cut of S, no non-tree f with both endpoints outside S can cross the fundamental tree cut of e. Otherwise forbidding f leaves S intact as S_f (no removed arcs originate inside S); unblocking e adds a path to a new brick outside S, which can still return, strictly increasing the unique terminal SCC unless an actual repair already occurs. This implies the original protected tree on the complement of S spans each component of the quotient induced by that complement: otherwise a path there connecting different forest pieces has an f crossing the fundamental cut of some e in the cut of S. If S is proper in its old component, the protected subgraph on S must be disconnected: if it were connected, no f wholly inside S could cross the fundamental cut of any e in the cut of S, no non-tree f crossing S is allowed by closedness, and none wholly outside S can cross by maximality, contradicting that Q has no bridge. These are restrictions on forest selection, not a proof that the remaining cases are impossible.

## Finite replay

The [standalone replay](check_terminal_quotient.js) tests 15 whole-reserve figure-eight constructions (10 with the retained-side cycle, five with the exterior-side cycle), 203,874 proper reserve inequalities, and both safe two-edge release routes. Each of the 15 mixed cycles is checked for physical-slot uniqueness, endpoint eligibility, exact quotas and actual connection. This supplements the written proof and is not independent review.

## Complete-interface corollaries for small excess of labels

Under the same hypotheses, the support is connected for q≤min(2t+1,t+3). In fact, write b_out and k_out for the number of bricks and old components outside the terminal host C. The canonical quotient is simple and (2,3)-sparse (see [brick departures](SEPARATOR-BRICK-DEPARTURES.md)); a host has more than one brick. Hence
```text
|P| = |E(Q_C)| + b_out - k_out
    ≤ 2 b_C - 3 + b_out - k_out
    = 2b - b_out - k_out - 3
    ≤ 2q - 5.
```
For q≤t+3 this contradicts |P|≥2t+2.

**For t≥5, connectivity also holds for q≤t+4.** Suppose otherwise. The preceding inequalities give |P|∈{2t+2,2t+3}. If b_out+k_out≥4 they give |P|≤2t+1. If b_out+k_out=3, it must be b_out=2 and k_out=1, impossible because a connected simple even quotient cannot have two vertices. Thus the outside consists of one brick and P is exactly the host quotient's complete edge set. Write |P|=2t+s, s∈{2,3}; choose the exterior brick z and terminal K reached from it in the fully protected digraph, and again let W be the predecessor set of z, O the complement of K in C. Set
```text
|δ_Q(K)| = 2r with r≥1,
d_P(K) = 2(t+a) with a≥0,
h = s-a-r,
|E(Q[O])| = t+h.
```
As in the main argument no slot incident to K can be visible to W. The predecessor bound ensures that at least t edges in Q[O] are visible to W, so h≥0 and at most h≤2 edges of Q[O] are invisible to W. Call a brick A-good if it lies in O and is incident with a W-visible edge of Q[O], and let A be all such bricks, B=O−A. A is nonempty. All edges within B or between A and B are among the at most h invisible edges. Since the proper cut of A has at least two edges,
```text
d_P(B)/2
 = |E(B)| + |E(A,B)|/2 + |E(K,B)|/2
 ≤ h + r - (|E(A,B)| + |E(K,A)|)/2
 ≤ h+r-1.
```
Also d_P(O)/2=t+h+r, so d_P(A)/2≥t+1. At least 2t+1 protected slots are visible to predecessors of A; no more than two protected slots can be hidden from that predecessor set.

If Q[K] has a cycle (length at least three by simplicity), some edge f on it sees a predecessor of A. Release f and reach A. At the reached brick use a W-visible edge e of Q[O] as the second release and return via z to K. The cycle containing f stays in K and avoids e, so release is safe as before.

If Q[K] is acyclic, Q[O] contains a cycle. Otherwise both sides are forests with at least two components combined, so b_C≥|P|−2r+2≥2t−s+2≥2t−1>t+3, contrary to b_C≤q−1. We claim that Q[O] has some cycle with at least two W-visible edges. If h≤1, any cycle works. If h=2, then s=3, a=0 and r=1, the cut has size two, both sides are connected, and Q[K] is a tree. In this case the host cycle rank is at least t+1 since b_C≤t+3, and the cycle rank of Q[O] is one less, so there are at least two distinct cycles. A cycle with at most one W-visible edge must be a triangle containing both invisible edges. A simple graph has at most one triangle containing two given distinct edges. Therefore some cycle has at least two W-visible edges.

Let J be the endpoints of the W-visible edges of that cycle. Then |J|≥3; each brick of the connected even quotient has degree at least two. Thus d_P(J)/2≥3, and at least t+3 protected slots are visible to predecessors of J. Only t+h≤t+2 protected slots are not incident with K. Choose a visible slot f incident to K and release it to reach J. There use an incident W-visible edge e of the selected cycle to reach W and close the mixed walk via z. The cycle containing e stays in O and avoids f, so the two-edge release keeps a spanning tree. The protected-forest switch gives the contradiction.

This proves connected realizability in a larger range of the complete-interface model. It still does not resolve the model at the full equality-shore width q≤2t+1 for general t, much less the original graph conjecture.

Supplemental direct replay covers six further near-budget constructions and 107,508 proper reserve inequalities. This exercises both the four-cut/retained-side-cycle release and the two-cut case in which both invisible edges lie on one triangle, so a second exterior cycle supplies the route. The replay tests the release mechanism, not the finite exhaustion of the small-width assumptions.

## Removing the small-reserve exception

The preceding proof at q≤min(2t+1,t+4) in fact works for every positive integer t. For t≤2 this follows from the already-proved width t+3 range (and q≤2t+1). For t=3 or 4, the same near-budget proof applies unless both Q[K] and Q[O] are forests. We give the structural check of that last case.

If their total number of components is j, then b_C=2t+s−2r+j, with j≥2 and b_C≤t+3. Also 1≤r≤s≤3. For t=4 these bounds force s=r=3, j=2, with K a tree on two bricks and O a tree on five. For t=3 and s=2 they force r=2, j=2, with K a tree on two bricks and O a tree on four. For t=3 and s=3 they force r=3, j≤3, and K edgeless (r=s forces a=h=0 and |E(K)|=t−r+a). It cannot be one brick, since it has six incident cut edges but the simple quotient has at most six bricks. As O has three edges in a forest and b_C≤6, K consists of two bricks and O is a tree on four. In all three possibilities h=0, all O-edges are visible to W, and every O brick belongs to A. The predecessor reserve for O gives t+d_P(O)/2=2t+s, so every protected slot is visible to predecessors of O. It suffices to choose an edge f incident with K that can safely be released together with *any* edge e wholly in O; release f to reach O, then whichever W-visible edge e is incident to the reached brick to return through z.

- If t=4 and s=3, the two K bricks have six cut neighbors counting incidences in a five-brick O. They share an O neighbor. Their edge f lies on a triangle avoiding every O-edge.
- If t=3 and s=3, the two nonadjacent K bricks have degrees two and four by evenness and simplicity, so the degree-four one sees all four O bricks. A four-cycle using both neighbors of the degree-two brick and the two K bricks contains an edge f and avoids all O-edges.
- If t=3 and s=2, the two adjacent K bricks have cut degrees one and three. If their cut neighborhoods overlap, their own edge f lies on a triangle avoiding all O-edges. If they do not overlap, every O vertex has one cut neighbor; evenness makes every degree in the four-vertex O tree odd, so it is a star. Let u be the unique cut neighbor of the low-cut-degree K brick and y the other K brick. If u is the star center, choose the edge f between the K bricks: cycling through u and a leaf joined to y gives a cycle through f, and choosing another leaf avoids any specified O-edge e. If u is a leaf, choose as f the edge from y to the star center. The two other leaves each give a triangle through f, and for any O-edge at least one such triangle avoids it.

For each desired e a cycle through f avoids e, so the two slots cannot form a cut. The same mixed-SCC argument therefore gives the contradiction. This removes the t≥5 qualifier on this complete-interface width bound, without asserting the unrestricted conjecture.

Direct check: 984 even quotient templates across the three forest-side structures, with 3,832 safe paired deletions. This tests the explicit edge choices, not an assumption of complete enumeration of the conjecture.
