# A rounded lower bound for planar path-pairability

[Problem 16 of Girão, Mészáros, Popielarz and Snyder](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p18/pdf/#page=13) asks for the exact smallest possible maximum degree at every sufficiently large even order. This note improves the lower bound. The definition and earlier construction are in the [overview](README.md).

**Theorem.** Every sufficiently large path-pairable simple planar graph of even order $n$ satisfies
```math
\Delta(G)\ge 2\lceil n/5\rceil-1 .
```
In fact, consider any sequence of these graphs with orders tending to infinity and maximum degree $2n/5+o(n)$. There are five hubs. All but $O(1)$ other vertices have two neighbours among the hubs. The pairs of hubs occurring as these neighbourhoods are exactly the nine edges of a triangular bipyramid. Every one of the nine occurs at least $(1/45-o(1))n$ times and at most $(13/90+o(1))n$ times. At each of the three vertices of its triangle, the numbers on the two edges to the apices differ by $O(1)$.

## 1. Strips and a cut on the hubs

Use the [five-hub theorem, especially Sections 3 and 6](LOWER.md) with $c=9/20$. We work on a subsequence and pass to further subsequences as necessary. Call a nonhub good if it has exactly two hub neighbours and call that pair its type. The other nonhubs are bad. Their number is bounded. The type graph on the hubs is planar, by keeping one path of length two per type. Each hub meets $(2/5+o(1))n$ good vertices, since the five counts sum to $2n-O(1)$ and each is bounded above by the maximum degree.

Pass to limits of the type counts divided by $n$, called masses. The positive types have minimum degree at least three on the five hubs by [Section 4](LOWER.md), so their graph is connected. We use a simple consequence of the face count in [Section 6](LOWER.md). By deleting $O(1)$ edges, we may leave just the hub incidences of good vertices and a bounded number of strips of good vertices. A strip consists of vertices of a single type in linear order with possible additional edges only between consecutive vertices.

Indeed, keep the good vertices and their hub incidences in the embedding. Each quadrilateral face without a bad vertex allows only an edge between its two good vertices or a hub edge. The links across these faces form chains as in that section. The other faces have bounded total boundary length, since there are boundedly many bad vertices and the sum of the face lengths minus four per face is twelve. Only boundedly many other edges can occur, by simplicity. Discard the bad vertices and the hub edges as well. The ends of a chain touch a nonquadrilateral face or a face containing a bad vertex. A cyclic chain would use the entire rotation at both its hubs, violating connectedness as in Section 6. Hence there are boundedly many chains. One may split any bounded number of strips at a bounded number of positions for another bounded deletion cost.

Fix a type of positive mass $m$ and put its two hubs on the left, the other three on the right. The masses of the types entirely on the left, entirely on the right, and crossing are respectively
```math
m,\qquad 1/5+m,\qquad 4/5-2m.
```
The cut inequality of [Section 3](LOWER.md) gives $m\le 3/20$. We strengthen it to $13/90$.

Pair every good vertex of a left type with a different good vertex of a right type. Pair the remaining right-type vertices to an equal number of crossing vertices, called pinned. Take these consecutively in a concatenation of the crossing strips. After splitting strips, the other crossing vertices occupy separate free strips, of total size
```math
f=(3/5-2m)n+o(n).
```
In every free strip take consecutive blocks of fourteen vertices. On each full block with positions numbered from zero use the pairs
```math
(0,4),\quad(1,5),\quad (2,9),\quad (3,11),\quad (6,10),\quad (7,12),\quad (8,13).
```
Pair the bounded number of leftover vertices, including hubs, arbitrarily.

Take a routing and discard the leftover pairs and every path using a deleted edge. This costs $O(1)$ paths. In particular all but $O(1)$ full blocks have all their pairs still present. For counting purposes identify all hubs and internal strips on the left as one side, and likewise on the right. A traversal of a free strip enters from a hub and leaves at a hub, with no intermediate hub. It can consist of the two hub edges of one vertex. Let $T$ count such traversals between opposite sides, and $W$ those returning to the same side.

For a surviving pair in a full block, its path either stays in that strip without reaching a hub, or it has a first and last hub. Call the first kind direct and let $K$ count them. In the second kind give the two positions the sides of the first and last hub, respectively. Let $X$ count pairs with different sides.

We claim
```math
T\ge mn+X-o(n).
```
Indeed, consider the left-to-right pairs, the pinned-to-right pairs, and the $X$ paths between different terminal sides. Each needs an opposite-side traversal of a free strip or an edge from a pinned strip to a right hub. For the last group, consider the path between its first and last hub. The number of those pinned edges is just the number of pinned vertices, cancelling the pinned-to-right count up to bounded losses. This proves the claim.

Write $U$ for the number of unused hub edges on free strips after discarding paths. The surviving free endpoints outside direct pairs use one hub edge each on the way to their first hub. All remaining used free hub edges occur in traversals. Broken blocks affect only boundedly many endpoints. Hence
```math
2f=f-2K+2T+2W+U+O(1).
```

## 2. The fourteen positions

We show
```math
U+2W+2X-2K\ge f/14-O(1).
```
Count unused hub edges by their free position. Also count the two hub edges of every same-side traversal at their positions, and charge a pair with different terminal sides to its block.

A direct path runs along the strip for at least four edges. Each of its at least three internal vertices already uses two strip edges. Since every vertex in an intact block is a terminal, its degree in the used edge set is odd. Thus at least one of its two hub edges is unused. These internal vertices are distinct over direct paths by edge disjointness. A block with $k\ge1$ direct pairs therefore contributes at least $3k-2k\ge1$ after subtraction.

Suppose an intact block with no direct pairs contributes zero. Each vertex there uses both hub edges and hence exactly one strip edge by oddness. The used strip edges touching the block match either the consecutive pairs starting at 0, or the consecutive pairs starting at 1 with both ends matched outside.

Two positions matched within the block have opposite terminal sides. To see this, consider the two vertices and their one used strip edge. Their two terminal segments leave through two of the four hub edges. The other two hub edges form a traversal, necessarily between opposite sides. Thus the terminal sides are opposite too. This argument permits the terminal at one position to leave through the other position.

Demand pairs have equal sides because the block contributes zero. In the first matching the five matched pairs
```math
(2,3),\ (11,10),\ (6,7),\ (12,13),\ (8,9)
```
occur cyclically with the second position of each paired by demand to the first of the next. This is an odd number of reversals. In the second matching the three matched pairs $(1,2),(9,10),(6,5)$ give the same contradiction. This proves the inequality, allowing bounded losses for broken blocks and strip ends.

Combining the inequalities gives
```math
2m\le (13/14)(3/5-2m),\qquad m\le13/90 .
```

## 3. All nine types and disjoint partners

Choose a missing pair $AB$ of the planar type graph. Write $1,2,3$ for the remaining hubs. Both $A,B$ are adjacent in the positive type graph to all three. Let $a_i,b_i$ be the masses of $A_i=Ai,B_i=Bi$, and $r_i$ the mass on $R_i$, the edge of the triangle opposite $i$. Then
```math
\sum_i a_i=\sum_i b_i=2/5,\qquad
\sum_i r_i=1/5,\qquad
a_i+b_i=1/5+r_i .
```
Each spoke mass is at least $2/5-2(13/90)=1/9$. The last identity gives $r_i\le4/45$, so also $r_i\ge1/45$. All nine masses are positive.

We will need to pair vertices of these types with disjoint partners, even after changing the counts by $o(n)$. We prove the following more precise fact. Given integral counts tending to these proportions and having even total, one can pair all their elements with disjoint types for all sufficiently large orders. One may also require that all of a specified type $R_i$ go to $A_i$, or all to $B_i$.

First assign the $R_i$ elements to elements of $A_i,B_i$. If the totals in the three families are $a,b,r$, the number assigned to the first family must be $(a-b+r)/2$, an integer of size $(1/10+o(1))n$. Each individual triangle count is strictly below this and below the analogous second-family requirement for large $n$, since $4/45<1/10$. Both spoke counts at any index exceed the corresponding triangle count. Thus one can fill the two quotas even with the indicated prescription.

The remaining $A$ and $B$ families have equal size $(3/10+o(1))n$. At each index the sum of the two remaining counts is $(1/5+o(1))n$. Pair across families with unequal indices by Hall's theorem. A set of one index has enough neighbours by this last comparison, and any set containing two indices sees the entire other family.

## 4. Balance in consecutive groups

This section proves the stated bounded difference of the two spoke counts. Use the preceding construction with every $R_i$ at a fixed index $i$ assigned to $A_i$. Pair all good vertices this way, setting aside one if necessary. Pair the bounded remainder of the graph arbitrarily. Within each type arrange the vertices assigned to any one partner type consecutively in a concatenation of its strips.

Split the strips at the group boundaries. Discard paths of the exceptional pairs or using any deleted edge, losing $O(1)$ paths. Every surviving path uses at least four hub incidences because the terminal types are disjoint. There are $n/2-O(1)$ such paths, and at most $2n$ available incidences. Hence all but $O(1)$ of these paths visit exactly two hubs. Discard those with more. All but $O(1)$ available hub incidences are still used.

In a group of $z$ vertices, $z+O(1)$ terminal segments and $z/2+O(1)$ hub-to-hub traversals use its $2z$ hub edges. Each traversal uses one edge to each of the two hubs, since paths may be taken simple. It follows that $z/2+O(1)$ terminal segments attach at each hub. This holds separately for the groups with different partner types.

Every $B_i$ vertex under consideration has a partner of type $A_j$ with $j\ne i$. By the group balance, half of those partners up to bounded error first reach $A$. Their transfer must go from $A$ to $i$, since there is no transfer between $A$ and $B$. The number of available transfers through $A_i$ is half its count up to bounded error. Consequently the $B_i$ count is at most the $A_i$ count plus $O(1)$. Reversing the prescription gives the other inequality. In particular $a_i=b_i$.

## 5. Counting incidences without an additive loss

We now work in the original graph without deleting any edges. In its plane embedding choose one two-edge path of each of the nine types. These paths subdivide a maximal planar graph on five vertices. Its faces have hub triples $Aij$ and $Bij$ for $1\le i\lt j\le3$. Indeed $A$ and $B$ must be on opposite sides of the triangle. The two hubs outside each face form another positive type.

For each type all two-edge paths through good vertices of this type form a strip of parallel arcs. More precisely, the additional arcs lie in the two faces incident to the chosen edge, since both endpoints must lie on the face boundary. Consecutive parallel arcs bound regions containing no other hub. They can contain bad vertices, but no good vertex of any other type. In each original triangular face these parallel arcs just cut off successive two-sided regions along each of its three sides. The remaining central region meets only the three hubs of that face.

At each of the eighteen strip ends take a guard of twelve consecutive good vertices near the end. Choose it so that the regions between successive guard vertices, and one more region immediately before and after the guard, contain no bad vertices. This is possible within bounded distance of the end because there are boundedly many bad vertices and linearly many arcs per strip. The two guards in a strip are disjoint and far apart. Every guard vertex has only its two hub neighbours and possibly its two neighbours along the strip. Include the bounded portions outside the guards, and the guards themselves, in their incident triangular face regions. What remains between the guards in each strip is called its middle. It can include bad vertices, but meets only its two hubs. The cuts separating these regions from one another away from the hubs pass between consecutive good vertices in empty two-sided regions.

Assign to every vertex of a face region, apart from the hubs, its three face hubs as possible first hubs. Assign to every vertex of a middle its two support hubs. Assign to each hub just itself. Pair each nonhub in a face region to a distinct middle vertex of the complementary type. Pair the five hubs to further distinct middle vertices of types avoiding them. Only boundedly many partners have been prescribed. Pair the remaining middle vertices by Section 3. Thus every demand joins disjoint assigned sets.

A path visiting fewer than two hubs must traverse an entire guard along strip edges. Indeed, without such a traversal, the first hub reached from a middle is one of its two hubs. The first hub reached from a face region belongs to its triple, even if the path starts in a guard, goes into the middle and reaches a hub there. It could only reach the far face by crossing the far guard. A path visiting just one hub would therefore have that hub in both assigned sets. A path with no hub would have to leave the strip of a middle endpoint by crossing a guard, since its partner is in a different middle or in a face not incident to that strip.

Let $s$ be the number of paths visiting fewer than two hubs. Each uses a distinct guard by edge disjointness. At the ten internal vertices of each chosen guard, both strip edges are used. Oddness of the used degree forces at least one unused hub edge per vertex. The sum of the five used hub degrees is therefore at most $5\Delta(G)-10s$.

On the other hand it is at least $2n-5-4s$. Each path visiting at least two hubs contributes at least four incidences less one per endpoint that is a hub. There are five such endpoints overall. If $s>0$ these bounds imply $5(\Delta(G)-1)\ge2n-5$. If $s=0$, each used hub degree is odd and the sum is at least $2n-5$. In both cases the largest odd integer at most $\Delta(G)$ is at least $(2n-5)/5$, giving the claimed bound.

The subsequence argument suffices. A sequence violating the lower bound would have maximum degree $2n/5+o(n)$ by the [earlier lower bound](LOWER.md). A subsequence as above is impossible. Likewise any failure of the structural conclusions would yield a subsequence on which a mass violates a stated limit, a type is missing, or the spoke imbalance is unbounded, each contradicted above.

## Scope and checks

The [finite check](exact-lower.py) tested the 256 assignments of sides to the seven pairs and a choice of matching parity in Section 2. It also enumerated 100 labelled mass vectors in units of one ninetieth in Section 3 and found integral pairings for all six prescriptions in each case. The argument for general orders uses neither enumeration.

The [restricted routing construction](exact-routing.md) works at the same leading constant for a narrower set of demands. The eventual exact answer for **all** pairings remains open in this work. See [issue 1655](https://github.com/1337isnot1337/solved-conjectures/issues/1655), the [source review](REVIEW.md) and the [updated search](https://github.com/1337isnot1337/solved-conjectures/issues/1655#issuecomment-7646795728). Cinna Davis directed the research. Codex developed and checked this proof on 12 December 2026. No independent review or Lean verification is claimed.
