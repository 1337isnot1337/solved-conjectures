# Packing length-eight detours in graphs of unbounded degree

12 December 2026 UTC · [Erdős #64](https://www.erdosproblems.com/64) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/296) · [Search record](ENDPOINT-ROTATIONS-AUDIT.md)

**Partial research, computer-assisted local lemma, author checks only.** This does not settle the conjecture. It addresses simultaneous use of overlapping routes at many pairs of terminals. Neither the supply of the routes nor a bound on the distances between their starting points follows here from minimum degree three.

## Theorem

All graphs are finite and simple. A dyadic cycle has length a power of two at least four. Suppose $G$ has no dyadic cycle, has a cycle of length $n$, and has no cycle of length $`n-2`$. Choose an $n$-cycle $C$ maximizing the score below.

A **mark** is a seven-edge arc $A$ of $C$ with ends $s,t$, together with two simple eight-edge $s,t$ paths satisfying three conditions.

* Each path meets $C$ only within $A$.
* At every internal step $i$ the two vertices at step $i$ differ. They may be the same vertex at different steps.
* In the union of the arc and the two paths, $s,t$ have distance seven. Shortcuts elsewhere in $G$ are allowed.

A **switch** consists of a nonempty subarc and a path with the same ends, one edge longer, with all its interior outside $C$. Suppose we have $m$ pairwise vertex-disjoint marked arcs, with no restriction on overlap of their witnessing paths. Let $k$ be the maximum number of different marks in which one can take switches whose two-option unions are pairwise vertex-disjoint. Then with an absolute implied constant,
```math
 \frac{m}{n}=O\left((k/n)^{1/8192}\right).
```
In particular a positive density of marks gives a positive density of simultaneous switches. No degree or graph-order bound enters the constants.

One sufficient condition for a mark is that the arc is geodesic in the ambient graph and its nonempty family of eight-edge terminal paths meeting $C$ only within $A$ has no fixed internal vertex at any fixed step. Indeed, delete cycle vertices outside the arc and use [the two-state distance graph](EXACT-NEAR-GEODESICS.md#two-vertices-suffice). Each path has exactly one horizontal step. Its step number at any vertex is the distance layer plus zero or one according as the horizontal step has not or has already been taken. Directed vertex Menger now gives the two required paths.

For a shortest even cycle above a dyadic $P$, breaking ties by our score, the gap of two holds even at $n=P+2$. By [eg14, Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/de79786e38a4e84f0980383ec0e5d875680abb57/research/erdos-gyarfas-conjecture/FRONTIER-GAPS.md), if the starts of the marks have ambient diameter $o(n)$ along a sequence, then $m=o(n)$. Indeed the selected switch ends are within seven steps of those starts, so $k=o(n)$ by that theorem. The packing assertion here is independent of that further result.

[Eg14, Theorem 4](https://github.com/1337isnot1337/solved-conjectures/blob/de79786e38a4e84f0980383ec0e5d875680abb57/research/erdos-gyarfas-conjecture/FRONTIER-GAPS.md#exact-paths-one-above-distance) uses the first- or last-neighbor clique for four-edge paths from our joint discussion. The proof projects paths of length two or four between shared vertices and optimizes induced edges. At length eight even a **pair** of shared vertices without a dyadic path between them defeats an arbitrary choice of cycle, as seen below. Here we also optimize short paths and lift one or two exceptional options around a projected cycle.

## Projection facts

Use [Liu and Montgomery, Theorem 1.1](https://arxiv.org/abs/2010.15802v2). At sufficiently large average degree $d$ the graph contains all even lengths in
```math
 [\log^8 L,L],\qquad L\ge d/(10\log^{10}d).
```
Consequently forbidding any fixed increasing infinite sequence of even cycle lengths with bounded ratios bounds the average degree by a constant depending only on the sequence. In particular any dyadic-free graph has linearly many edges.

Consider a simple graph on a vertex set $U$ of the host. For each projected edge fix two simple routes between its ends, of fixed lengths $a,b$, called primary and alternative. The following three sets of conditions each give $O(|U|)$ edges. Constants are uniform when the lengths are in a fixed finite range.

1. **One change.** Primary interiors are pairwise disjoint. There is an infinite increasing sequence of even $k$ of bounded ratios for which $`(k-1)a+b`$ is a power of two. Here both routes may meet $U$ internally, and there is no restriction on the alternative interiors.
2. **Two changes.** Orient the edges. From the tail $x$ to the head $r$, take length three primary and length four alternative. For each edge reserve both internal vertices of the primary and the first two internal vertices of the alternative. These reserved sets must be disjoint between edges. The last internal vertex $v$ of the alternative must be off the primary. For edges with the same tail these last vertices must be distinct. Elsewhere they may coincide.
3. **Many changes.** Lengths $a,b$ are distinct and their greatest common divisor is a power of two, allowing one. All interiors are off $U$ and the unions of interiors for different edges are disjoint.

For case 1, color $U$ red or blue independently and uniformly. Retain edges with both ends red and all vertices of $U$ internal to either route blue. A constant fraction survives in expectation. On the retained edges draw a conflict from an edge to another if the alternative interior of the first meets the primary interior of the second. At most $b-1$ outgoing conflicts are possible per edge, also in any subfamily. The undirected conflict graph has bounded degeneracy, so a constant fraction can be retained with no conflicts. A $k$-cycle there lifts simply with one alternative and otherwise primary routes. This proves the assertion. We use two instances.

* For $a=3$ and $b$ one of $5,7,11$, take $`k=(2^j+3-b)/3`$ for all large exponents of the appropriate parity.
* For $`a\ge2`$ and $`a+b=2^c`$ with $`b\ge1`$, take $`k=2+(2^j-2^c)/a`$. Write $`a=2^r u`$ with $u$ odd. Since $`r\lt c`$, take $j-c$ a positive multiple of the order of two modulo $u$, or any positive integer for $u=1$.

For case 2 independently color **all** host vertices with four colors. Keep edges for which the tail, head, last vertex $v$ and reserved set have respectively the four specified colors. The conditions within each edge are consistent, so again retain a constant fraction. The resulting projection is bipartite. In a cycle take alternatives on the two edges incident with a single tail and primary routes everywhere else. Their last vertices are distinct, the colors avoid conflicts with reserved interiors and endpoints, and all reserved sets used are disjoint. Thus a cycle of length $k$ lifts to a simple cycle of length $3k+2$. Take $`k=(2^j-2)/3`$ for odd $`j\ge5`$.

For case 3 take $`a\lt b`$. For large $j$ choose even $k$ in
```math
 2^j/b\le k\le 2^j/a,\qquad ka\equiv 2^j\pmod{b-a}.
```
This is possible since $`\gcd(2a,b-a)`$ is a power of two. Choose the solution nearest the midpoint, within a fixed additive error. These $k$ are eventually increasing with bounded ratios. A projected $k$-cycle would give a dyadic cycle by using the longer route on $`(2^j-ka)/(b-a)`$ edges.

## Choosing a cycle

For an $n$-cycle $C$, take a family $J$ of oriented three-edge paths between distinct members of $C$, at most one per unordered pair. Each has an alternative between its ends of one of the following types.

* A path of length five, seven or eleven, with no further restrictions. Reserve just the primary interior.
* A four-edge path subject to case 2 above, including the distinctness condition at each tail. Use its reserved set as defined there.

Require all reserved sets disjoint between different entries, even across types. There is no requirement that they avoid $C$. Define
```math
 W=V(C)\cup\bigcup_{R\in J}\{\text{vertices reserved for }R\},
 \qquad S=W\cup\{z:|N(z)\cap W|\ge2\}.
```
Maximize, jointly over $C,J$, the score
```math
 |J|+\sum_{v\in V(C)}|N(v)\cap S|.
```
It is $O(n)$. Cases 1 and 2 bound $|J|$ after splitting by alternative length. Each vertex of $S$ outside $W$ gives a two-edge link between a chosen pair in $W$. Parallel links give a square, and a dyadic cycle in the simple projection lifts by doubling. Thus $|S|=O(n)$ too. Now use the edge bound inside $S$.

Each unit of score has support on at most five members of $C$. Keep a path in $J$ with its alternative if both ends remain. Membership in $W$ thus has support of size at most two, and membership in $S$ at most four. A counted incidence uses also its first vertex on $C$. Over the disjoint marks the sum of the numbers of units whose fixed supports touch the respective marks is $O(n)$.

## Local lemma with a finite check

Let $F$ be the union of the three paths at one mark, including the arc. Let $U$ be a set of vertices of $F$ outside the arc meeting **every** eight-edge terminal path within $F$. Call a path clean if its interior avoids $U$. Then at least one of the following holds in $F$.

* **Geodesic replacement.** A member $x$ of $U$ on a seven-edge terminal path can be joined to an arc vertex $r$ by a clean path of length one or two, or by a clean path of length three with an alternative of length five, seven or eleven.
* **Complementary lengths.** Two different members of $U$ have connecting paths of lengths $a,b$ where $`a\ge2`$, $a+b$ is dyadic and the first path is clean. The alternative may meet $U$ internally.
* **Lengths three and four.** A member $x$ of $U$ on a seven-edge terminal path has clean paths of lengths three and four to the same arc vertex $r$, with the last internal vertex of the four-edge path off the three-edge path.
* **Shortening.** There are distinct $x,y$ in $U$, disjoint clean paths from $x$ to $s$ and $y$ to $t$ of total length six, and two clean $x,y$ paths of distinct lengths at least two whose greatest common divisor is a power of two, allowing one.

**Exhaustion.** In distance layers from $s$ in $F$ each of the two eight-edge paths has one horizontal step, or jump, with all other steps increasing the layer by one. They have a physical internal contact since otherwise there is a 16-cycle. Every such contact has step numbers differing by one. Each contact puts one path after its jump and one before, so the contact layer is between the two jump layers in that order. If both signs occur, the two jumps have the same layer and traverse the same edge in opposite directions. Indeed the only vertices of either path at that layer are the two endpoints of its jump.

Number the first path 0 through 8. Interchange the paths initially if necessary so that in the single-sign case the second path at step $i$ contacts vertex $i+1$ for a nonempty subset of $`i\in\{1,\ldots,6\}`$. In the other case the second path exchanges vertices $j$ and $j+1$ for one of six choices. All other internal vertices are new. This gives 63 plus six initial patterns.

[The checker](check_shared_detours.py) lists all these pairs and adds the arc. At step $i$ on the arc one may use a fresh vertex or any old vertex whose distances in the pair from $s,t$ are at least $i,7-i$ respectively. A shorter distance would contradict distance seven in the union. Reject repeats, terminal distances below seven and dyadic cycles, listing cycles by their least vertex and the two incident edges. No other host information is needed.

For geodesic replacement the checker first excludes possible hub vertices within two steps of an arc contact along a seven-edge path, and those three steps away with an indicated odd alternative. If the three-step portion meets another hub internally, that hub already gives the first exclusion at distance one or two. Thus this test does not require knowing $U$ yet. For the remaining pool check every nonempty subset hitting all eight-edge terminal paths. Test the last three alternatives in order by listing simple paths and checking their actual vertex sets. The last test checks disjointness including endpoints.

Run `python3 check_shared_detours.py` in this package. The output has 38 admissible initial pairs and 2,743 arc placements. After the geodesic exclusions, the hitting subsets split into 17,436 with complementary lengths, 60 more with the three-and-four option, and the last 16 with shortening. The code fails on any uncovered case. A separate C++20 search using incremental edge addition and path masks gave the same 2,743 placements and the same 76 cases after the complementary test. Both implementations are by the same author.

## Using many marks

Suppose $H$ is off $C$, of size $h$, and we have a subfamily of marks with their witnesses $F$ disjoint outside $H$. Suppose every eight-edge route in each $F$ meets $H$. Apply the local lemma with $`U=H\cap V(F)`$. We claim the subfamily has size
```math
 O\left(h+\sqrt{nh}\right).
```

For complementary lengths, split by the fixed lengths $a,b$. No unordered pair can repeat at different marks. The first option at one and the second at another would form a simple dyadic cycle, since the first is clean. Case 1 of the projection facts on $H$ gives $O(h)$ marks.

For shortening, the ordered pair $x,y$ cannot repeat. In two such marks delete the two seven-edge arcs. Join their starts through the common $x$, and their ends through the common $y$, using the disjoint arms from the lemma. These paths are disjoint from each other by cleanliness and disjointness outside $H$. They meet $C$ only in the removed arcs and their ends. The two remaining segments run from each end to the other start, so the result is **one** simple cycle. Its length is $n-14+12=n-2$, impossible. Thus each unordered pair occurs at most twice. Split by the two available clean link lengths and use case 3 of the projection facts to get $O(h)$ marks. All path lengths within a witness are bounded.

For the geodesic and the three-and-four alternatives, group the marks by the chosen $x$, writing $r_x$ for group sizes. Replace the arc at one such mark by its indicated geodesic. This gives an $n$-cycle containing $x$. Keep all entries of $J$ whose ends remain. The possible loss is bounded by the number of original score units whose supports touch the mark. Use $W'$ for the new cycle together with the retained reserved sets, and form $S'$ as before.

Each of the other $r_x-1$ marks of that group supplies an arm from $x$ to its own arc, with an alternative when needed. The ends on those arcs are distinct and still on the cycle. A length-one or length-two arm gives a new incidence from $x$ into $S'$. For a length-three arm consider all the vertices to be reserved, including the first two internal vertices of the four-edge path when present. If one is in $W'$, its distance one or two along its path from $x$ gives a neighbor of $x$ in $S'$. Otherwise add the entry to $J$. This works simultaneously. The old entries had no endpoint $x$. Reserved vertices of different new entries are disjoint by cleanliness and the disjointness outside $H$. For the same reason the distinguished last internal vertices on four-edge alternatives are distinct. Odd alternatives need no such restrictions. The new incidences are distinct and had no first vertex $x$ on the old cycle. Enlarging the packing only enlarges the set counted for incidences.

Maximality forces the possible loss at this mark to be at least $r_x-1$. Summing over all these swaps gives
```math
 \sum_x r_x(r_x-1)=O(n),\qquad
 \sum_x r_x\le\sqrt{h\sum_x r_x^2}=O(\sqrt{nh}),
```
using also that the number of marks is at most $n$. This proves the claim.

## Iteration

Every eight-edge route inside a witness supplies a switch. Its contacts with the arc occur in order by the layer description. Between the successive contacts enclosing the horizontal step, the path is one edge longer than the corresponding subarc.

Take a maximum packing of switches from the witnesses and set aside those marks. There are at most $k$ of them. Let $H$ consist of the internal vertices of the chosen detours, at most $7k$ vertices off the cycle. Every remaining witness has all its eight-edge routes meeting $H$, since any exception could supply an additional disjoint switch.

At each round take a maximal subfamily of remaining witnesses disjoint outside $H$. Remove that subfamily and add all its vertices off $C$ to $H$. Each unselected witness has gained at least one new vertex of $H$ by maximality, as the arcs are disjoint. It began with at least one and has at most thirteen exterior vertices, since the two routes meet internally. After thirteen rounds none can remain.

For $m>0$ we have $`1\le k\le n`$. The subfamily bound shows that from size $h$ the new set has size $`O(h+\sqrt{nh})`$, with at most that many marks removed. Thus at round $j$, starting with $j=1$, both quantities are $`O(n(k/n)^{1/2^j})`$ by induction. This proves the theorem.

## Why an arbitrary cycle does not suffice

This control strengthens [eg14's common-vertex example](https://github.com/1337isnot1337/solved-conjectures/blob/de79786e38a4e84f0980383ec0e5d875680abb57/research/erdos-gyarfas-conjecture/FRONTIER-GAPS.md#a-common-vertex-can-defeat-all-the-detours) in the direction of avoiding each individual vertex. The graph has degree-two vertices.

Use the union of three paths
```text
0 1 2 3 4 5 6 7 8
0 9 3 2 10 11 12 13 8
0 1 14 15 16 17 12 13 8
```
with base arc $`(0,9,3,4,5,6,7,8)`$ and hubs $2,15$. The three displayed paths are exactly the eight-edge routes. The first two differ at every internal step. The three have empty common interior and all meet the hub set. The [checker](check_shared_detours.py) also verifies these local lists and the foot coordinates below. Local cycle lengths with multiplicity are $5,9,11,12,14,14,15$. The possible lengths between hubs are $3,6,11,14,15$. No two of these, even with repetition, sum to a power of two.

Take a dyadic $`P\ge1024`$, $M=3\cdot128$, and a cycle of length $P+2$. At positions $`iM`$ for $`0\le i\lt\lfloor P/M\rfloor`$ place the starts of disjoint copies of the seven-edge base arc. Attach all the remaining edges and vertices of each copy, identifying like hubs across all copies and making all other vertices private. The distance between consecutive starts, including the wrapping spacing, is at least $M$ and at most $2M+1$. The graph has bounded diameter since each start is distance two from hub 2. The arcs stay geodesic. Deleting both hubs leaves just the cycle and pendant trees. Each start is at least two and each end at least five from the hubs, and each long gap has length at least $M-7$. Thus every switch in one of the displayed marks uses a hub, and at most two of the marks can supply simultaneous switches.

A cycle avoiding the long gaps is local or joins two hub-to-hub paths from different copies. The length lists above handle both cases. For a cycle using a gap, the rim itself is harmless. Otherwise deleting its one or two hubs splits it into at most two paths, counted below with the terminal edges to hubs restored. Each part traversing gaps follows a rim interval, with arms at its two ends. The possible pairs of arm length $r$ and foot coordinate $i$ within its copy are
```math
 (2,0),(1,2),(5,7)\quad\text{at hub 2},\qquad
 (3,0),(5,7)\quad\text{at hub 15}.
```
Orient each interval forward along the rim. The correction to the forward distance between the two starts is $r-i$ at the left and $r+i$ at the right. The first lies in $[-2,3]$, the second in $[2,12]$. Their sum lies in $[0,15]$. A part using no gap has length at most 17. At most one forward interval wraps across the distinguished last gap. Thus the total length has one of the forms
```math
 aM+e,\qquad P+2-aM+e,\qquad 0\le e\le34
```
for an integer $a$. Every such length under consideration exceeds 128. The second form is nonzero modulo 128. In the first, divisibility by 128 forces $e=0$, leaving a positive multiple of three. This proves dyadic avoidance, so the rim really is a shortest even cycle above $P$. It is the tie-breaking choice of cycle in the theorem that this example does not satisfy for large $P$.
