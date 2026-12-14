# A reduction of the dominating cycle conjecture to cyclic connectivity five

**Partial result for [#502](https://github.com/1337isnot1337/solved-conjectures/issues/502).**
[ProofAtlas rank 478](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-thomassen-s-conjecture-on-hamiltonicity-of-4-connected-line-graphs)
asks whether every 4-connected line graph is Hamiltonian. By
[Broersma et al., Theorem 2](https://ris.utwente.nl/ws/files/6426370/sdarticle.pdf)
this is equivalent to the existence of a dominating cycle in every cyclically
4-edge-connected cubic graph. A cycle dominates if every edge has an endpoint
on it. All graphs below are finite and simple. Cyclic edge connectivity at
least $k$ means that the graph is connected and every cut separating two
shores that both contain cycles has size at least $k$.

The reduction below requires more than a dominating cycle in the graphs
of cyclic connectivity five. It asks for particular paths after removing a
pair of adjacent vertices. The existence of those paths in general is open
in this argument.

## The boundary conditions

A fragment $H$ has four distinct terminals of degree two, with every other
vertex of degree three. A path system dominates if its vertices meet every
edge of $H$. Consider the following three conditions.

1. At least two of the three partitions of the terminals into pairs can be
   realized by two vertex-disjoint paths joining the respective pairs and
   together dominating $H$.
2. For any two terminals and any specified third one, a dominating path
   between the first two visits the third.
3. Call an endpoint pair deficient if no dominating path between its
   members visits all four terminals. The deficient pairs form a matching,
   possibly empty.

Call these the path conditions. Different requests may use different paths.
Condition 3 does not require any relation between its matching and the
pairings in condition 1. This freedom matters when lifting paths.

**Reduction theorem.** Suppose the path conditions hold for every fragment
obtained from a cyclically 5-edge-connected cubic graph of order at least
six by deleting the ends of an edge. Then in every cyclically
4-edge-connected cubic graph **any two independent edges** belong to a
dominating cycle. In particular the assertion at rank 478 follows.

There is a size bound. A failure of the conclusion on $n$ vertices gives a
failure of the path conditions on such a deletion from a graph of order at
most $n+2$. For a graph with no dominating cycle the bound improves to $n$.

The [cofacial planar argument](PLANAR-FOUR-EDGE-CUT.md) gives the three
conditions in its setting. The known strong domination conjecture for four
degree-two vertices asks for condition 1 and a path between every pair
without the third-vertex requirement. See
[Li et al., Conjecture J and Theorem K](https://tgt.ynu.ac.jp/ozeki/2018LORV.pdf).
Indeed, closing the fragment by an arbitrary matching of its four terminals
and asking for a dominating cycle using both added edges requires a path
pairing different from that matching. We do not assume that the known
equivalence supplies conditions 2 and 3.

## Counting boundary edges

For a vertex set $S$ put

```math
b(S)=3\lvert S\rvert-2\lvert E(H[S])\rvert.
```

This counts edges leaving $S$ plus the number of terminals in $S$.
Equivalently give each terminal a free end and count all boundary incidences.
Call the fragment admissible if $b(S)\ge 4$ for every set of at least two
vertices. We prove that a smallest admissible fragment failing the path
conditions must have the form in the hypothesis of the theorem.

Some elementary facts will be used also for induced pieces with four free
ends. A set with boundary four has even size. If it has at least four
vertices, it induces a connected graph with minimum degree two. Indeed
each component contributes at least three, and removing a vertex of
internal degree at most one would give boundary at most three. Thus its
four boundary incidences are at distinct vertices and the induced graph is
itself admissible, since the formula for $b$ is intrinsic to the induced
edges. A two-vertex set of boundary four is a single edge with two free
ends at each vertex. On four vertices the only admissible fragment is a
four-cycle. Its two adjacent-pair matchings give condition 1, the long arc
works for adjacent endpoints, and either intermediate vertex can be used
for opposite endpoints.

## Descent across a proper set of boundary four

Let $H$ be a smallest admissible failure. Its order is greater than four.
We show that it has no proper set of boundary four on at least four
vertices.

**Two links.** First suppose that $H$ is divided into two sides, each with
two original terminals, and just two edges between sides. Then each side
has boundary four. Each is either a single edge or a smaller admissible
fragment satisfying the conditions. On a single-edge side each endpoint
has one original free end and one link, since the two original terminals
are distinct.

For endpoints on different sides we can cover all four original terminals.
On the first side choose a link so that a dominating path from its prescribed
endpoint to that link visits both the other terminal and the other link
end. One of the two links works by condition 3. On a single edge choose
the link at the other vertex and use the edge. On the second side connect
the chosen link to the prescribed endpoint through its other original
terminal by condition 2. If just one side is a single edge, use it as the
first side. The unused link is dominated from the first side. Two single
edges give the four-cycle already treated.

For endpoints on the same side, use two disjoint paths from them to
different links, available by condition 1 since just one pairing fails to
join across. On a single edge use the two one-vertex paths, which together
dominate the edge. On the other side join the links through either
specified original terminal by condition 2, or use the single edge. This
proves condition 2. Only the two same-side pairs can be deficient, proving
condition 3.

For condition 1 use across pairings on both sides to obtain a pairing
between sides. To obtain the same-side pairing, join the two original
terminals on each side without using the links. Require the first side
to visit the first link end and the second side to visit the second link
end. Condition 2 or the single edge gives this. Both links are dominated.

**At most one original terminal.** Now assume there is no such division.
Take an inclusion-maximal proper set $D$ of boundary four with at least four
vertices, if one exists. If $D$ contains $r$ original terminals, its
complement has boundary $8-2r$. A singleton complement has odd boundary,
so the complement has size at least two. Hence $r\le 2$, and equality
would give the preceding case. Thus $r\le 1$.

The smaller fragment on $D$ satisfies the path conditions. Partition its
four free ends into two groups of two, keeping each deficient pair within
a group. Replace $D$ by adjacent vertices $u,v$, assigning one group to
each. An original free end remains a free end. An outside vertex cannot
have two neighbors in $D$, since adjoining it would give boundary at most
three. The replacement is therefore simple, with four distinct terminals.

The new fragment is admissible. Sets containing both new vertices lift
by restoring $D$, and sets avoiding them are unchanged. A set consisting of
$u$ and a nonempty outside set $T$ has boundary

```math
b(T)+3-2e(u,T),
```

where $e(u,T)$ counts the links from $u$ into $T$. For a singleton $T$
there is at most one such link. Otherwise the only possible failure has
$b(T)=4$ and two links. Then the union of $T$ and $D$ has boundary at most
four, hence exactly four. By maximality it must be the whole graph, whereas
the complement of $D$ has boundary at least six. The case of $v$ is identical.

By minimality the replacement satisfies the conditions. To lift a witnessing
path system, attach a temporary leaf at each requested endpoint, extending
the paths to these leaves. This treats a used original free end as a crossing.
There are two or four crossings at the replacement. Indeed the edge $uv$
must be dominated, all path ends are outside, and there is no closed
component.

* With two crossings in different groups the path traverses $uv$. Use a
  dominating path through all four boundary vertices of $D$, possible by
  the grouping. With two in one group only its replacement vertex was
  visited. Join the corresponding ends by a dominating path in $D$ using
  condition 2. Every unused link at the other group was already dominated
  from outside. In both cases all previously visited original terminals
  remain visited.
* With four crossings both new vertices are visited and $uv$ is unused.
  In the outside part there may be a path joining two of the four cut ends.
  There is at most one such path, since two would have produced a closed
  component. If there is one, exactly one internal pairing would close it
  into a cycle. Condition 1 permits another pairing. This retains the
  original end pairing, since only two strands lead to external endpoints.
  If there is no such path, the four strands go to four distinct external
  endpoints. Either of the two available internal pairings now works and
  they yield two distinct external pairings.

Remove the temporary leaves. In particular, for condition 1 either both
original pairings lift unchanged or a single witness yields two pairings.
For conditions 2 and 3 the endpoint and coverage requests are preserved.
This contradicts failure and proves the descent claim.

## Closing the remaining fragment

In the remaining $H$, any proper set of at least three vertices has
boundary at least five. The girth is at least five by applying this to
triangles and four-cycles. No two terminals are adjacent, since deleting
an adjacent terminal pair would leave a proper set of boundary four.

For a partition of the terminals into two pairs, add adjacent vertices
$x,y$ and join each to the terminals of one pair. This gives a cubic graph.
A cut of size at most four with a cycle on each side must separate $x$
from $y$, since otherwise one side is a proper set of at least three
vertices of $H$. Let $S$ be the vertices of $H$ on the side of $x$. That
side has boundary

```math
b(S)+3-2t,
```

where $t$ counts the neighbors of $x$ in $S$. There are at least two
vertices in $S$, and if there are exactly two the cycle would require
adjacent terminals. Hence $b(S)\ge 5$ and the only possibility has
$t=2$ and $b(S)=5$. The same holds on the other side. Thus a failing
partition requires a cut of **three edges** in $H$ separating its two
terminal pairs.

### Three obstructing cuts are impossible

Suppose such a cut exists for each partition. Mark each vertex by three
bits recording its shores in the three cuts. Orient the bits so that the
four terminals have labels $000,011,101,110$. The sum of Hamming distances
over all edges is nine, counting the three cuts with multiplicity.

Let $D$ be the sum, over the four even labels, of the numbers of edges
leaving their label classes inside $H$. Each class contains one terminal,
so a singleton contributes two, a doubleton at least three, and any larger
class at least four. We have $8\le D\le 9$. Indeed each edge between
different even classes contributes two to both $D$ and the distance sum.
An edge between parities contributes one to $D$ and one or three to the
sum. Edges between odd classes contribute zero to $D$ and two to the sum.
The difference is even. Consequently $D=9$ and every edge changing labels
has distance one. Precisely one even class is a doubleton inducing an edge,
and the other three are singletons.

Nonempty odd classes have no terminals. Their boundaries sum to nine and
are at least three each. A class of boundary three is a singleton and one
of boundary four is an adjacent pair.

* One odd class cannot suffice. The complementary even bit string is at
  distance three from it and its class has positive boundary.
* With two odd classes, one has boundary at most four, so has at most two
  vertices. The even class complementary to the **other** odd label must
  send all its edges leaving the class to this small odd class. If the
  even class is a singleton, its two different neighbors would be adjacent,
  giving a triangle. If it is a doubleton, the three joining edges and
  the two internal edges would give a cycle of length at most four
  (and a singleton odd class could not take all three edges).
* With three odd classes all are singletons. Each singleton even vertex
  chooses two distinct odd neighbors. The nonterminal vertex of the even
  doubleton also has two odd neighbors. These four choices among three
  pairs repeat one, producing a four-cycle.

Thus some partition closes $H$ to a cyclically 5-edge-connected cubic
graph. Deleting the two new vertices recovers $H$, proving the claim about
a smallest failure.

## Returning to the cubic graph

In a cyclically 4-edge-connected cubic graph $G$, every set with at least
two vertices on each side has cut size at least four. In fact a forest
shore of order $s$ with $k$ components has cut size $s+2k$.

Delete two independent edges of $G$, leaving their four ends as terminals.
The resulting fragment is admissible. For any set, its boundary equals the
old cut size plus twice the number of deleted edges internal to the set.
This gives the bound also for a set missing just one vertex, since at
least one deleted edge is then internal. A pairing from condition 1
different from the deleted pairing gives a single dominating cycle upon
restoration. This proves the assertion with two prescribed edges and the
$n+2$ bound by taking a smallest admissible failure of at most $n$ vertices.

For the sharper bound, assume $G$ has no dominating cycle. Its order is
at least six since the complete graph on four vertices is Hamiltonian,
and it is triangle-free by the cut bound. Delete any adjacent $x,y$,
leaving four distinct terminals. The fragment is admissible by the same
bound, since $x,y$ lie outside each tested set. A pairing different from
the two neighbor pairs of $x,y$ gives a single cycle after routing each
neighbor pair through its deleted vertex. The resulting cycle dominates
all edges, including $xy$. Consequently there is an admissible failure
of order at most $n-2$, whose smallest example closes to a graph of order
at most $n$.

## Scope and sources

This argument proves the reduction and the two order bounds. It also
gives an unconditional test for individual instances. Recursively use the
two-link division or the maximal-set replacement and check the path
conditions only at the remaining pieces. The replacement grouping uses
the deficient pairs of the removed piece, so solve that piece first.
Positive witnesses lift as proved above. A failed local test does not
certify a counterexample to Thomassen's conjecture.

The target is stated in [Kaiser and Vrána](https://arxiv.org/abs/1009.3754).
Their five-connectivity result concerns **line graphs** with minimum degree
at least six. The hypothesis here concerns cyclic cuts in **cubic graphs**.
[Broersma et al., Section 3](https://doi.org/10.1016/j.disc.2007.11.026)
give the general fragment replacement framework. The
[two prescribed edges and four-terminal formulations](https://doi.org/10.1002/jgt.20578)
are prior work. The contribution proposed here is the descent with a
matching of possible deficiencies and the three-cut count giving a
cyclically 5-edge-connected completion. Priority is provisional. This is a
written research argument without independent review or formal verification.
