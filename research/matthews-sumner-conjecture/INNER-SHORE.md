# A prescribed edge on a minimal side of a four-edge cut

This note studies a sufficient condition for
[Thomassen's conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/502).
The
[vertex-avoidance reduction](https://github.com/1337isnot1337/solved-conjectures/blob/246e97038ce8b9c02fae4c4963de9432aee99883/research/matthews-sumner-conjecture/ROOTED.md)
shows it would suffice for every matching of size three in a finite simple
cyclically 4-edge-connected cubic graph to lie on a dominating cycle.
The matching assertion could be stronger. We restrict a smallest failure
of it, without assuming that such a failure has the additional structure
in the vertex-avoidance reduction.

Suppose $K$ is a minimum-order counterexample to the matching assertion
and $m$ is its order. Write $M$ for the matching. All graphs in the
argument are finite and simple unless otherwise explained. A path,
cycle or pair of paths dominates a graph when its vertices meet every
edge.

## Statements

Consider a side $A$ of a cyclic four-edge cut, with no proper subset
that is also a side of a cyclic four-edge cut in $K$. Use $A$ also for
the induced graph. The four link ends on this side are called ports.
Suppose $A$ has more than four vertices. Let $e$ be **any** internal
edge of $A$.

**Theorem 1.** At least two of the three pairings of the ports are
realized by disjoint paths dominating $A$ and containing $e$ on one
of the paths.

**Theorem 2.** At least two of the six pairs of ports have the following
property. For each of the other two ports separately there exists a
dominating path between the pair that contains $e$ and visits the
specified other port. The paths for the two choices need not coincide.

Consequently, if the cut misses $M$ and $A$ contains exactly one
member $e$ of $M$, the opposite side $B$ cannot admit two disjoint
paths pairing its four ports, dominating $B$ and containing its two
marks. We could join them to a different pairing on $A$ by Theorem 1.
Also, for either pair in Theorem 2, $B$ cannot have a dominating path
through its marks between the corresponding ports that visits even
one other port. We could choose a path on $A$ visiting the end of
the last unused link.

## What is available below the minimum order

Every admissible fragment of order at most $m+1$ satisfies the
[four-terminal conditions](https://github.com/1337isnot1337/solved-conjectures/blob/246e97038ce8b9c02fae4c4963de9432aee99883/research/matthews-sumner-conjecture/ONE-CUT.md#statement).
Indeed a smallest failure of order $n\le m+1$ would, after the
rerooting, closure and suppression in the vertex-avoidance reduction,
give a failure of the matching assertion of order $n-2$.

In a cyclically 4-edge-connected cubic graph of smaller order any
three distinct edges not forming a star lie on a dominating cycle.
For a matching this follows from minimality. The graph on four vertices
is immediate by its triangles and four-cycles. At larger orders there
is no triangle by the cyclic cut bound. Suppose two requested edges
are incident to $v$ and the third edge at $v$ is $vw$. If the remaining
request $f$ is independent of $vw$, delete $f,vw$. The
[boundary calculation for two deleted edges](https://github.com/1337isnot1337/solved-conjectures/blob/ba2ebdce8e1a9acf62b956c83dd519a1f2157621/research/matthews-sumner-conjecture/FOUR-EDGE-CUT.md#returning-to-the-cubic-graph)
gives an admissible fragment. Join the two ends of $f$ through $v$ by
condition 2 and restore $f$. If $f$ meets $w$, delete $v,w$ instead.
This is also admissible by the cut bound. Condition 1 pairs their two
neighbour pairs across to one another, so route through $v,w$ without
using $vw$. This includes all three requests. Fewer requests are covered
by adding edges until there are three without a star.

## The structure of the side

For $S$ in $A$ its boundary is

```math
 b(S)=3\lvert S\rvert-2\lvert E(A[S])\rvert.
```

This equals the cut size of $S$ in $K$. If a cut side is a forest of
order $s$ with $h$ components its cut size is $s+2h$. Thus every cut
with at least two vertices on both sides has size at least four. The
four ports are distinct, since removing a vertex incident to two or
more links from its side would violate this bound. Every proper subset
of $A$ of size at least three has boundary at least five by the choice
of $A$. In particular $A$ has girth at least five. Its order is even
and at least six. Its ports are independent, as deleting adjacent ports
would leave a proper set of order at least four and boundary four.
The eight port incidences therefore require at least three other
vertices, so the order is at least eight.

A partition of the ports into pairs specifies a cubic graph on $A$
by adding an edge within each pair. It is simple by port independence.
Any cut of size at most three with at least two vertices on both sides
must have one new edge internal to each side. Otherwise a side without
an internal new edge would have boundary at most three in $A$. Thus
the cut has size exactly three, by the proper-set bound and port
independence. It is precisely a three-edge cut in $A$ separating the
two pairs. Call a partition with such a cut obstructed.

## Crossing three-edge cuts

**Lemma.** If two different partitions are obstructed, every
three-edge cut separating two pairs has a three-vertex side. That
side is a path whose two endpoints are the ports.

Take any such cut and another for a different partition. Their four
intersections each contain one port. Name the intersections
$X_1,X_2,X_3,X_4$ so that the cuts separate $12$ from $34$ and
$13$ from $24$. Write $d_i$ for the number of edges in $A$ from
$X_i$ to other intersections, and $h_{ij}$ for the number joining
$X_i$ and $X_j$. Adding the two cut sizes gives

```math
 d_1+d_4=6-2h_{23},\qquad d_2+d_3=6-2h_{14}.
```

A singleton has $d_i=2$. A two-vertex set has $d_i\ge3$ and a
larger set has $d_i\ge4$. If all four have size at most two, the
order bound forces all sizes to be two. The equations then give all
$d_i=3$ and $h_{14}=h_{23}=0$. Equality of $d_1,d_2$ gives
$h_{13}=h_{24}$, contradicting $h_{13}+h_{24}=3$.

Thus, relabelling if necessary, $X_1$ has at least three vertices.
Then $d_1=4$, $d_4=2$, $X_4$ is a singleton and $h_{23}=0$.
Another intersection of size at least three would have to be adjacent
to $X_1$ in the array, say $X_2$, with $X_3,X_4$ both singletons.
Those ports are nonadjacent, so the first cut would have size four.

Now $X_2,X_3$ have at most two vertices each. If either is a singleton,
say $X_2$, then $h_{24}=0$. If $X_3$ is also a singleton, all edges
at $X_4$ must go to $X_1$, contradicting $d_2+d_3=6-2h_{14}$.
If $X_3$ has two vertices, at most one edge can go from $X_4$ to
$X_3$ since the two ports are nonadjacent. Thus $h_{14}\ge1$,
contrary to $d_2+d_3\ge5$. Hence $X_2,X_3$ both have size two.
Each cut has a side consisting of one of them together with $X_4$.
The three vertices have boundary five, so they induce a path with
the nonadjacent ports as endpoints. This proves the lemma.

## Proof of Theorem 1

For each partition, say $ab$ and $cd$, we shall obtain a dominating
cycle in $J=A+ab+cd$ containing both new edges and $e$. Cutting there
realizes a pairing different from the chosen partition. Doing this for
all three partitions proves the theorem. Unobstructed partitions
follow immediately by using the three requests in $J$, since the new
edges are independent.

For an obstructed partition we use a construction supplied in
independent review by another OpenAI Codex session. The graph $J$ has
edge connectivity three. Every cut of size three with at least two
vertices on each side separates $ab$ from $cd$, as seen above. Call
these cuts the separating cuts.

**The two exterior pieces of a separating cut.** On either side of
any such cut we can join the two original ports separately to any
two of the three links by disjoint paths dominating that side in
$A$. For at least two of the three choices of links this is possible
while visiting the end of the unused link as well. Call those choices
strong. To see this for a side of order at least five, apply the
[five-port argument](https://github.com/1337isnot1337/solved-conjectures/blob/34df29a2978b8a1cdc596d7399110b60200f99ff/research/matthews-sumner-conjecture/PENTAGON.md#adding-a-vertex-to-a-large-side).
Indeed the side has boundary five, so its five ports are distinct by
the proper-set bound on deleting a vertex. The four-terminal conditions
hold for the fragments obtained there by adding a vertex, contracting
a triangle if needed, by the order bound above. The two available
pairings of any four ports give the first assertion. For the second,
add the vertex on the two original ports. Among the three link pairs,
condition 3 gives at least two paths joining a pair through the new
vertex and the remaining link end. Cut at the new vertex.

A smaller side must have order three by parity and port independence.
Its two ports are the ends of a path. For the links at both ends take
the two singleton paths. For the link at the centre and either end
link take that end alone and the edge joining the centre to the other
end. The latter two choices are strong.

If $e$ crosses a separating cut, use a strong pair containing it on
one side and the same pair on the other. Joining across the links
and along $ab,cd$ gives the desired cycle.

**The factor containing the mark.** Suppose $e$ crosses no separating
cut. The sides of separating cuts containing $ab$ are nested. Indeed
a crossing would give four nonempty corners. For two crossing cuts of
size three, the sum of the boundaries of two opposite corners is six
minus twice the number of edges between the other two corners. Since
every boundary is at least three, both diagonals are empty and each
corner has boundary three. Thus the two opposite bundles of edges
making up either cut have equal sizes, impossible for an odd cut.

On each end, $ab$ or $cd$, take the largest side of a separating cut
that contains that end and misses both endpoints of $e$, if one
exists. These chosen exteriors are disjoint by nesting and the
location of $e$. Contract each chosen exterior to a single vertex,
discarding loops. The resulting cubic graph $F$ has at least four
vertices. With two exteriors it retains the two ends of $e$ in
addition to the contracted vertices. With one exterior the other
side has order at least three. Every cut lifts, so $F$ has edge
connectivity at least three and is simple, as parallel edges would
give a cut of size at most two on their endpoints. A nontrivial
three-edge cut would lift to a separating cut. Its side missing $e$
would be contained in a single exterior by maximality, a contradiction.
Hence $F$ is cyclically 4-edge-connected.

At each contracted vertex designate a link common to two strong pairs
of its exterior. In $F$ request $e$ and one edge per end, namely the
designated link or, if no exterior was taken there, the new edge
$ab$ or $cd$ itself. Coincidences count once. If the three requests
form a star its centre $z$ is an original vertex incident with $e$.
Change one designated link $xz$ at a contracted vertex $x$ to a
different edge at $x$. This avoids a star since $F$ is simple. There
is a designated link to change since the two new edges are disjoint.

By the smaller-order assertion there is a dominating cycle in $F$
through the requests. Expand each contracted vertex by the paths
for the two links used there, joined by the corresponding new edge.
The resulting cycle contains $ab,cd,e$. Each omitted link is covered
on its exterior side by the strong choice, except possibly at the
modified vertex $x$ if the omitted edge is $xz$. In this exception
$z$ is visited via $e$. This reasoning applies also to an edge
directly joining two contracted vertices, since the exception always
has a real endpoint $z$. All other edges are dominated within their
pieces. This proves Theorem 1.

## Proof of Theorem 2

Fix a port $c$. Suppress it, calling the new edge $h$, and add a
vertex $v$ joined to the other three ports. The resulting cubic graph
has order $\lvert A\rvert$ and is simple by girth and port independence.
For a cut with at least two vertices on each side, take its side $S$
not containing $v$. If this contains both ends of $h$, restoring $c$
raises the boundary by one and leaves a proper subset of $A$ with
at least three vertices. If it does not, use the boundary of $S$ in
$A$ directly. Thus the new graph is cyclically 4-edge-connected.

Prescribe $h$, the old $e$ if it survived, and any one specified edge
at $v$. This cannot form a star, since no neighbour of $c$ is another
port. A dominating cycle containing these edges expands through $c$
and yields, after deleting $v$, a dominating path between two of the
other ports through $c$ and $e$. It has the specified neighbour of
$v$ as one endpoint. Thus at least two of the three pairs excluding
$c$ work.

Over the four choices of $c$ this gives at least eight successes among
the twelve requests. Six pairs each have two possible intermediate
ports, so at least two pairs must work with either choice. This is
Theorem 2.

## Consequence for the opposite side

If the cut misses $M$ and $A$ has just one mark, at least one way of
closing $B$ by two new edges must fail to give a simple cyclically
4-edge-connected cubic graph. Otherwise take one of the pairs in
Theorem 2. In the corresponding closure of $B$, prescribe its new
edge and the two marks on $B$. Since those marks are independent,
they do not form a star. A dominating cycle cannot use the other
added edge by Theorem 1. Thus its path on $B$ visits at least one
end of that unused edge. Theorem 2 on $A$ now gives the contradiction
explained after its statement.

This leaves, in particular, the cases of small separations in $B$
and the case of a graph with no cyclic four-edge cut. The argument
is a reduction for the auxiliary matching problem.
