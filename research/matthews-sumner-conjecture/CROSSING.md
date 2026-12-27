# In the vertex-avoidance reduction, no marked edge crosses a cyclic four-edge cut

This is a partial result for
[issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
We use the
[four-terminal conditions](https://github.com/1337isnot1337/solved-conjectures/blob/246e97038ce8b9c02fae4c4963de9432aee99883/research/matthews-sumner-conjecture/ONE-CUT.md#statement)
and the
[vertex-avoidance reduction](https://github.com/1337isnot1337/solved-conjectures/blob/246e97038ce8b9c02fae4c4963de9432aee99883/research/matthews-sumner-conjecture/ROOTED.md).

**Theorem.** Suppose an admissible four-terminal fragment of minimum
order $n$ among failures violates condition 2 or condition 3. Choose
the closure prescribed in the vertex-avoidance reduction for that failed
request. In its suppressed graph $K$, no edge of the marked matching
$M$ crosses a cyclic four-edge cut.

The argument has two steps. First we describe how a cut meeting $M$
could prevent a dominating cycle through $M$. Then we rule out that
description using the particular failure with which we started.
The second step matters. We do not claim the theorem for every triple
of edges that fails to lie on a dominating cycle.

## What the reduction gives

The graph $K$ is simple, cubic, cyclically 4-edge-connected and of order
$n-2$. The three edges of $M$ are independent. Each side of every cyclic
four-edge cut contains at least one edge of $M$ internally.

Subdivide the three marked edges once each to get a graph $D$.
There is no dominating cycle in $D$ visiting all three subdivision
vertices. Such a cycle would avoid the root $y$ in the original closure
and dominate its incident edges. One subdivision vertex is the vertex
$x$ of the reduction. Deleting it from $D$ gives the original fragment.
Write $q,r$ for its two neighbours and $s,t$ for the other subdivision
vertices. Thus one of the following holds in $D-x$.

* **Condition 2 fails.** There is no dominating path from $q$ to $r$
  through a specified one of $s,t$.
* **Condition 3 fails.** The pair $q,r$ and at least one of the four
  pairs joining $q,r$ to $s,t$ are deficient. A pair is deficient if
  no dominating path between its endpoints visits all four terminals.

We will contradict both possibilities for every choice of $x$.
All paths or pairs of vertex-disjoint paths required below must dominate
the graph in which they are taken.

## Pieces with five ports

Call a simple graph with five degree-two vertices and all other vertices
of degree three a five-port piece if every vertex set $S$ of size at
least three has boundary at least five. Here and throughout,

```math
b(S)=3\lvert S\rvert-2\lvert E(S)\rvert,
```

where $E(S)$ consists of the internal edges. In particular such a piece
has girth at least five. A set of two vertices has boundary at least four.

Suppose a cyclic four-edge cut meets $M$. It has just one marked link
across it and one internal marked edge on each side. Both sides have at
least four vertices. Indeed, for a forest with $v$ vertices and $h$
components the cut size in $K$ is $v+2h$. Thus any cut with at least
two vertices on each side has size at least four, ruling out triangles.
On either side the four link ends are distinct, since removing a vertex
incident to two or more links would leave a cut of size at most three.

Subdivide the internal marked edge on each side. The resulting side
$Q$ is a five-port piece. Its ports are the four link ends and the
subdivision vertex $z$. To check the boundary for a set containing $z$,
compare with the cut of the set without $z$ in $K$. The boundary
increases by at least one, since at most one internal edge is gained
on net. For a set of at least three vertices missing $z$, a cut of size
four in $K$ would be cyclic by the forest formula. The set would then
contain the internal marked edge. Subdivision increases the boundary
of that set by two. These observations give the bound.

Each piece used below has at most $n-5$ vertices, since the opposite
side of the original cut has at least four vertices. We use three
constructions on such pieces.

1. Add a vertex $u$ joined to two ports. If these ports are adjacent,
   contract the triangle to a single vertex. The result is a smaller
   admissible fragment by the
   [vertex-addition argument](https://github.com/1337isnot1337/solved-conjectures/blob/34df29a2978b8a1cdc596d7399110b60200f99ff/research/matthews-sumner-conjecture/PENTAGON.md#adding-a-vertex-to-a-large-side).
   Its proof uses just the boundary bound above and girth at least five.
   When contraction is necessary we use only paths visiting the
   contracted vertex. Expand it through all three vertices, ending at
   $u$ if it is an endpoint.
2. Attach a three-vertex path by joining its vertices to three distinct
   ports, one link each. The result is again smaller and admissible.
   Indeed for old vertices $T$ and path vertices $U$ the boundary is
   $b(T)+b(U)-2m$, where $m$ links have both ends selected. For one
   or two selected path vertices the boundary contribution before
   joining is at least three or four, respectively. Also
   $m\le\min(\lvert T\rvert,\lvert U\rvert)$. For all three vertices
   the contribution before joining is five, and if $m=3$ then
   $b(T)\ge5$. These bounds suffice whenever the combined size is at least
   two.
3. If two ports are adjacent and the piece has at least seven vertices,
   deleting those two ports leaves another five-port piece. The boundary
   of the whole remainder is five. A vertex of degree at most one there
   would leave boundary at most four upon its removal, which is impossible
   by the inherited bound. Thus the two new ports and the three surviving
   ports are distinct.

By minimality the smaller admissible fragments satisfy all three
conditions. Two basic consequences of construction 1 will be useful.

* Any four ports admit at least two of the three pairings by two
  disjoint paths. To avoid any specified pairing, add $u$ at one of
  its pairs and use condition 2 to join the other pair through $u$.
  Cutting at $u$ yields a different pairing.
* Given a starting port and one prescribed intermediate port, at least
  two of the other three ports can be endpoints. Add $u$ at any two
  candidates and use condition 2 to reach $u$ through the prescribed
  port, then remove $u$.

## How the cut can fail

Use $c$ for the end of the marked link, and $i,j,k$ for the other
link ends, with matching labels across the cut. The fifth port is $z$.
A link index is *available* if a path from $c$ to it visits $z$.
A path is *full* if it visits every port. Let $F$ consist of the indices
$h$ such that two disjoint paths pair $c$ with $h$ and the other two
link ends with each other, with $z$ visited on one of the paths.

Suppose $F$ contains no index other than possibly $i$.

* If $j,k$ are nonadjacent, there is a full path from $c$ to $i$.
  Add $u$ at $j,k$ and join $c$ to $i$ through $z$ by condition 2.
  A visit to $u$ would give $j$ or $k$ in $F$ after cutting there.
  Omitting $u$ forces both $j,k$ to be visited.
* If $j,k$ are adjacent, $i$ is unavailable. A path witnessing
  availability must meet the edge $jk$ by domination. Since neither
  vertex is an endpoint and both have degree two, it must use $jk$.
  Cutting there would give $j$ or $k$ in $F$.
* In construction 1 at $j,k$, the pair $c,i$ is deficient since a
  path visiting all terminals would split at $u$ to give $j$ or $k$
  in $F$. Hence by condition 3 there is a path from $c$ to the added
  terminal visiting $i,z$. Removing $u$ after expanding if necessary
  gives a path from $c$ to one of $j,k$ through $i,z$. In the adjacent
  case it visits both $j,k$. In the nonadjacent case it may miss the
  other port.

We also need an implication from construction 2. If there is no path
from $c$ to $j$ through $z$, there is one from $c$ to $k$ through $z,j$.
Attach a path $a,g,b$ to $i,k,j$ in that order. By condition 2 join
$c$ to $a$ through $z$. If all three links are used, cutting them gives
$j$ or $k$ in $F$. Indeed $a$ then attaches to $i$ while $b,g$ join
$j,k$, and the paths must form one path. With just one link, entry
through $i$ would leave $gb$ uncovered. Entry through $j$ would give
the excluded path. Hence the path enters at $k$, continues through
$g$ to $a$ and omits $b$, forcing a visit to $j$.

Return to the two sides. Different choices from their two sets $F$
give a single cycle by using all four links, including the subdivision
of the marked link. If one set $F$ is empty, every available index on
that side has a full path by the first two observations, applied with
that index as $i$. At least two indices are available on each side.
Choosing a common index gives a cycle using it and the marked link.
The full path dominates the unused links. Both constructions give the
forbidden cycle in $D$.

Thus both sets $F$ must be the same singleton, say $`\{i\}`$. If $j,k$
are nonadjacent on both sides, the two full paths to $i$ again suffice.
Call a side on which $j,k$ are adjacent the first side. On that side a
full path goes from $c$ to one of $j,k$, say $j$, while $i$ is unavailable.
Hence $k$ is also available. On the second side there is consequently
no path from $c$ to $j$ through $z$ and no full path from $c$ to $k$.
Here $i$ is available, so $j,k$ are nonadjacent. By the last two path
arguments we have on the second side

* a path from $c$ to $k$ through $i,z$, and
* a path from $c$ to $k$ through $j,z$.

These may be different paths.

## Removing the adjacent pair

Write $J,K_0$ for the adjacent ports $j,k$ on the first side. That
side cannot have order five. It would be a pentagon, and the pairing
in $F$ with $J,K_0$ adjacent forces $c,z,i$ to be consecutive. Since
$c$ has a full path to $J$, the order would be $c,z,i,K_0,J$. Join
$c,z,i,K_0$ to the second side's path to $k$ through $j,z$ using the
marked link and the link at $K_0$. The unused link at $i$ is dominated
on the first side, the one at $J$ on the second.

By parity the first side therefore has at least seven vertices. Delete
$J,K_0$ there by construction 3, calling their remaining neighbours on
that side $j,k$, respectively. They are nonadjacent by girth.
Call the resulting piece $A$ and the second piece $B$. Thus $D$ consists
of $A,B$ and three extra vertices $X,J,K_0$ with the following connections.

```math
c_A-X-c_B,\qquad i_A-i_B,\qquad j_A-J-j_B,\qquad
k_A-K_0-k_B,\qquad J-K_0.
```

The three subdivision vertices are $X,z_A,z_B$. We claim that **both**
pieces have the following properties, omitting subscripts.

1. The ports $j,k$ are nonadjacent and $`F\subseteq\{i\}`$.
2. No path from $c$ to $j$ visits $z$.
3. No full path goes from $c$ to $k$.

We already proved these for $B$. In $A$, a different index in $F$ would
give a path from $c_A$ to $i_A$ through $z_A$ by connecting $j_A,k_A$
through $J,K_0$. This contradicts unavailability of $i$ on the first
side. A path from $c_A$ to $j_A$ through $z_A$ could be extended through
$J,K_0$ and combined with the first listed path to $k_B$ on $B$.
That path covers the unused link at $i$. Finally a full path from $c_A$
to $k_A$ could be extended to $K_0$ and combined with the second listed
path on $B$. Here $J$ is omitted but all of $j_A,j_B,K_0$ are visited.
Both cycles use $X$ and visit $z_A,z_B$, a contradiction.

## Two more consequences on each piece

First $`F=\{i\}`$, since otherwise every available index has a full path
and at least two are available. Second, $c,i$ are nonadjacent. Indeed
the piece cannot be a pentagon. Its two neighbours of $c$ would have
to be $i,z$ since a full path goes to either neighbour in a pentagon.
That makes $j,k$ adjacent. Thus if $c,i$ are adjacent we may delete
them by construction 3, writing $c',i'$ for their other neighbours.
Use $i'$ as starting port, $c'$ as the distinguished index and $j,k,z$
as before. Neither $j$ nor $k$ can be in the resulting set $F$.
Extending the two paths to $c,i$ would violate property 1 in the old
piece. Nor can there be a path from $i'$ to $j$ through $z$, since it
could be extended by $c,i,i'$ at the start. The implication from
construction 2 now gives a path from $i'$ to $k$ through $j,z$.
Prefixing $c,i$ gives a full path from $c$ to $k$ in the old piece,
contrary to property 3.

Consequently there is a **full path between $j,k$** in each piece.
Add $u$ at $c,i$ and use condition 2 to join $j,k$ through $z$.
A visit to $u$ would yield a different member of $F$ after cutting.
Thus $u$ is omitted and $c,i$ are visited.

## All choices of the deleted subdivision vertex

We first dispose of condition 2. There is a dominating cycle in $D$
through any two specified subdivision vertices. For $z_A,z_B$ join the
two full paths between $j,k$ across $J,K_0$. This visits both ends
neighbouring $X$, so the two edges at the omitted $X$ are dominated.
For $X,z_A$ use the pairing indexed by $i$ on $A$ and a different
pairing of $c_B,i_B,j_B,k_B$ on $B$, without requiring $z_B$. Such
a pairing exists by the two-pairing consequence above. Use all four
connections and leave only the edge $JK_0$ unused among them.
Interchange the sides for $X,z_B$. Deleting $x$ from the appropriate
cycle contradicts the failed condition 2 request.

For condition 3 we show that none of the four pairs joining $q,r$ to
$s,t$ can be deficient.

**Deleting $X$.** Join $c_A,z_A$ separately to $j_A,k_A$ by a pairing
on $A$, possible by the two-pairing consequence. Connect those ends
via $J,K_0$ and the full path from $j_B$ to $k_B$. This gives a full
path between $c_A,z_A$ in $D-X$. The unused link at $i$ is dominated
on $B$.

For $c_A,z_B$ use the pairing indexed by $i$ on $A$. On $B$ add $u$
at $j_B,k_B$. The pair $c_B,i_B$ is deficient, so $z_B,i_B$ admit
a path through $u,c_B$ by condition 3. Cutting at $u$ gives two paths
joining $z_B,i_B$ separately to $j_B,k_B$ and visiting $c_B$.
Joining across the three links at $i,j,k$ gives the required single
full path. Symmetry supplies the other two pairs.

**Deleting $z_A$.** Let $R=A-z_A$ and write $q,r$ for the two
neighbours of $z_A$. Attach a new vertex $U$ to $c_A,i_A$ and a new
vertex $V$ to $j_A,k_A$. The resulting fragment has terminals
$q,r,U,V$. This holds even if one or both of $q,r$ are link ends.
It has order $\lvert A\rvert+1$, smaller than $n$.

To check admissibility take a set of old vertices $T$ and add either
or both new vertices. For one new vertex with both neighbours selected,
$T$ has boundary at least five by nonadjacency of that neighbour pair.
For two new vertices with at most three selected links, a set $T$ of
size at least two retains at least its old boundary. Singletons are
immediate since the four link ends are distinct. If all four links are
selected, $T$ contains all four old ports other than $z_A$. Its
boundary in $A$ is four plus the cut size from $T$ to its complement.
The complement contains the port $z_A$ alone among the ports and has
boundary at least three. Hence the cut has size at least two and
$b(T)\ge6$, enough for the two new vertices and four links.

The pair $q,r$ is deficient in this smaller fragment. Otherwise replace
the passage through $U$ with the connection across $X$ to the $c_B$
to $i_B$ path of the pairing in $F$ on $B$, returning to $i_A$.
Replace the passage through $V$ with the other path of that pairing
across $J,K_0$. Closing through $z_A$ gives the forbidden cycle in $D$.

By condition 3 there are full paths from $q$ to $U$ and from $q$ to
$V$. They give both required pairs in $D-z_A$.

* On the path ending at $U$, suppose the last step comes from $i_A$.
  Use the same replacements as above, stopping at $X$ after traversing
  the path on $B$ from $i_B$ to $c_B$. If the last step comes from
  $c_A$, go directly to $X$ instead. In that case replace the passage
  through $V$ by the full path between $j_B,k_B$ across $J,K_0$.
  It dominates the unused link at $i$. In either case $r,z_B$ are
  visited.
* On the path ending at $V$, let its last neighbour be $j_A$ or $k_A$.
  Removing $U,V$ leaves two disjoint paths on $R$ with four free ends,
  counted with their incidences. They are $q,c_A,i_A$ and that last
  neighbour. Connect $c_A$ to $c_B$ through $X$, and $i_A$ to $i_B$.
  For last neighbour $j_A$ connect it across $J,K_0$ to $k_B$.
  For $k_A$ go across $K_0,J$ to $j_B$. On $B$ the three ports reached
  and $z_B$ admit at least two pairings. At most one closes a separate
  cycle, namely the pairing joining the two ports reached by the same
  component on $R$. Choose another. This gives one path from $q$ to
  $z_B$ visiting $r,X$. Both $J,K_0$ are visited, so the remaining
  incident links are dominated.

These replacements also work for a one-vertex path left by the removal
of $U,V$. Interchange $q,r$ to obtain the other two pairs. The argument
for deleting $z_B$ is symmetric.

This excludes the crossing cut for both types of smallest failure.
A cyclic four-edge cut disjoint from $M$ can still separate one marked
edge from two. The case without cyclic four-edge cuts is also open.
