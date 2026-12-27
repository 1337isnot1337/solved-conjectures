# Two minimal sides with the marks split one and two

This is a partial result for
[issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
Use the matching assertion and the single-mark results in the note
**A prescribed edge on a minimal side of a four-edge cut**.
In particular $K$ is a minimum-order simple cyclically 4-edge-connected
cubic graph in which a matching $M$ of size three lies on no dominating
cycle. The existence of a graph violating the original conjecture would
imply the existence of such a $K$. No converse is assumed.

**Theorem.** Suppose a cyclic four-edge cut of $K$ misses $M$. Suppose
both sides $A,B$ have more than four vertices and neither contains a
proper side of a cyclic four-edge cut. Suppose $A$ has one mark and $B$
has two, denoted by $f,g$. Then exactly one partition of the four ports
of $B$ into two pairs can be separated by three edges of $B$. At least
two distinct three-edge cuts separate this partition. If there are just
two such cuts they cannot both have a three-vertex side.

## Preliminary facts and notation

All paths and systems of paths in a piece must dominate it, meaning that
the vertices used meet every edge. They must contain the marks specified
there. Label the ports $a,b,c,d$ on both sides using the four links.
Use $ab$ for an unordered pair or for an edge according to context.
Call two disjoint paths pairing the four ports a pairing. A path
between two ports has an extra visit if it passes through at least one
of the other ports. An internal edge of a piece is one with both ends
in it.

We use the single-mark note throughout. In particular the smaller cubic
graphs used below admit dominating cycles through any three distinct
edges not forming a star, and through any one or two specified edges.
The four-terminal conditions hold for admissible fragments of order at
most $|V(K)|+1$. The two sides have independent ports, girth at least
five, and order at least eight. Every proper set of at least three
vertices in a side has intrinsic boundary at least five, where boundary
is three times the order minus twice the number of induced edges.

Let $I(p)$ be the set of ports that can be visited as an intermediate
port on a path in $A$ with endpoint pair $p$, using its mark. Let $D$
consist of those pairs for which both possible intermediate ports belong
to $I(p)$. The single-mark proof gives the following facts.

* Each port belongs to at least two sets $I(p)$, so $D$ has at least
  two elements.
* There is no pairing in $B$ through $f,g$. Otherwise choose a
  different pairing through the mark on $A$.
* For $p$ in $D$, no path in $B$ through $f,g$ with endpoint pair $p$
  has an extra visit. More generally if just one of the two possible
  intermediate ports is missing from $I(p)$, a path on $B$ with pair
  $p$ cannot visit that missing port. In either case joining to a
  suitable path on $A$ would cover both unused links.

Call a partition $ab,cd$ obstructed if some three-edge cut in $B$
separates $a,b$ from $c,d$. Write $J=B+ab+cd$ for this closure. A
nontrivial cut of size at most three in $J$ is exactly such a cut and
has size three, by the boundary calculation in the single-mark note.
For an unobstructed partition prescribe $ab,f,g$ in $J$. The cycle
cannot use $cd$ since there is no pairing on $B$, so it visits at least
one of $c,d$. The same argument works for $cd$. Hence every pair in
$D$ belongs to an obstructed partition.

We may assume $B$ has at least ten vertices. At order eight it is
obtained from a complete graph on four vertices by subdividing the edges
of a four-cycle once each. Indeed the four independent ports subdivide
four different edges, none parallel to the other two edges by girth.
The two unsubdivided edges are disjoint since otherwise a triangle
would give a cycle of length at most four. Label the original vertices
$0,1,2,3$ in order on the subdivided cycle. A pairing through the marks
is always possible. Select one incident edge at each port. If the marked
port edges all point the same way around the cycle, choose that direction
everywhere and use both diagonals. This includes the case of fewer than
two marked port edges. Otherwise, up to symmetry, the marked choices
are as follows.

* On $01,12$ they point to $0,2$. On $23,30$ choose $3,3$ and use
  diagonal $02$.
* On $01,23$ they point to $0,3$. On $12,30$ choose $1,0$ and use
  diagonal $13$.

The disjoint paths meet every edge, excluding this order.

## When there is only one cut for a partition

First suppose that $ab,cd$ is the only obstructed partition and it
has just one separating cut. Then $D$ contains both $ab,cd$. Write
$S,T$ for its two sides containing $ab,cd$ respectively. In $J$
contract either side to one vertex, discarding loops. Both resulting
graphs are simple and cyclically 4-edge-connected. Indeed each has
order at least four, all cuts lift, and there is no other nontrivial
three-edge cut. We will call the contracted vertex the new vertex.
The edges of the separating cut are the three links in this section.

A traversal of one side uses two links. In an unmarked side, for every
choice of two links we can traverse the side using its added edge.
For at least two choices we can also visit the end of the unused link.
These are the strong choices from the single-mark proof.

We also need traversals which need not use the added edge. When the
side is unmarked, every pair of links allows such a traversal visiting
the unused link end. For a side of order at least five, delete the new
vertex in its contracted cubic graph. The three link ends are distinct
ports and the added edge joins the other two original ports. Subdivide
that edge once to give a four-terminal fragment. Use condition 2 between
the two chosen link ends through the third one, then undo the subdivision.
If the subdivision vertex is omitted, both ends of the added edge are
visited. For a three-vertex side the closure is a triangle, so go
between the chosen link ends through its third vertex.

If at most one of $S,T$ contains internal marks, say $T$ contains none,
use $T$ with its added edge. With no marked link, prescribe $f,g$ in
the contracted graph on $S$ and a link common to two strong choices on
$T$. With one marked link, take a strong pair on $T$ containing it,
then prescribe that pair and the internal mark in the graph on $S$.
These requests cannot form a star, since two distinct links meet only
at the new vertex, and two internal marks are disjoint. With two marked
links, use those links on both sides, using the added edge on $T$ and
the traversal visiting the unused link end on $S$. Thus the pieces give
a dominating cycle in $J$ using $f,g$ and at least one added edge.

It remains to consider one internal mark per side. In the contracted
graph on $S$ prescribe its mark, the added edge $ab$, and a specified
link. At least two choices of link pair result if we can prescribe
each of the three links. This holds on a large side since the link ends
are distinct from the original ports. On a three-vertex side, the
internal mark and $ab$ determine a traversal through all three vertices,
but prescribing their common incident link would form a star. In that
case take this particular pair on $S$, and on $T$ prescribe the same
two links and the internal mark there. The unused link is covered on
$S$. This also deals with a three-vertex side on $T$ by interchanging
the two sides.

With both sides large, at least two link pairs also work on $T$ through
its mark while visiting the unused link end, with no requirement to
use $cd$. To see this, in the contracted cubic graph delete the new
vertex and subdivide the mark. This gives an admissible fragment, so
condition 3 gives the two pairs via the subdivision vertex and the
remaining link end. The same admissibility check applies to the earlier
subdivision of an added edge. In a cyclically 4-edge-connected cubic
graph $F$, deleting a vertex $x$ and subdividing an edge $h$ not at
$x$ gives four distinct terminals. An old set of at least two vertices
has boundary at least four by cuts of $F$, except possibly the entire
old remainder, where deleting $h$ adds two. Adjoining the subdivision
vertex to any nonempty old set raises its boundary from the value in
$F$ by at least one, accounting for deletion of $h$ when both ends are
present. This proves the check.

Choose a common pair. Once again the result is a dominating cycle of
$J$ through $f,g$ using an added edge. Using both added edges gives a
pairing on $B$, and using just one gives a path on $B$ with an extra
visit. Both are forbidden. This proves the claim for a single cut.


## Separations with a three-vertex side

For the rest of the proof, suppose either that there are at least two
obstructed partitions, or that there is only one and it has just two
separating cuts, both with three-vertex sides. In the first case the
crossing lemma in the single-mark note shows that every separating
cut of any partition has a three-vertex side. We will derive a
contradiction under this common hypothesis.

Call a path of three vertices joining two ports a short side. Each
gives a separating cut. There is at most one for each port pair by
girth, and a separating cut with a three-vertex side has this form by
port independence. No vertex can be adjacent to three ports, since
deleting that vertex and the three ports would leave a set of boundary
four. Thus short sides for disjoint pairs are disjoint, and short
sides for pairs meeting in one port share just that port. Two disjoint
short sides have no edge between them, since deleting their six
vertices would otherwise leave at least four vertices of boundary at
most four.

**Claim 1.** If $cd$ belongs to $D$, there is a short side $a,u,b$ and
neither $f$ nor $g$ touches it. A mark touches a side if it has an end
there.

To prove the claim consider the obstructed partition $ab,cd$. Denote
a short side by $S=a,u,b$ after relabelling as needed. Its links go
from $a,u,b$ to $i,k,j$ respectively. In the remainder $T=B-S$ the
five ports $i,k,j,c,d$ are distinct by the proper-set bound on deleting
a vertex of internal degree at most one. If there is another short side
for this partition write it as $c,w,d$ with links to $h,l,q$ in that
order.

In $J$ contract the triangle of each short side for this partition,
calling the vertices $P$ for $a,u,b$ and $Q$ for $c,w,d$ when present.
The resulting cubic graph $F$ is simple and cyclically 4-edge-connected
by lifting cuts. Indeed its order is at least six and the only
nontrivial three-edge cuts of $J$ isolate the contracted triangles.
We use this for the following cases.

* If two marks touch $S$ and one is internal to $S$, the other must
  be the link at the opposite end. If one is the centre link and
  the other an end link we have the same construction. Use the centre
  link and the relevant end link, with the single port at that end
  and the edge from $u$ to the other port. In $T$ pair $c,d$
  separately to the two chosen links by the
  [five-port argument](https://github.com/1337isnot1337/solved-conjectures/blob/34df29a2978b8a1cdc596d7399110b60200f99ff/research/matthews-sumner-conjecture/PENTAGON.md#adding-a-vertex-to-a-large-side).
  This gives a forbidden pairing in $B$.
* If the two end links at $S$ are marked, prescribe those two links
  in $F$ and either $cd$ or the centre link at $Q$. Expand $P$
  along $a,u,b$. Expand $Q$ if present through all its vertices
  using $cd$, possible because its centre link is used. This gives a
  $cd$ path visiting $a,b$. There is also an $ab$ path with an extra
  visit. Add a vertex $z$ adjacent to $c,d$ in $T$ and ask for an
  $i$ to $j$ path through $k$ by condition 2, using the same
  five-port argument. A visit to $z$ would give a forbidden pairing
  by cutting at $z$ and extending to $a,b$ along the two end links.
  Omitting $u$ is harmless since $k$ is visited. If $z$ is omitted,
  both $c,d$ are visited, and extending to $a,b$ gives the path.
* If there is just one short side $S$ and no mark touches it,
  prescribe $f,g$ and the centre link at $P$ in $F$. Expanding
  through the triangle using $ab$ gives an $ab$ path with an extra
  visit. The cycle could not have used $cd$ as well. If just one
  mark touches $S$, instead prescribe both the centre link and an
  end link at $P$ along with the outside mark. Use the marked end
  link if prescribed, and for a mark on $a,u$ choose the link at
  $b$, symmetrically for a mark on $u,b$. For a marked centre link
  either end works. Again the expansion uses $ab$ and gives the path.
* Whenever exactly one mark touches $S$, a $cd$ path with an extra
  visit is also available, whether or not there is another short side.
  For the mark at $S$ prescribe its link at $P$ if it is a link. For
  the mark $au$ prescribe the link at $b$, and for $ub$ the link at
  $a$. Prescribe $cd$ or the centre link at $Q$. Also prescribe the
  other mark, translating it by the same rule at $Q$ if it touches
  the other short side. Use repeated requests just once.
  If a star results, it is at a real vertex incident to both specified
  links at $P,Q$ and to the surviving other mark. Indeed $P,Q$ are
  nonadjacent, and in the one-triangle case the ends of $cd$ are
  distinct from $i,k,j$. Change the choice at $Q$ to an end link.
  The star centre is visited via the other mark. A passage at $Q$
  through the centre link expands through the whole triangle via
  $cd$, including any mark there by the link choice. In the star
  exception, a passage using just the end links can expand along
  $cd$ alone, since the omitted $w$ has its third neighbour visited.
  If the cycle at $P$ uses the centre link, expanding it via $ab$
  respects the mark and gives a forbidden pairing. Otherwise expand
  it along $a,u,b$. This gives a $cd$ path with both extra visits.

Thus if a single short side occurs, its own port pair admits a path
with an extra visit, and the opposite pair does too if a mark touches
the short side. If both sides occur, touching either one ensures the
opposite pair admits such a path. This proves Claim 1.

## Two overlapping short sides

We isolate the following configuration. The conditions on visits in
this claim refer to paths in $B$ through $f,g$.

**Claim 2.** Suppose $ad,cd$ belong to $D$, the pair $ac$ cannot
visit $b$, and the pair $ab$ cannot visit $c$. Then both of the
following are possible, possibly by different paths.

1. The pair $bc$ visits $d$.
2. The pair $ab$ visits $d$.

Indeed by Claim 1 there are two short sides forming the path
$a,u,b,v,c$. The path is induced by girth and independence of the
ports. Let the other neighbours of $a,u,v,c$ be $i,k,l,h$
respectively. The remainder $R$ has boundary five, order at least
five and five distinct ports $i,k,l,h,d$, again by the proper-set
bound after deleting a vertex. Both marks lie in $R$.

Suppose one of the two conclusions fails. The following restrictions
are on paths or systems of two disjoint paths in $R$ that dominate
$R$ and use both marks.

* No path joins $k$ to $d$. Extending to $a$ through $u$ and using
  $b,v,c$ would give a pairing in $B$. Nor can there be a path
  from $l$ to $d$ by reflection.
* No system has endpoints $d,k,l,i$ or $d,k,l,h$. For example with
  $i,k,l$ extend separately to $a$, to $b$ via $u$ and to $c$
  via $v$. There is also no system with endpoints $d,i,h,k$
  visiting $l$, or with endpoints $d,i,h,l$ visiting $k$. Extend
  $i,h$ to $a,c$ and the third exit to $b$. The omitted vertex
  $v$ or $u$ has its third neighbour visited. Each of these
  constructions would give a pairing in $B$.
* No path joins $i$ to $k$ or $h$ to $l$, since it would extend
  to an $ac$ path through $b$, for example along $a,i$ and
  $k,u,b,v,c$. There is no system on $i,h,k,l$ except possibly
  the pairing $ih,kl$, since one could join its paths by $k,u,b,v,l$
  and extend to $a,c$. This last pairing would give an $ab$ path
  through $c$ by going from $a$ through $i$ to $h$, then along
  $h,c,v,l$, along the other path to $k$ and finally via $u$ to
  $b$. Similarly a path joining $k$ to $h$ would give the forbidden
  $ab$ path via $a,u,k$ and $h,c,v,b$.

Thus a path out of $k$ can end only at $l$. If conclusion 1 fails,
the path cannot visit both $i,d$, since that would yield a $bc$
path through $d$ by using $b,u,k$ and $l,v,c$ and omitting $a$.
If conclusion 2 fails, the path cannot visit both $h,d$, by the
analogous extension to an $ab$ path through $d$ omitting $c$.
Write $p=i$ in the first case and $p=h$ in the second.

If $R$ has order five it is a pentagon. At least one edge at $k$ is
unmarked. The path round the rest of the pentagon uses both marks and
visits every port, a contradiction. Hence $R$ has at least seven
vertices. Its five ports induce a matching and isolated vertices,
since deleting three ports spanning a path would leave at least four
vertices of boundary at most four. Use $p,d$ as a pair $s,t$ if
they are nonadjacent. If they are adjacent use $i,h$ instead. These
are then nonadjacent, and a path between $k,l$ visiting $p$ must visit
$d$ as well since $p$ has degree two. Thus a $k$ to $l$ path cannot
visit both $s,t$ in either case. Write $r$ for the remaining port
among $i,h,d$.

Attach a path $U,V,W$ to $R$, joining $U$ to $k,r$, $V$ to $l$ and
$W$ to $s,t$. There can be no dominating cycle through $Uk,f,g$.
To see this, follow such a cycle from $k$.

* If it continues via $U,r$, the edge $VW$ needs a visited endpoint.
  The additional contacts with $R$ are either $l$ and one of $s,t$,
  or $s,t$ with $V$ omitted and $l$ therefore visited. Each yields a
  forbidden system of two paths.
* If it continues via $U,V,l$, omitting $W$ forces both $s,t$ visited
  on a path from $k$ to $l$. Using $W$ gives two paths on $k,l,s,t$.
  Both are impossible.
* If it continues via $U,V,W$, it gives a path from $k$ ending at one
  of $s,t$, also impossible.

The new cubic graph has smaller order than $K$. For a nontrivial cut
take a side with at most one new vertex. With none the boundary is at
least four. With one, adjoining that vertex to a set in $R$ reduces
its boundary by at most one. Thus the only exception to the cut bound
of four is a triangle with two adjacent ports, necessarily $U,k,r$.
If this triangle occurs contract it. The result is simple and cyclically
4-edge-connected by lifting cuts. A cycle through the requests in the
original graph can still be obtained. Require the exterior link at $r$
along with $f,g$ in the contraction, unless one mark is $kr$. Either
choice of second link expands through the whole triangle using $Uk$.
If $kr$ is marked, require the exterior links at $r,U$ and the other
mark. This expands through both required triangle edges. There is no
star in either case. In the first, the two marks can meet after
contraction only if one repeats the link at $r$. In the second, the
remaining mark is outside the triangle and disjoint from $kr$.
The smaller-order assertion now gives the contradiction in all cases,
proving Claim 2.

## The positions of the pairs in D

Regard the port pairs opposite the members of $D$ as edges on the
four ports. Each represents a short side untouched by the marks,
by Claim 1. This graph has degree at most two because the centres
at a port are distinct. It contains no triangle. Otherwise the six
vertices on the resulting cycle in $B$ carry three original ports,
so at most three edges go to its complement. That complement has
boundary at most four, impossible. Nor is there a four-cycle. Its
eight vertices would carry all four ports and have at most four edges
to the remaining vertices. There would have to be at least four
remaining vertices to hold the disjoint marks $f,g$.

Thus there are at most three pairs in $D$. If there are three,
their opposites form a path and we may name the pairs in $D$ as
$ab,ad,cd$. We show that either $I(ac)$ misses just $b$ or $I(bd)$
misses just $c$. Otherwise $I(ac)$ misses $d$ and $I(bd)$ misses
$a$. Since each port can be missing only once, $I(bc)$ then has
both $a,d$, impossible. By interchanging $a,d$ and $b,c$ if needed
take the case that $I(ac)$ misses just $b$. On $B$ the pair $ac$
cannot visit $b$ and $ab$ cannot visit either $c$ or $d$.
Conclusion 2 of Claim 2 contradicts this.

There are therefore just two pairs in $D$. Every other pair has
exactly one available intermediate port and each port is missing once,
by the lower bound of eight incidences in the four-port count. If
the two pairs in $D$ meet, write them as $ad,cd$. Only $I(ac)$
can be missing $b$. The remaining missing ports are, up to interchanging
$a,c$, the port $c$ for $ab$, $d$ for $bc$ and $a$ for $bd$.
Thus on $B$ the pair $ac$ cannot visit $b$, $ab$ cannot visit $c$
and $bc$ cannot visit $d$. This contradicts conclusion 1 of Claim 2.

## Two disjoint short sides

It remains that $D$ consists of $ab,cd$. By Claim 1 there are short
sides $a,u,b$ and $c,w,d$, untouched by the marks. Use the links to
$i,k,j$ and $h,l,q$ respectively as before. For each $x$ among $a,b$
there is a choice of $y$ among $c,d$ for which a path on $A$ with pair
$xy$ through its mark visits the other one of $c,d$. Otherwise the
two pairs $xc,xd$ would both require the other of $a,b$ as their only
intermediate port. The two remaining cross pairs with that other
endpoint would then both miss $x$, which can be missing only once.
Starting from $F$ with contracted vertices $P,Q$, subdivide the links
$Pk,Ql$ at $U,V$ respectively and add $UV$. We can demand a dominating
cycle using $PU,f,g$. To justify this, first note that the order is
$|V(B)|-2$. A cut separating at least two old vertices on each side
has size at least four by the same bound in $F$. Thus a smaller
nontrivial cut could isolate only a triangle $U,V,k$ when $k=l$.
In that case contract the triangle, obtaining a simple cyclically
4-edge-connected graph by the cut bound, and demand $PU,f,g$ there.
They cannot form a star, as the two disjoint marks survive and at most
one is incident to the old vertex $k$. Expand through the whole triangle.
Both before and after contraction the smaller-order assertion applies.

If the cycle omits $UV$, its passage at $P$ uses the centre link
through $U$, so it expands on $a,u,b$ via $ab$ and all three vertices.
At the other end if $V$ is visited, the passage via $Q,V$ likewise
expands through $cd$ and all three vertices of $c,w,d$. If $V$ is
omitted, both $Q,l$ are visited and we can expand the two end links
at $Q$ via $cd$ alone, omitting $w$. Its three neighbours are visited.
Thus we obtain a forbidden pairing on $B$.

If the cycle uses $UV$, it goes from $i$ or $j$ via $P,U,V$.
Replace the passage on the first side by the path through all of
$a,u,b$ from that end link to the opposite port $x$. We describe
the other end of the resulting path on $B$.

* If the cycle continues via $Q$ to $h$ or $q$, extend the same way
  through $c,w,d$ to the opposite port.
* If it continues to $l$ with $Q$ omitted, both $h,q$ are visited.
  Extend from $l$ through $w$ to the choice of $y$ given by the
  property of $x$ just proved. The omitted port has its two neighbours in
  $B$ visited, and the link there to $A$ is covered by the choice
  of the path on $A$.
* Otherwise it continues to $l$ with $Q$ used separately between
  $h,q$. The remainder has two paths. The one starting at the
  selected end link of the first side must reach $h$ or $q$, since
  reaching $l$ would give two cycles. If it reaches $h$, extend it
  along $h,c,w,l$, then follow the other path to $q$ and end at $d$.
  Reverse the roles for $q$.

Here a path in the remainder may have a single vertex if two of the
links share an end there. In the first and third cases all four ports
are visited on $B$, and every cross pair supports a path through the
mark on $A$ by the incidence count. In the second case the required
path on $A$ is given by the choice of $y$. Joining gives the desired
dominating cycle through $M$ in every case, a contradiction. This
finishes the proof.

The theorem leaves open longer chains of separating cuts, cuts for
which one side is not minimal, and the case without a cyclic four-edge
cut, among other possibilities.
