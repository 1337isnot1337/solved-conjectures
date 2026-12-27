# A smallest failure of vertex avoidance

Call a vertex unavoidable if no dominating cycle omits it. As in the
[vertex-avoidance reduction](https://github.com/1337isnot1337/solved-conjectures/blob/246e97038ce8b9c02fae4c4963de9432aee99883/research/matthews-sumner-conjecture/ROOTED.md),
this includes the case when no dominating cycle exists. Consider simple
cyclically 5-edge-connected cubic graphs of order at least 12 with a
specified unavoidable vertex. If this class is nonempty, choose a graph
$G$ of minimum order in it, with specified vertex $y$.

Delete $y$ and suppress its three neighbours to obtain a cubic graph
$K$ of order $m$ and a matching $M$ of three new edges. The reduction
proves that $K$ is cyclically 4-edge-connected, every cyclic four-edge
cut has a marked edge internally on each side, and no dominating cycle
of $K$ contains the three marked edges.

**Theorem.** In this minimum-order example, no marked edge crosses a
cyclic four-edge cut. This holds without the hypothesis that the three
edges came from a smallest failure of the four-terminal conditions.

## Two forms of minimality

First, every admissible fragment of order at most $m$ satisfies the
[four-terminal conditions](https://github.com/1337isnot1337/solved-conjectures/blob/246e97038ce8b9c02fae4c4963de9432aee99883/research/matthews-sumner-conjecture/ONE-CUT.md#statement).
Otherwise take a smallest failure. The rerooting and closure steps in
the vertex-avoidance reduction give a graph of order at least 12 and
at most $m+2$, contradicting minimality of $G$ of order $m+4$.

Second, suppose a simple cyclically 4-edge-connected cubic graph $L$ on
at least eight and fewer than $m$ vertices has three independent marked
edges. Suppose each side of every cyclic four-edge cut contains at least
one marked edge internally. Then a dominating cycle contains all three
marks.

Indeed, subdivide each marked edge once, then add a vertex $v$ adjacent
to the three subdivision vertices. The expanded graph is cyclically
5-edge-connected. To see this, take any cut with a cycle on each side.
Each side contains at least two old vertices. A cycle avoiding $v$
projects to a cycle of $L$, while one through $v$ uses old endpoints
of two different marked edges, which are disjoint. Thus the old cut
has size at least four. The new cut includes at least that many edges
along the old edges or their subdivided paths. Equality at four would
put all subdivision vertices with $v$, with no marked edge internal
to the opposite side. That opposite side then consists entirely of old
vertices, so the old cut is cyclic by the forest formula unless the
side of $v$ projects to just two vertices joined by an edge. In that
exception all three marks would have to touch those two vertices,
impossible for a matching. This proves the connectivity claim.
Minimality gives a dominating cycle avoiding $v$ in the expanded graph,
which has order at least 12. Suppression gives the desired cycle in $L$.

## A smaller obstruction from one side

Use the
[crossing-cut analysis](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/matthews-sumner-conjecture/CROSSING.md)
through its section on two more consequences. Those arguments use the
four-terminal conditions only in pieces with at most $m$ vertices.
In detail, a side of the original cut has at most $m-4$ vertices.
After subdivision it has at most $m-3$, and the constructions add at
most three. None of those steps uses a specific failed request or a
choice of deleted subdivision vertex.

If a cyclic four-edge cut meets $M$, that analysis therefore supplies
a five-port piece $Q$ of order at least seven with ports $c,i,j,k,z$
and the following properties.

* The pairs $c,i$ and $j,k$ are nonadjacent.
* There is no dominating path from $c$ to $j$ through $z$.
* Among pairs of disjoint paths joining the four ports $c,i,j,k$ in
  pairs, dominating $Q$ and visiting $z$, the only possible pairing
  joins $c$ to $i$ and $j$ to $k$. This pairing is attained.

In particular $i,k$ are also nonadjacent. An edge joining them would
concatenate the two paths in the last property to contradict the second.

Suppress $z$ to obtain a graph $A$ with a new edge $e$. Add adjacent
vertices $U,V$ to $A$, joining $U$ to $c,i$ and $V$ to $j,k$.
Call this graph $L$. It is simple by girth and has order
$\lvert Q\rvert+1$, at least eight and less than $m$. We will mark
$e,Uc,Vj$.

There is **no** dominating cycle through these three edges. If it used
$UV$, its portion on $A$ would give a path from $c$ to $j$ through $z$
after expanding $e$. Otherwise it would give a pairing different from
the only available one, since closing both paths separately via $U$
and $V$ would not give a single cycle.

## Cuts of the smaller graph

Every set of size at least two in $A$ has boundary at least four.
For a set containing both ends of $e$, include $z$ in its counterpart
on $Q$. That counterpart has boundary larger by one. For all other
sets use the bound on $Q$ directly. In particular a set of at least
three vertices with boundary four in $A$ must contain $e$ internally.

Consider a cyclic cut in $L$.

* If $U,V$ are on the same side, its other side $T$ lies in $A$.
  The cut size is $b(T)$ in $A$, at least four. If it equals four,
  $T$ contains $e$ internally. To have no internal mark on the side of
  $U,V$ would require both $c,j$ to lie in $T$. Let $r$ be the number
  of the four ports of $A$ in $T$. The complement of $T$ in $A$ has
  boundary $8-2r$ by counting the links across the division of $A$.
  It is nonempty since $U,V$ alone have no cycle. For $r\ge3$ its
  boundary is too small. For $r=2$ it contains $i,k$, which are
  nonadjacent, and it does not contain $e$. Its boundary cannot be
  four by the preceding paragraph.
* If $U,V$ are on opposite sides, write $T$ for the vertices of $A$
  on the side of $U$. The cut size is $b(T)+3-2s$, where $s$ is the
  number of $c,i$ in $T$. Both old parts have at least two vertices
  since each side contains a cycle. For a cut of size at most four
  we must have $s=2$, and symmetrically $j,k$ are both with $V$.
  Thus each side has an internal marked edge. A cut of size three
  would give boundary four for both old parts. Neither could be a
  single edge since $c,i$ and $j,k$ are nonadjacent. Hence both
  parts would contain $e$, impossible.

Thus $L$ has the required cyclic connectivity and the internal marks
on both sides of every cyclic four-edge cut.

If the three marks are independent, the second form of minimality
now gives a contradiction. The only other possibility, up to symmetry,
is that $e$ meets $c$. No port in $Q$ can be adjacent to two other
ports. Removing the resulting three-vertex path would leave a set of
at least four vertices with boundary four. So $z$ cannot be adjacent
to both $c,j$. Also, when $z$ is adjacent to $c$, the other neighbour
of $c$ in $Q$ is not $j$. Hence the third edge at $c$ in $L$ is
independent of $Vj$. Delete these two independent edges. The resulting
admissible fragment satisfies condition 2 by the first form of minimality.
Joining the ends of $Vj$ through $c$ and restoring $Vj$ gives a dominating
cycle through the three marks, again a contradiction.

This proves the theorem. The existence of a graph $G$ as at the start
is still open. A cyclic four-edge cut disjoint from the marks is still
possible under the theorem.
