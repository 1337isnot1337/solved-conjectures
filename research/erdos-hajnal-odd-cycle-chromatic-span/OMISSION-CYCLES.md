# Reassigning colors along the omission cycles

**Theorem.** In [the cut problem](TRACEABILITY-CUT.md) for
vertex-critical $`P_3+3P_1`$-free graphs, a bad cut cannot have
just six marked connectors after [forced removal](OMISSION-FOREST.md).
This holds at **every** chromatic number. It also excludes exactly
six initial leaf connectors, because in that case no later removal
is possible.

The proof compares two kinds of private colorings. One supplies
a partition with fewer colors on the unmarked vertices. The others
certify the nonedges needed to redistribute those vertices. A
matching need not cover every vertex in the redistribution graph.
The key is that no minimal Hall obstruction contains a vertex we
need to move out of a marked color.

## The case of equality in the leaf bound

Use the notation of the [ten-color proof](TEN-COLORS.md).
Suppose there are six leaf connectors. Both required trees have
three leaves. Each is a pure three-leaf star, since its only
branching vertex has degree three and a leaf cannot be next to a
degree-two vertex. Their centers have demand two, by the leaf
implication and by sparing any one leaf connector in its owner's
private partition. The six marked connectors form a clique by
the two-loss argument for groups without unmarked exceptions.

Every other branch has at least two exceptions, all unmarked.
There are $t$ unmarked connectors, in the set $T$, and at least
$t$ other branches. Counting incidences forces exactly $t$ such
branches with two exceptions each, and every member of $T$ is
exceptional twice. Thus the two stars are the only forced trees
and no further connector can be marked. Represent each other
branch by an edge on its two exceptional connectors. The resulting
multigraph on $T$ is loopless and 2-regular. Edges here represent
omissions, irrespective of adjacency in the host graph.

At $p=b$ an edge has demand one or two. Demand two requires
both ends singleton. For demand one, either singleton end
suffices. If neither end is singleton, the edge can fit only
when the two ends are a color class together, with a common
nonneighbor in the branch. A private failure for a demand-one
edge has $p=b$, so such an edge cannot meet a demand-two edge.
It would be satisfied by the shared singleton. Write $V_1,V_2$
for the disjoint unions of vertices in the cycles of demand
one and two, respectively.

## The two partitions

Write $F$ for the six marked connectors and $w=K-b-6$.
Take a private partition $H$ for a star center. It has
$p\ge b+1$ since fitting the leaves at $p=b$ forces every
marked connector singleton. It has exactly $p=b+1$, since
the center has demand two. Thus $H$ uses six classes containing
$F$ and $w-1$ further classes. Let $Z$ be the members of $T$
sharing a color with a vertex of $F$ in $H$. All three connectors
of the failing center must have company, so $Z$ is nonempty.

There is no partition of $T$ into at most $w-1$ independent
classes extending the demand-two edges at $p=b+1$. Indeed,
make the six vertices of $F$ singleton. There are then enough
unused colors for every other branch as well.

Every vertex of $V_2$ is singleton in a private partition of
a leaf. If $z\in Z\cap V_2$, take such a partition for a leaf
whose connector differs from the marked vertex sharing $z$'s
color in $H$. Move $z$ to that marked vertex. This frees a
color. The stars have lost at most two singletons each and a
demand-two edge incident to $z$ still has its other singleton.
All branches fit, a contradiction. Thus $`Z\subseteq V_1`$.

A private partition $P$ for any edge of $V_1$ has $p=b$,
all of $F$ singleton, and $w$ classes on $T$. It extends all
other edges. We will choose the failed edge as needed.

## Reaching more colors

Start with $D=Z$ and $Y$ empty. Think of $D$ as vertices to
be placed and $Y$ as possible destinations. For $z\in Z$ the
recorded destination is its marked vertex in $H$. Repeat the
following step whenever possible.

* Take an omission edge from $d\in D$ to a vertex $y$ outside
  $D\cup Y$. Put $y$ in $Y$ and record this edge as its
  incoming edge.
* Put all other members of the $H$-class of $y$ in $D$ with
  recorded destination $y$.

All such $H$-classes are new. A member of an earlier processed
class would already be in $D\cup Y$. The sets stay disjoint.
From any member of $D$ one can follow its recorded destination
and, at a destination in $Y$, the incoming edge back to its
earlier member of $D$, finally reaching $F$.

Here is the transfer rule. In any $P$ whose failed edge is
not one of the recorded incoming edges, all reached members
of $D$ are nonsingletons. Each reached $y$ is then singleton
or paired with its incoming vertex $d$, since their edge fits.
To prove this by induction, a singleton in $Z$ could move
straight to its recorded destination. More generally, if a
newly reached vertex is singleton, move it to its recorded
destination. If this is a $y$ paired with $d$, first move
$d$ to its own destination in the same way. Stop at an
unoccupied destination, meaning a singleton $y$ or marked
vertex. All moves are allowed by $H$. They free one class
and cost at most one marked singleton. The only possible
change in $V_2$ is the first singleton if it belonged to
$V_2$, and its other endpoint on each incident edge remains
singleton. The stars and every edge now fit at $p=b+1$,
which is impossible.

In particular no vertex of $V_2$ is reached. At a first
putative occurrence it would be a newly reached member of
$D$, hence a singleton in $P$ since all demand-two edges fit.
The required $P$ exists at every step. The $|Y|$ recorded
edges belong to $V_1$, which has $|V_1|$ edges and contains
all of $Y$ as well as $Z$.

There is no omission edge internal to $D$. Otherwise choose
$P$ failing a different edge of $V_1$ outside the recorded
list, possible since $|Z|\ge3$. The two ends must form a
class together. Apply both transfers to that class at once.
If the chains meet at a destination, their arrivals are
compatible because they belonged to the same class of $H$.
Any displaced occupant needs to move only once. More formally,
start with the pair to be moved, add the incoming vertex
whenever a destination is occupied by that vertex, and close
under this rule. Each of the two chains goes to earlier
steps, so at most two marked vertices receive arrivals.
Move the resulting set to the recorded destinations. Every
destination retains its own vertex. This frees the pair's
color, costs at most two marked singletons and leaves $V_2$
alone. Again all branches fit. Consequently, at termination
both omission neighbors of every member of $D$ belong to $Y$,
counting incidences.

## Which vertices must a matching cover?

Form a bipartite graph between $D$ and $Y$ by joining two
vertices precisely when they are **nonadjacent in the host**.
Every member of $D\setminus Z$ is joined to its recorded
destination. Call a subset $X$ of $D$ deficient if
$|N(X)|\lt |X|$ in this bipartite graph.

**Claim.** No inclusion-minimal deficient set meets $Z$.

Suppose $X$ were one. Start a second search with $A=X\cap Z$
and $B$ empty. Add to $B$ all omission neighbors of $A$ and
to $A$ all members of $X$ joined in the bipartite graph to
$B$, until stable. Each time a new member of $A$ is reached,
record one such earlier destination. For a new member of $B$,
record one incoming omission edge as before.

Every new $y$ added to $B$ is actually joined to the incoming
$d\in A$ in the bipartite graph. To see this, choose $P$ failing
the **other** omission edge at $y$. This is an edge of $V_1$
and none of the earlier incoming edges can be this edge, since
$y$ is new and $D,Y$ are disjoint. The single-chain transfer
rule still applies to the search so far. It only needs the
recorded nonadjacencies, since it sends just one vertex to
each destination. Thus $d$ is nonsingleton. The failure at
$y$ forces $y$ nonsingleton as well. Their omission edge fits,
so they form one class. This proves the claimed nonadjacency.

At the end $B\subseteq N(X)$ and $|B|\ge |A|$, since both
omission incidences at every member of $A$ go into $B$ and
each member of $B$ has degree two. No vertex of $X\setminus A$
is joined to $B$. Consequently

```math
|N(X\setminus A)|\le |N(X)|-|B|\lt |X|-|A|.
```

This contradicts minimality since $A$ is nonempty, proving
the claim.

## Completing the coloring

Take a maximum matching in the bipartite graph. From all
unmatched vertices of $D$ follow edges to $Y$ and matched
edges back. Let $U$ be the reached vertices on the $D$ side.
All members of $N(U)$ are matched back into $U$ by maximal
size, and the matching covers $D\setminus U$ outside $N(U)$.

In fact $U$ is disjoint from $Z$. For each unmatched starting
vertex $x$, its own reachable set on the $D$ side is a minimal
deficient set. It has one more vertex than its neighborhood,
since all reached vertices other than $x$ are matched back
and there is no augmenting path. Any one of those reached
vertices can replace $x$ as the unmatched vertex by reversing
a shortest alternating path. Thus any proper subset can be
matched. Apply the claim to each starting vertex.

Return to $H$. Retain the placements of $U$ at their recorded
destinations, all in $N(U)$. Move every member of
$D\setminus U$ to its matched destination outside $N(U)$.
These destinations receive just one member each, since every
other original occupant of a $Y$-class was in $D$. This is
a proper partition. All of $Z$ has moved, leaving $F$ singleton.
All $w-1$ other classes remain, and no class containing a
vertex of $V_2$ has changed. All demand-two edges therefore
still fit, and we have the forbidden full coloring.

This excludes the entire six-leaf case. Larger forced forests
can have branches with three or more unmarked exceptions, for
which a successful class need not be a singleton or the pair
of endpoints used in the transfer rule. The general cut problem
remains open.
