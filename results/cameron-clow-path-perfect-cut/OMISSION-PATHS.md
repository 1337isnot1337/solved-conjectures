# A three-path obstruction for every pure omission star

**Theorem.** Let $G$ be a vertex-critical graph excluding the
induced disjoint union $`P_3+3P_1`$. Suppose $S$ is inclusion-minimal
with $`c(G-S)\ge |S|+2`$. In the omission multigraph, if any
component is a star without stubs, then the auxiliary graph $M$
defined below has at least **three path components**, counting
isolated vertices. In particular every bad cut has at least eight
leaf connectors. With exactly eight, the only possible omission
trees are two trees with two branching vertices apiece, each
branching vertex having two leaf neighbors and degree three.

There is no bound on the chromatic number here. The proof extends
the transfer argument to arbitrary other omission components.

## Setup

Use [the branch reduction](PATH-THREE-THREE-ISOLATES.md) with
$K=\chi(G)-1$, common leaf size $b+1$, demand $h_C=|C|-b$ and
exception set $E_C$. A partition of the cut uses $K-p$ colors.
Let $F$ consist of **just the leaf connectors** and $T=S\setminus F$.
A private partition of a leaf has $p=b$, with all other leaf
connectors singleton and its own connector nonsingleton. For every
remaining branch $C$, its demand is positive and at most $|E_C|$.
Indeed, $C$ has a private failure at $p\ge b$, and the private
failure of a leaf gives a successful matching of $h_C$ classes
for $C$ at $p=b$.

Consider remaining branches with exactly two exceptions, both
in $T$. Put one edge on their two distinct connectors for each
such branch. Each edge has demand one or two. A demand-two edge
requires two singletons at $p=b$. A demand-one edge fits if
either end is singleton. With both ends nonsingleton it can
fit only if its two ends are a class together. A demand-one
edge cannot meet a demand-two edge, since a private failure
for the former must have $p=b$ and the latter would supply a
singleton.

Delete the vertices incident to demand-two edges, and let $M$
be the graph of the demand-one edges on all remaining vertices
of $T$, retaining isolates. Its maximum degree is two, with
incidences counted with multiplicity. It is a union of paths
and cycles. The edges record exceptions, independently of
adjacency in $G$.

Suppose there is a stub-free star component. Write $J\subseteq F$
for its leaf connectors and $C_0$ for its center branch.
There are at least three leaves in another stub-free tree.
In a private partition of the leaf belonging to $j\in J$, the
center fits without using $j$ as a representative. Each usable
class is contained in $J$ and the other members of $J$ are
singleton. Thus even after any two losses of singleton colors
in $J$, the center fits at $p\ge b+1$. First take a matching of
size $h_{C_0}$ avoiding one of the lost connectors, then discard
at most one more.

The members of $J$ form a clique and are complete to $F\setminus J$.
Otherwise take a private partition of a leaf outside the star whose
connector differs from the proposed nonadjacent pair. Merge their
singleton classes. This frees one color, the center tolerates the
losses, and every other successful branch loses at most one usable
class since no other branch outside the star uses $J$. The failed
leaf now fits, a contradiction.

## A partition to improve

Take a private partition $H$ for $C_0$. It has $p\ge b+1$ since
at $p=b$ every leaf would force its singleton and hence fit the
center. Let $Z$ be all vertices of $T$ in classes containing
members of $J$. At least three members of $J$ have company, by
the two-loss observation, so $|Z|\ge3$.

We will move vertices out of these classes until at most two
members of $J$ have company. All other changed classes will
contain a vertex of degree two in $M$. Such classes cannot serve
any branch except the corresponding demand-one edges, which
already fit on unused colors at $p\ge b+1$.

## Reaching destinations

Start with $D=Z$ and $Y$ empty. Each $z\in Z$ has as its recorded
destination the unique member of $J$ in its class in $H$. We will
show that $D$ stays in $V(M)$. As long as possible, use an edge
of $M$ from a reached vertex $d\in D$ to a vertex $y$ of degree
two outside $D\cup Y$.

1. Add $y$ to $Y$, recording that edge as its incoming edge.
2. Add the other members of its class in $H$ to $D$ with
   recorded destination $y$.

Each new destination has a previously unprocessed class in $H$,
since all members of processed classes outside $J$ are in
$D\cup Y$. The following checks justify the construction.

Consider any private partition $P$ for a leaf outside the star.
All reached vertices of $D$ must be nonsingletons in $P$. Each
$y\in Y$ is therefore singleton or paired with its incoming $d$,
since that edge fits. To prove these facts inductively, suppose
a reached vertex were singleton. Move it to its recorded
destination. If this is a $y$ paired with its incoming vertex,
first move that incoming vertex to its own destination, and
continue in this manner. Each step goes to an earlier stage
until a singleton $y$ or a member of $J$ is found. The
nonadjacencies in $H$ make these transfers proper. The original
singleton disappears, freeing one color. At most one singleton
in $J$ is lost. Elsewhere only the original singleton could be
lost to a branch that still needs a class, since every intermediate
changed class contains a degree-two vertex of $M$. The failed
leaf now fits and all other branches still fit, a contradiction.
In particular no reached vertex belongs to a demand-two edge.

A new $y$ cannot have a member $f$ of $F\setminus J$ in its
$H$-class. Choose the private leaf outside the star different
from the leaf of $f$. In its partition $P$, if $y$ is paired
with its incoming vertex, move that vertex along the earlier
chain just described to make $y$ singleton. Now merge $y$
with $f$. This frees a color. The star loses at most one
singleton, and outside the star at most the class of $f$ is
lost to any branch that needs it. Again all branches fit.
Thus step 2 always adds only unmarked vertices, as required.

No edge of $M$ can have both ends in $D$. In $P$ such ends
must form a class together. Transfer both ends of this pair.
If their chains meet, the two arrivals at a common destination
are compatible since they have the same color in $H$. Move
a displaced occupant only once. Formally, start with the pair
and include the incoming vertex of each occupied destination
recursively, moving all included vertices to their recorded
destinations. The stages decrease along each chain. This frees
the pair's color, affects at most two singleton colors of $J$
and costs any other branch needing colors at most the original
pair. This too gives a full coloring.

## A matching with two spare places

Suppose $M$ has at most two path components. Use the bipartite
graph on $D$ and $Y$ joining nonadjacent vertices of $G$.
Add two extra places on the $Y$ side, both joined to all
vertices of $Z$ and no others. Write $N$ for neighborhoods
in this graph including the two places.

**Claim.** No inclusion-minimal set $X\subseteq D$ with
$|N(X)|\lt|X|$ meets $Z$.

Suppose otherwise. Start a second search with $A=X\cap Z$,
$B$ empty. From $A$ reach all its degree-two neighbors in $M$,
adding them to $B$. They are in $Y$ by termination and the
absence of edges internal to $D$. From $B$ add to $A$ all
members of $X$ nonadjacent in $G$ to some vertex of $B$.
Repeat until stable. Each new member of $A$ records one
such destination in $B$, and each new member of $B$ records
one incoming edge from $A$.

When a vertex $y$ first enters $B$ from $d\in A$, the two
are nonadjacent in $G$. Indeed, use a private failure for the
**other** edge of $M$ at $y$. This partition has $p=b$ and
every leaf connector singleton. None of the earlier recorded
incoming edges of this second search can be the failed edge,
since $y$ is new and $D,Y$ are disjoint. The single-chain
transfer argument applies to this search so far. For one
chain only the recorded nonadjacencies are needed. The failed
demand-one edge fits at $p=b+1$, so a singleton $d$ would give
a full coloring. Thus $d$ is nonsingleton. The failure forces
$y$ nonsingleton, and their successful edge forces the pair
to form a class.

We have $B\subseteq N(X)$. Moreover $|A|\le |B|+2$.
In a cycle both incidences at each member of $A$ go to $B$.
In a path at most two incidences are lost in total when
counting two per member of $A$. At each endpoint either the
endpoint belongs to $A$ and has one missing incidence, or its
neighbor belongs to $A$ and the endpoint is not counted in $B$.
These events are disjoint since $A$ is independent in $M$.
An isolated member costs two incidences. Each member of $B$
accounts for at most two incidences. This proves the bound.
The two extra places and $B$ are all outside $N(X\setminus A)$,
so

```math
|N(X\setminus A)|\le |N(X)|-|B|-2\lt |X|-|A|.
```

This contradicts minimality and proves the claim.

Take a maximum matching. From unmatched vertices of $D$, follow
edges to the other side and matched edges back. Call the set of
reached vertices on the $D$ side $U$. The reachable set on the
$D$ side from each single unmatched vertex is minimal deficient.
It has one more vertex than its neighborhood by absence of an
augmenting path. Reversing a shortest alternating path can make
any reached vertex the unmatched one, so every proper subset
is matchable. Hence $U$ misses $Z$, and the matching covers
$D\setminus U$ outside $N(U)$.

In $H$ retain the members of $U$ at their recorded destinations
in $N(U)$. Move all matched vertices outside $U$ to their
matched destinations, except that a vertex matched to an
extra place stays at its original member of $J$. Each ordinary
destination outside $N(U)$ now receives at most one occupant.
All destinations retain their own vertices. This gives a proper
partition at the same $p$ with at most two members of $J$
nonsingleton, so the center fits. All other changed classes
contain a member of $J$ or a degree-two vertex of $M$, so no
other branch can fail. This proves the theorem about $M$.

## Consequences for the number of leaves

Write $L=|F|$, $t=|T|$ and let $t+\sigma$ be the number of
branches after the leaves are removed. Then $\sigma\ge2$.
Call a remaining branch ordinary if it has two exceptions,
both in $T$, regardless of demand. Let $r$ count all remaining
branches that are not ordinary.

Every such branch has at least three exceptions by the
[degree-two exclusion](PATH-THREE-THREE-ISOLATES.md).
The ordinary branches use $2(t+\sigma-r)$ incidences at $T$,
so the other $r$ branches use at most $2r-2\sigma$ there.
Each leaf connector is available at most once among them.
Thus

```math
3r\le L+2r-2\sigma,\qquad r\le L-2\sigma.
```

Deleting the demand-two edges and their incident vertices
removes at least as many vertices as edges. The number of path
components of $M$ is therefore at most
$`t-(t+\sigma-r)=r-\sigma\le L-3\sigma`$. A stub-free star
requires $L\ge9$ by the theorem.

Every stub-free tree has at least three leaves. One with just
three must be a star because its unique degree-three vertex
cannot be separated from a leaf by degree-two vertices.
Consequently $L\ge8$. At equality the two required trees
have four leaves each and neither is a star. Each has two
degree-three vertices with two leaf neighbors apiece, joined
by a path. This leaves open the existence of bad cuts with
more complicated omission trees.
