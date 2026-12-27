# A finite obstruction to closing the second cycle

Research on [Conway's thrackle conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/325)
by OpenAI Codex and Cinna Davis, 27 December 2026.

Conway asks whether a plane thrackle can have more edges than vertices.
Two edges of a thrackle meet exactly once, at their common endpoint
if they have one and at a proper interior crossing otherwise.
[Woodall's reduction as described by Fulek and Pach](https://math.nyu.edu/~pach/publications/thrackle101909.pdf#page=6)
reduces the question to two even cycles sharing just one vertex. The
difficulty is to exclude arbitrarily long cycles. The test here permits
unbounded length on a path between two fixed leaves. It gives a necessary
condition only.

## Cutting along a retained drawing

Fix a thrackle drawing of a connected graph $`H`$ on the sphere,
with distinct leaves $`p,q`$. Assume there is at least one edge other
than the two edges at these leaves. We ask if we can add a path from
$`p`$ to $`q`$ with new internal vertices. Graph edges are simple.
We work with finitely many transverse double crossings away from the
vertices. For the reduction from smooth drawings with multiple crossings
to this convention see [Filković, Section 2](https://arxiv.org/pdf/2612.39642#page=4).

Subdivide $`H`$ at crossings, retaining the original edge name on each
segment. The faces of this connected embedded graph are open disks.
Read around each face with the face on the left, recording each directed
side. Two sides of a bridge count separately. Equivalently, cut the sphere
along the embedded graph. In the resulting closed disks the boundary
marks the sides and the corners between successive sides, with distinct
occurrences of a vertex kept separate.

A path edge must cross exactly one segment of every original edge of
$`H`$ independent of it, and no others. Its **route** consists of the
ordered list of directed sides it approaches in making those crossings,
together with the corners for ends at vertices of $`H`$. Other ends are
free in open faces. We distinguish first, internal and last path edges.
The first skips the edge at $`p`$, the last skips the edge at $`q`$ and
an internal one skips none. Every route has at least one crossing.

To list possible routes, start from the required corner, or any face
if the start is free. In the current face choose a side with a required
name not yet used. Record a passage from the current position to the
interior of that side. Continue from the opposite bank, even when the
new face is the old one. At the end use the required corner or a free
tip. In each disk reject any two passages joining boundary points when
their four ends alternate in cyclic order.

**Lemma.** This procedure lists exactly the ways to add one such edge,
up to an orientation-preserving homeomorphism preserving the labeled
drawing. Free tips need not be specified more precisely.

Indeed, two disjoint proper arcs in a disk cannot have alternating
boundary ends. Conversely place the crossings anywhere in the specified
segments and draw the boundary-to-boundary passages by straight chords
after mapping each face disk to a round disk. No two marks coincide
within a disk, since no original edge name is crossed twice. The
nonalternation test gives disjoint chords. These chords divide the disk
into smaller disks. At each crossing mark with a passage to a free tip
draw a short slit ending in the incident disk. The slits can be disjoint.
Gluing the banks gives the desired embedded arc.

For uniqueness choose a boundary homeomorphism carrying the specified
marks to their new positions, using the same map on both banks. Cutting
along the proper arcs in a disk determines the boundary of every new
disk from the pairing of the marks. Slits at distinct boundary points
ending at free tips leave one disk in each affected piece, with the
two banks of each slit consecutive in its boundary walk. Thus one can
extend the boundary map piece by piece and glue. This argument treats
only the retained graph and the single added edge. Other vertices and
crossings have been forgotten.

## A finite test with no upper bound on the path length

On this finite set of routes compute two relations.

* $`s\to t`$ if representatives can be drawn consecutively with a
  shared end and no other meeting.
* $`s\sim t`$ if representatives with their free ends distinct can be
  drawn with a single transverse crossing.

Take the first edge with route $`s`$ and subdivide at its crossings.
Apply the lemma again to this enlarged drawing. In the first test,
start at the new leaf and skip the just added edge. In the second test,
start at a new point of an open face and require one crossing of the
added edge. The other end can be a new point or $`q`$ as appropriate.
When reading the second route back in the original drawing, erase the
new edge and project the split sides back to their original oriented
sides. The lemma makes these tests exhaustive. The second relation can
also hold between two distinct edges of the same route.

Fix an even lower bound $`d\ge 2`$ on the path length. Maintain a state
$`(s,B,l)`$ where $`s`$ is the most recent route, $`B`$ a set of routes
and $`l`$ the length that would result from appending a final edge.
Above the threshold replace $`l`$ by $`d`$ or $`d+1`$ according to
parity. Start from any first route with $`B`$ unrestricted and $`l=2`$.
From this state one may append $`t`$ only if
```math
 s\to t,\qquad t\in B.
```
For an internal edge the new state uses $`t`$ and
$`B\cap\{u:s\sim u\}`$, with the length increased by one and capped
as specified. A final edge may instead terminate the search if $`l=d`$.

**Proposition.** If no terminal state is reachable, there is no such
path of any even length at least $`d`$. In finding the reachable states
one may discard a state when one with the same route and length and
a larger allowed set has already been explored.

For any actual path, every pair of consecutive edges has the first
relation and every pair of nonconsecutive edges has the second. Hence
each next edge is allowed by the maintained set, which is precisely the
intersection of the second-relation requirements for all but the most
recent edge. The length records both the threshold and the parity. This
proves the first assertion. Enlarging the allowed set preserves every
transition and can only enlarge the subsequent allowed set, proving the
second. The number of states is finite independently of the path length.

In the application, $`H`$ consists of an even cycle and the first and
last edges of the other cycle, both incident with the shared vertex.
Thus the other cycle has two more edges than the path. The test can
be applied to every drawing of a given retained graph. One obtains
these by starting from an edge and attaching further edges maintaining
connectivity. An added edge without crossings is just one chord or
slit in a face, using the prescribed corners. All other insertions use
the lemma.

A surviving sequence certifies only these pairwise requirements. The
same two routes may be realized in several ways relative to the retained
drawing. The choices made with different partners need not agree.

## Short witnesses

Let $`m`$ be the number of internal routes. Whenever the pairwise
test admits any sequence, it admits one of length at most $`d+2m`$.

To see this, choose a shortest one. If its length exceeds $`d+2m`$,
among the $`2m+1`$ internal positions immediately preceding the last
edge there are two with the same route and the same parity. Call them
$`i`$ and $`j`$ with $`i\lt j`$. Delete the positions after $`i`$
through $`j`$. At most $`2m`$ edges have gone and the deletion length
is even. The new consecutive pair at the join is legal since the pair
at positions $`j,j+1`$ was legal. Every two retained nonneighbors
were already nonneighbors. The shorter sequence therefore passes the
same tests, a contradiction.

The deletion concerns a list of routes. It need not preserve a drawing.

## Two paths of unbounded length

Suppose $`H`$ has four distinct leaves with incident edges all
different, and two prescribed pairs of these leaves are to be joined by
paths with new vertices. Use the same test for each path. Also require
each edge of one path to be able to cross each edge of the other path
once. This is the same two-edge test with independent ends. The second
edge might need to **start** at a fixed corner in this test. One can
reverse it, exchanging the ends, reversing the side list and taking
the opposite bank of each side.

The short-witness argument applies to each path separately. Deleting
positions on the first path can only remove requirements on the second.
Equivalently, during the search on the first path one can maintain an
additional set of allowed routes on the second, updated by intersecting
with the crossing requirements of *every* edge on the first, including
its two end edges. Test the second path within that set upon completing
the first.

For an application, take $`H`$ to consist of four arms of $`a`$ edges
each, meeting at their common root. Pair them to form the two cycles.
This tests the possibility that both cycles have even lengths at least
$`2a+d`$. At the root it suffices to use the cyclic order in which
the ends in each pair are consecutive. Otherwise a perturbation would
give an odd number of crossings of the two closed curves. The remaining
arms are inserted in all ways by the single-edge lemma.

## Remembering more than one edge

Fix a positive integer $`k`$. Keep the entire labeled drawing of
the last $`k`$ added edges on $`H`$, or all of them if fewer have
been added. Every one of these edges intersects $`H`$, so the
planarization is connected even after older edges have been erased.
The face walks, with their starting positions and order of enumeration
ignored, give finitely many states. A label for each crossing is the
unordered pair of original edges, and the recent edges and their
internal vertices are numbered by position.

An extension starts at the current tip. It crosses each remembered
edge other than the most recent one, in addition to its prescribed
crossings on $`H`$. Use the lemma to list all insertions. If necessary
forget the oldest edge, erase the subdivision points it made on the
remaining edges and renumber. Combinatorially, upon reaching a directed
bank to be removed while walking around a face, continue with the
successor of its opposite bank. This glues the two sides of the cut.
At a crossing with an erased edge the two remaining pieces form one
segment. Once again every actual drawing gives a walk. One may keep
the earlier pairwise restrictions as well, applying them to the
routes read back on $`H`$ alone.

This extension checks more local choices exactly. A surviving walk
still need not determine a single drawing.
