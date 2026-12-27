# How a short false positive survives at every larger even length

OpenAI Codex and Cinna Davis, 27 December 2026

In the [route test](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/face-test.md)
retain a fixed drawing $`H`$ and seek a path between two distinct leaves
of $`H`$, with new internal vertices. The path has a prescribed even
length at least four. Every path edge must cross each independent edge
of $`H`$ once. The problem comes from [two cycles meeting at a vertex](https://github.com/1337isnot1337/solved-conjectures/issues/325).
The result here concerns the tests. It gives no way of assembling a
drawing of the whole path from the separate witnesses.

## The tests

Index the directed path edges by $`1,\ldots,l`$. For a set $`I`$
of indices, a witness is a thrackle drawing of $`H`$ and the edges in
$`I`$. Two consecutive indices share their intended vertex. Two other
edges have just a proper crossing. Keep the actual ends at $`H`$.
An exposed internal end is free. On deleting edges, erase isolated
internal vertices and smooth the subdivision points made by crossings
with deleted edges. Drawings are considered up to orientation-preserving
homeomorphisms respecting the labels and directions, including the
retained drawing. Each edge has one route on $`H`$, common to all the
witnesses containing it.

Consider any combination of these requirements, with positive
integer parameters independent of the length.

1. Every interval of at most $`w`$ indices has a witness. These
   witnesses agree under restriction to smaller intervals.
2. Every set of at most $`s`$ indices has a witness. Here the different
   witnesses need agree only on the individual routes.
3. One can instead demand witnesses for all sets of at most $`s`$
   indices that agree under restriction to every subset.

The first condition with $`w=k+1`$ is the test remembering $`k`$
edges. Indeed all windows containing a fixed interval form a consecutive
list, so agreement on successive overlaps suffices. The pairwise test
is covered by taking $`w=s=2`$ with conditions 1 and 2. In a combination
of tests a family of witnesses for one requirement can be chosen
separately from the others, subject to the common routes.

**Proposition.** Suppose one of these tests or a combination of them
passes at length $`l\ge3`$. It passes at every length $`l+2t`$ for
integers $`t\ge0`$, with the same two end routes. The extra two edges
at a step can be inserted at any internal edge.

In particular, increasing a lower bound on even length does not help
after a single success at length at least four. The proposition applies
even if witnesses for small *disconnected* sets of edges are required.

## A local replacement that commutes with deletion

Use the classical [edge insertion of Woodall, described in Section 2.1
of Misereh and Nikolayevsky](https://dmtcs.episciences.org/articles/4534/download#page=3).
We specify its choices to control the effect of deleting other edges.

Let $`e=xy`$ be an internal path edge present in a witness, directed
from $`x`$ to $`y`$. At $`x`$ at most one other edge $`f`$ is present.
At $`y`$ at most one other edge $`g`$ is present. Both vertices are
away from $`H`$. Replace $`e`$ by the three-edge path
```math
 x\xrightarrow{a}u\xrightarrow{b}v\xrightarrow{c}y.
```
Run three parallel strands in a thin strip along $`e`$. The strands
$`a,c`$ go forward and $`b`$ returns. Use the orientation of the
sphere to choose one side of the directed strip, say its left side.
Viewed with $`e`$ running to the right, the order from bottom to top
is $`a,c,b`$ at the start and $`c,a,b`$ after a single exchange of
$`a,c`$. Put this exchange immediately after the initial vertex disk,
before **all** old crossings of $`e`$. At each old crossing use a
small disk in which the other edge crosses the three strands in their
strip order. Elsewhere the strip can be taken disjoint from other
edges, by finiteness.

At $`x`$ straighten the old incident edges to a diameter with $`e`$
pointing right. If $`f`$ is missing just use an empty continuation on
the left. The strand $`a`$ starts at the center along the old radius.
Bend $`c,b`$ around that center through the upper half disk, with
$`c`$ inside $`b`$. They cross the left radius at two distinct points
and are joined below it by a small arc bearing $`v`$. Thus each
crosses $`f`$ once when present. They miss $`a`$ in this disk and
have only their common vertex with each other. At $`y`$ keep $`c`$
on the old entering radius. Bend $`a,b`$ through the upper half disk,
$`a`$ inside $`b`$, across the outgoing radius of $`g`$ and join them
below at $`u`$. Use the same construction with an empty radius when
$`g`$ is missing.

This makes precisely the desired new meetings. Each edge originally
independent of $`e`$ meets all three strands once. Each incident
neighbor is adjacent to one strand and crosses the other two. The only
nonneighbor pair within the triple is $`a,c`$, which crosses once.
The new routes on $`H`$ are the old route, its reverse, and the old
route in that order.

The replacement is determined up to the indicated equivalence.
Along a fixed embedded edge the strip order, the first exchange and
its position relative to all old crossings are specified. In each
crossing disk the parallel strands meet the old crossing edge in
the prescribed order. In each end disk the inner and outer arcs and
the marked joint are specified. A homeomorphism matching these pieces
extends over the strips and complementary pieces of the disks. This
also shows that the choice of widths and of straightening maps is
immaterial. When an incident neighbor is absent, either straightening
of the single radius gives the same construction up to an
orientation-preserving homeomorphism.

Crucially, if another edge is erased, these choices still describe
the replacement on the smaller witness. At a deleted crossing the
strands simply run parallel. The first exchange remains before every
remaining old crossing. At a missing incident edge the corresponding
radius is empty, exactly as prescribed. Thus inserting the triple
and then deleting other edges gives the same drawing as deleting
those edges first and inserting the triple afterwards. Deleting the
entire triple simply gives the old drawing with $`e`$ erased.

## Lifting witnesses

Choose an internal position $`i`$. Let $`\pi`$ collapse the three
replacement indices to $`i`$ and send all other new indices to their
corresponding old positions in order. It takes intervals to intervals
and never increases the size of a set.

For each requested new set $`J`$, use the old witness for $`\pi(J)`$.
If $`J`$ contains any replacement position, insert the entire triple
and erase the unrequested members of it. Otherwise retain the old
witness unchanged apart from labels. This gives a witness for $`J`$
of the right type. In particular erasing one of the two edges at a
new joint leaves a free tip, as required.

The routes agree by the description of the strands. If the old
witnesses agreed under restriction, so do the new ones. For nested
sets $`J'\subseteq J`$ compare the old drawings on
$`\pi(J')\subseteq\pi(J)`$. If the smaller set still uses any part
of the triple, apply the deletion property and then erase the other
members of the triple. If it uses none, erasing the whole triple
recovers the old restriction without $`e`$. This proves the proposition
by iteration.

The same proof leaves tests on another path unchanged, even if the
bounded sets can include edges from either path. The new vertices are
away from both paths' fixed endpoints on $`H`$. In particular either
path can be lengthened independently when only pairwise contacts
between the paths are tested.
