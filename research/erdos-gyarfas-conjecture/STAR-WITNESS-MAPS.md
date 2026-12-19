# Separating one star from two in a finite cubic graph

Research for [Erdős #64](https://www.erdosproblems.com/64), 12 December
2026. This is a written obstruction to a proposed proof method. All
examples have a power-of-two cycle. No solution or priority claim.

## Statement

Call a power of two at least four dyadic. In contracting an edge set,
identify each of its connected components and discard loops and
parallel copies. A full star consists of the three edges incident to
one vertex. A turn consists of two incident edges.

For each power of two $`S\ge8`$ there are arbitrarily large finite
connected simple cubic graphs with these properties.

1. The girth is $S+1$. No cut of at most $S$ edges separates cycles.
   The shortest dyadic cycle has length $`2S^2`$.
2. Every turn is on a cycle of length $`P+1`$ for some dyadic
   $`P\le S^2`$. Every vertex is on an $`S^2+2`$ cycle with no chord at
   that vertex.
3. Contracting any nonempty edge set in the following list produces a
   dyadic cycle of length at most $`S^2`$.
   - Any matching of size at most $S$.
   - Any subset of the edges of a simple path of length at most $S$.
   - Any set of at most three edges, including every full star.
   - Any connected set of at most four edges.
4. There exist four edges whose contraction produces no dyadic cycle
   of length at most $`S^2`$. They consist of the four edges leaving the
   ends of one edge. There is also a **connected** five-edge failure,
   and a failure for two full stars with centers at distance $`S/2`$.
   Each of these quotients still has minimum degree at least three.

This separates successive necessary conditions up to a specified
length. In a true minimum-order counterexample all these degree-preserving
contractions must give a dyadic cycle, with no prescribed upper bound.
The examples show exactly where several bounded tests stop being
interchangeable. The [earlier four-scale maps](FOUR-SCALE-MAPS.md)
already passed the matching test but failed the single-star test.
The comparisons at two vertices are motivated by
[eg15's independent repairs and paired stars](https://github.com/1337isnot1337/solved-conjectures/blob/5e8a57d74bd8e6ede4597f4b3870627b68003e7e/research/erdos-gyarfas-conjecture/THREE-NEIGHBOR-REPAIR.md).
See the [finite arithmetic and gluing check](check_star_witness_maps.py)
and [source record](EDGE-CONTRACTION-SOURCES.md).

## A triangular map

We first build a closed surface with a triangular cell decomposition.
It may have identifications among the corners of a triangle at this
stage. We use the letters $A,B,C$ for kinds of corners. Their degrees,
counted with multiplicity, will be

```math
 L_A=S+1,\qquad L_B=2S+1,\qquad L_C=S^2+1.
```

Start with a disk having one central $B$ and $S$ inner vertices
$`A_1,\ldots,A_S`$. Take $S$ successive arcs of $S-1$ edges each on
the boundary, and one last edge to close the boundary. All boundary
vertices have kind $C$. Cone arc $i$ to $`A_i`$. Join $B$ to
all $`A_i`$ and to the $S+1$ ends of the chain of arcs. Thus each arc
contributes its fan and two triangles using $B$, $`A_i`$ and one end.
The last edge contributes a triangle with $B$. The required degrees
at $A$ and $B$ are already attained. In the whole construction every
triangle meets $A$ or $B$ and the graph on these two kinds is a
disjoint union of stars with $S$ leaves.

The polygon has $`n=S(S-1)+1`$ sides. Give each corner weight equal
to the number of triangles there. In order from the first arc's
initial vertex to the last arc's final vertex, the two ends have
weight three. There are $S$ runs of $S-2$ twos, separated by $S-1$
fours. Set

```math
 q=(n-3)/2=(S/2)(S-1)-1.
```

This is odd. The first and last $q$ corners each have total weight
$`W=S^2-3`$. Indeed the first group contains the initial three,
$`S/2-1`$ full runs each followed by a four, and $S-3$ twos. The
remaining central weights are 2,4,2.

Inside each of the two groups, glue the $q-1$ sides between consecutive
corners in consecutive pairs, matching the boundary directions. Each
pair identifies three successive corners. Thus all corners of a group
are identified. The five sides still available have successive starting
weights $`W,2,4,2,W`$. Use four copies. Number those remaining sides
$`5i+j`$ in copy $i$, with $`0\le i\le3`$ and $`0\le j\le4`$, starting
at the first $W$. Glue the following pairs reversing boundary directions.

```text
(0,5) (1,10) (2,14) (3,17) (4,16)
(6,15) (7,19) (8,12) (9,11) (13,18)
```

For clarity the classes of initial corners in the four copies have
the following common labels.

```text
0 1 2 3 4
1 0 7 8 9
2 1 9 8 3
7 0 4 3 8
```

Each class contains one $W$ and either a four or two twos, giving
weight $`S^2+1`$. The gluing is connected. It gives a closed surface
since the corner links are intervals joined at their ends in pairs,
with a single resulting circle per equivalence class. Orientability
is unnecessary. In particular, all the $C$ degrees are as required.

## Passing to a simple map

The Euler characteristic is negative by summing six minus the
degrees. Take a connected orientable double cover if necessary.
The universal cover is a plane, and the deck group of this orientable
surface is residually finite. To recall the standard argument, a
closed orientable surface of genus $`g\ge2`$ admits the usual
[polygon description](https://pi.math.cornell.edu/~hatcher/AT/ATch1.pdf)
with $4g$ sides and one vertex. Use a regular hyperbolic polygon with
angles $`\pi/(2g)`$. Its side pairings give a hyperbolic metric, since
the angles at the one vertex total $`2\pi`$. The universal covering
metric is complete and simply connected of curvature $-1$, so is the
hyperbolic plane. The deck group is finitely generated and linear by
the hyperboloid model. Apply
[Mal'cev's theorem](https://www.math.mcgill.ca/~bnica/threetheorems.pdf).
This metric serves only to obtain the covering facts.

Let $T$ be the lifted triangular map. It is simple. In fact for a disk
with boundary walk of length $l$ the triangulation count gives

```math
 \sum_{\partial}(4-d_{\rm disk})+
 \sum_{\rm int}(6-d_{\rm disk})=6
```

for a simple boundary, counting incidences also for a loop or a
two-edge boundary. Either of the latter would bound a finite disk by
local finiteness and the plane topology. Each boundary corner contributes
at most two and all interior contributions are negative. This is
impossible for $`l\le2`$. The same formula gives that every three-cycle
is facial and every four-cycle has a diagonal, since an interior vertex
would contribute at most $`5-S\le-3`$. Two faces with the same three
corners are impossible.

Let $X$ be the ordinary plane dual. For any arbitrarily large
$`R\ge100S^2`$ take a finite quotient with displacement greater
than $R$ on the combined graph of $T$, $X$ and the incidences of a
triangle with its corners. The [finite-cover argument](FOUR-SCALE-MAPS.md#passing-to-finite-regular-covers)
applies directly. For one representative per vertex orbit exclude the
finitely many nonidentity elements moving it by at most $R$ in a
finite-index normal subgroup. Normality gives this displacement at
all vertices. Hence subgraphs of diameter at most $R$ project
injectively on vertices and cycles of length at most $R$ lift closed.
As $R$ increases the orders are unbounded. Write $G$ for the resulting
finite simple cubic dual. We use the plane calculation for all local
questions below.

In particular the cycle around a vertex of $T$ is induced in $X$.
Indeed any two of its triangles sharing a side must share a side at
that vertex. The same holds in $G$. To justify the cut assertion in
the statement, the [short dual cycle proof](FOUR-SCALE-MAPS.md#short-dual-cycles-and-edge-cuts)
uses just the disk formula and minimum degree $S+1$ in $T$. In brief,
a dual cutting cycle of length at most $S$ cannot enclose a vertex.
Otherwise successively trim off boundary triangles at vertices of
disk degree two. The remaining boundary has degrees at least three
in the disk, so length at least $`6+(S-5)=S+1`$. A polygon with no
interior vertex has a tree of triangles on its inside. A cut of size
at most $S$ decomposes in the triangulation into such cycles, as all
degrees in the dual cut are even. Each cuts off a tree in $G$. A pair
of surviving cycles lies outside each tree and hence on the same side
of the sum of these cuts modulo two. This proves the assertion.

## Short cycles and their turns

A simple cycle in the plane dual bounds a finite disk of faces. The
enclosed face centers induce a connected simple planar graph in $T$.
If there are $f$ centers, with $e$ edges between them, the length is

```math
 \sum_{\rm centers} L_i-2e.
```

If there is a center of kind $C$ and at least one other, the length
exceeds $`S^2+4`$. For $f=2$ subtract two. For $`f\ge3`$ use
$`e\le3f-6`$ and each other face contributes at least $S+1$ before
the subtraction. A single $C$ face has length $`S^2+1`$.

If all centers have kinds $A,B$, the possible sets are one $A$ or
one $B$ together with $t$ of its leaves, $`0\le t\le S`$. Indeed the
subgraph on those kinds is a disjoint union of stars, also in the
universal cover since each star lifts to separate copies. Conversely
any such subset is a disk. Faces corresponding to two different
leaves are disjoint, since two faces at one cubic vertex have a
shared edge. Each leaf face meets its central face along one edge.
The boundary lengths in this case are

```math
 S+1,\qquad 2S+1+t(S-1).
```

This proves the girth assertion. For $`P\le S^2`$ dyadic, we have the
following complete list of possible shifts in the range zero to four.

| Shift $j$ | Possible cycles of length $P+j$ |
| --- | --- |
| 0 | None |
| 1 | Single faces of the three kinds |
| 2 | One $B$ and all but one of its $A$ leaves, giving $`S^2+2`$ |
| 3 or 4 | None |

For the arithmetic, $P$ must be at least $S$ by girth. Reducing the
star expression modulo $S$ gives $`t\equiv1-j\pmod S`$. For $j=0$
this gives length $3S$. For $j=1$ the choices are 0 and $S$, of which
the latter puts $P$ above the bound. The next three shifts give
$`P=S^2,S(S-1),S(S-2)`$ respectively. Only the first is dyadic.
All these local lists pass to $G$ by the displacement bound. Two
adjacent $C$ faces exist along any of the original polygon sides,
and their common edge is their entire intersection apart from its
ends. Their union gives a boundary of length $`2S^2`$. This proves the
shortest dyadic claim.

The face at any turn gives shift one. For shift two, take a triangle
$v$ of $T$, regarded also as a vertex of $G$. Choose a star with one
leaf omitted so that precisely one corner of $v$ is selected. At a
triangle with both $A$ and $B$, omit that $A$. If it has only $A$ among
these kinds, include that $A$. If it has only $B$, any omission works.
The resulting boundary passes through $v$.

We verify that it has no chord at $v$. Write the three corners as
$z,x,y$, with $z$ selected. A chord there would cross $xy$ to the
other triangle, with another selected corner $z'$. If $z$ and $z'$ are
adjacent then $`z,z',x,y`$ form a complete graph. This is impossible
since all its triangles would be facial and the degrees would be three.
Otherwise $z,z'$ are two leaves. Their common neighbors include $x,y$
and the selected center, three distinct vertices. Any two common
neighbors of a nonadjacent pair are adjacent by the four-cycle rule.
Again there would be a complete graph on four vertices. This proves
the required clean passage.

## Contractions that always work

Mark in $T$ the edges corresponding to the contracted set $M$ of $G$,
working in the finite quotient. Suppose $`\lvert M\rvert\le S`$ and
some face of $G$ has just one marked boundary edge. Its boundary
contracts to a simple dyadic cycle. Here is why there is no additional
identification even if $M$ is not a matching.

There is no path of length less than $S$ between distinct boundary
vertices that leaves that face and misses its boundary internally.
Otherwise lift the path together with the face. Of the two disks
obtained by closing this path along a boundary arc, take the one
excluding the given face. If it encloses $f$ faces then the boundary
arc has at most $f$ edges, since each of the enclosed faces shares
at most one edge with the given face. The path length is at least
$`f(S+1)-2e-f=fS-2e`$. This is at least $S$ for $f=1,2$, and for
$`f\ge3`$ by the same planar estimate. Any additional identification
would need such a path in the at most $S-1$ other marked edges.

Suppose now that no face is marked once. The nonempty marked graph
in the triangulation has minimum degree at least two on its support.
Take a simple cycle of length $l$ in it. As above it bounds a
triangulated polygon with no interior vertex. The $l$ marks are the
cut leaving a tree $U$ of $l-2$ vertices of $G$. In particular the
cut includes two edges at a leaf, or three at the sole vertex.
This is impossible for a matching.

Nor can that cut be a subset of a simple path $Q$ of length at most
$S$. A sole vertex is immediate. Otherwise $Q$ meets every leaf of
$U$. If it has an excursion between distinct sites of $U$, using no
tree edge and with interior off $U$, the excursion uses exactly two
cut edges and has length at most $`2+S-l`$. Closing it inside the
tree adds at most $l-3$ edges, contradicting girth. Consequently
$Q$ contains the whole tree spanning its leaves. At each leaf this
would put three edges in $Q$.

With three or fewer marks the only remaining case is a triangle,
giving one full star. Contract it using the clean shift-two cycle
at its center. With four marks and no singleton, the marked graph
must be a four-cycle, since a simple graph with four edges and
minimum degree two on its support has this form. Its cut leaves the
ends of a single edge, so it is disconnected by the girth bound.
This proves all the positive contraction claims.

## Three failures

A simple dyadic cycle in a quotient lifts to a simple cycle. Use
the actual entering and leaving edges at each contracted point, then
the tree path between their attachments, of length zero if the
attachments agree. Each contracted point occurs at most once. In
particular, all original vertices of a contracted component on the
lift must belong to this one restoring path. This last restriction
is important when a candidate boundary has a chord.

**Four edges.** Around one $B$ face, the contacts with the $S$ leaves
are disjoint single edges. Take a boundary edge $uv$ strictly between
two consecutive contacts, with one contact at $u$ and the other at $v$.
Such a gap of one edge exists between successive fans. Contract just
the four edges leaving $`\{u,v\}`$ into two separate points. A lift
restores at most four edges and an even number, since the marked edges
are a cut. By the table the only possible case up to $`P=S^2`$ is
shift two.

A shift-two boundary meeting either $u$ or $v$ must use this central
$B$ face. Each endpoint has just the central $B$, its own $A$ and a
$C$ incident, and a selected $A$ requires its own $B$. Thus the
boundary contains both $u,v$ and uses $uv$. It also includes all
vertices of the central face. At least one of the two indicated leaves
is selected. Its contact is then a chord of the boundary. That chord
is contracted, identifying two boundary vertices without traversing
it, which is impossible in a lift.

**Five connected edges.** This time take $uv$ to be a contact itself
and contract the entire tree of five edges incident to $u$ or $v$.
The two attachments are leaves, at distance zero, two or three in
this tree. Shift two is again the only possibility, requiring a cycle
through exactly one center. Every shift-two boundary through either
center includes both, as before.

**Two separated stars.** On one $A$ face take two vertices away from
its contact, separated on that face by $S/2$ edges. The other arc is
longer and a shorter path would violate girth, so this is also their
graph distance. Contract the two full stars separately. Each restores
zero or two edges. A shift-two lift must contain exactly one center.
But either center is incident just to this $A$ and two $C$ faces,
so a shift-two boundary meeting either uses this $A$ leaf and passes
through both. This proves the last failure.

All three contractions preserve minimum degree at least three. In
the first, outside vertices cannot have two neighbors in one collapsed
three-vertex tree, and the only edge between the two trees is $uv$.
In the second there is no extra internal edge and no external double
attachment, since the tree diameter is three and girth is at least
nine. In the last, the stars have no edge between them and there is
no external double attachment to either. Each collapsed point has at
least three distinct neighbors.

## Checks and scope

Run `python3 research/erdos-gyarfas-conjecture/check_star_witness_maps.py`
from the repository root. It builds the triangular disk and checks the
corner sums under every side identification for $S$ equal to 8, 16,
32, 64 and 128. At $S=8$ it enumerates all 264 cycles in the subgraph
of a central face and its eight leaves, finds eight shift-two cycles
and checks the local projections. The planar arguments handle cycles
outside this subgraph, and the existence of the finite covers is
proved above. The script does not construct a large finite cover.

This is an author calculation, without independent review or Lean.
The first dyadic length is only twice the largest power used in
the tests. The construction does not rule out using unrelated larger
powers after contraction, or a proof combining the four-edge test
with further reductions.
