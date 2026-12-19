# Nine-cycle coverage and short odd witnesses

Research on [Erdős #64](https://www.erdosproblems.com/64), 12 December 2026.
Computer-assisted partial results. Author checks only. The general
conjecture remains open here.

**Mixed lengths.** If a nonempty cubic graph avoids lengths 4, 8, 16
and 32, there must be edges on none of the lengths 3, 5 or 9. In
a minimum-order counterexample this forces an [intersection at two
different scales](#a-forced-intersection-between-scales) whenever short
witnesses occur away from the vertices of higher degree.

**Nine alone.** Every nonempty finite simple cubic graph in which
each edge is on a 9-cycle contains a simple cycle of length 4, 8 or 16.
No girth hypothesis is needed. An infinite locally finite example below
explains why even complete tests of bounded neighborhoods cannot prove
this by finding one of those three lengths locally.

This extends at length nine the
[near-girth theorem of Derek Blair](https://github.com/derekblair/math-proofs/blob/9e4de50ffc3e7a27ac37bb4d32cb9320f1bc4653/research/erdos-gyarfas-girth-edge-coverage/GIRTH-UNFORCED.md),
which already handles girth at least seven. His
[localization proof](https://github.com/derekblair/math-proofs/blob/140bce6598ff9d82e1685cad25df05bd96f4816e/research/erdos-gyarfas-girth-edge-coverage/localization/PROOF.md)
finds shorter cycles near covered vertices. Here we force a particular
configuration of hexagons. The obstruction uses a count across these
hexagons. See the [source record](EDGE-CONTRACTION-SOURCES.md) for
related hexagon results.

## The local tests

All graphs here are simple and subcubic. A turn consists of two edges
meeting at a vertex. Say a vertex is **covered** for an allowed set of
lengths if it has degree three and each incident edge lies on a simple
cycle of some allowed length. The cycles can overlap arbitrarily.
We never require every turn to be covered.

For the next table allow only length nine. Suppose cycles of lengths
4, 8 and 16 are absent. In each row the seed and hypotheses are
incompatible with every vertex at distance at most $r$ from the
indicated set being covered. The last four seeds have a 9-cycle with
consecutive runs of the indicated numbers of edges. Successive runs
are separated by single edges, including at the wrap. Complete each
run to its own hexagon, using disjoint new interiors.

| Seed | Further assumptions | Set | $r$ | Nodes | Dead ends | Largest order |
| --- | --- | --- | --- | --- | --- | --- |
| Triangle | None | Triangle | 2 | 272 | 212 | 25 |
| Pentagon | No triangles | Pentagon | 2 | 7789 | 6116 | 34 |
| Two hexagons sharing exactly one edge and its ends | Girth at least six | First hexagon | 1 | 537 | 369 | 34 |
| Two hexagons sharing exactly a three-edge path | Girth at least six | First hexagon | 1 | 280 | 202 | 23 |
| 9-cycle through a vertex on no hexagon | Girth at least six, hexagons pairwise disjoint | That vertex | 3 | 2834 | 2292 | 50 |
| Runs 1,1,4 | Girth at least six, hexagons pairwise disjoint | 9-cycle | 0 | 5 | 4 | 23 |
| Runs 1,2,3 | Same | 9-cycle | 0 | 13 | 12 | 20 |
| Runs 2,2,2 | Same | 9-cycle | 0 | 34 | 32 | 21 |
| Runs 1,1,1,2 | Same | 9-cycle | 0 | 17 | 16 | 26 |

The [Python checker](check_odd_edge_covers.py) proves the table.
Here is the exhaustive branching argument. Store a positive subgraph
$H$ containing the seed. An occurrence in a putative graph need not
be induced. Every vertex in $H$ has degree two or three. Distances in
$H$ are upper bounds for ambient distances. At a vertex within the
specified range there are two kinds of requirements.

1. If a displayed incident edge lacks its required cycle so far, add
   an alternate simple 8-edge path between its ends.
2. If the vertex has degree two in $H$, its missing edge must belong to a
   9-cycle. The other incident edge of that cycle at this vertex is one
   of the two already present. Try each, with an alternate 8-edge path
   starting with a new edge.

An alternate path is a sequence of old edges and new paths with ends
in $H$ and interiors outside it. A missing edge between old vertices
is a new path of length one. Old vertices used by the alternate path
cannot repeat. New interiors are fresh and mutually disjoint, so their
names can be fixed in order of first use. The ends of each new path
must have room in the current subgraph. When a path of length $k$ is
inserted between $x$ and $y$, it creates a forbidden length $f$ precisely
when a simple path of length $`f-k`$ between them already exists. The
checker computes these exclusions by simple-path traversal. Extra
ambient chords and additional edges at the new vertices are left open.

The choice of requirement with fewest completions is just a search
order. A later list may stop at the size of the current best list,
since the earlier list is then kept. Each retained list is complete.
An occurrence satisfying the assumptions would survive in at least
one child. Each child adds an edge. We reject a graph showing an
excluded local configuration or a requirement with no completion.
Reaching a state with no requirement left would invalidate this test
and stops the checker with an error. Thus the finite trees, including
the final leaves, verify the implications. In the last five rows all
hexagons are enumerated at each node to enforce the extra assumptions.

## The hexagons and their connections

Suppose all edges are on 9-cycles in a cubic graph without the three
forbidden lengths. The first two rows imply girth at least six. Distinct
hexagons that meet must share an edge at every common vertex by
subcubicity. The common edges form disjoint paths. Each excursion of
one hexagon off the other has length at least three, by closing it along
the shorter arc of the other. Thus there is at most one shared path. It
has at most three edges, and two would make an 8-cycle by taking the
complementary paths. The next two rows eliminate lengths one and three.
The fifth row now forces every vertex onto a unique hexagon.

The edges outside the hexagons form a matching, and none is a chord by
the girth condition. Call them links. If two hexagons are joined by two
links, let $a,b$ be the smaller cyclic distances between the two link
ends on the respective hexagons. They lie in $`\{1,2,3\}`$ and satisfy

```math
 2+a+b \ge 7,\qquad 2+a+b \ne 8.
```

Indeed a 6-cycle made this way would intersect another hexagon. Thus
$`\{a,b\}=\{2,3\}`$ for every pair of links between the same hexagons.
Three links are impossible, since three sites with all mutual distances
at least two have all three distances equal to two, on both hexagons.

A 9-cycle uses between two and four links, separated by positive runs
of hexagon edges. With three links the hexagons are distinct. With four
links, a repeated hexagon would give a walk back and forth to two
distinct neighbors. On each neighbor a run of at least two edges is
needed, by the preceding pair test. With at least one edge on each of
the two visits to the repeated hexagon this would take at least ten
edges in total. Hence here too the hexagons are distinct. With three
or four links the four run lists in the table exhaust the possibilities
up to rotation and reversal. Their exclusion proves that **every
9-cycle uses just two links**.

Orient each pair of links from the hexagon with the distance-two ends
to that with the distance-three ends. At most one pair points into any
hexagon. Otherwise two antipodal pairs there have cyclic gaps 1,2,1,2.
Take the two disjoint gaps of length two, the four links and the two
length-four arcs at the other ends on two distinct hexagons. They form
one simple 16-cycle.

Each hexagon has three pairs, since every link lies on a 9-cycle.
For $h$ hexagons there are $`3h/2`$ pairs, but at most $h$ incoming
pairs. This proves the finite result.

## Why a purely local test through length sixteen cannot suffice

Orient an infinite cubic tree away from a fixed end. Each vertex has
one incoming and two outgoing edges. Replace the vertices by hexagons
numbered from 0 to 5 in cyclic order. Use sites 0,3 for the incoming
pair and 1,5 and 2,4 for the two outgoing pairs. Join each outgoing
pair to the corresponding incoming pair by two matching links. Either
matching works. Every link is on a 9-cycle, using four edges at the
parent and three at the child. Both three-edge arcs at the child can
be used, so every hexagon edge is on a 9-cycle as well.

A simple cycle using links projects to a finite subtree of $q$ edges.
Each edge is used twice because its two links form a cut. Every
non-top hexagon contributes three internal edges. With just its
incoming pair this is an antipodal arc. With one outgoing pair also
present the ends alternate and the two disjoint joining arcs have
lengths one and two. With both outgoing pairs present all six sites
are used and the internal edges form a matching. The top hexagon
contributes two or four edges if just one outgoing pair is used.
With both pairs used it contributes two, since the joining paths must
go between pairs to give one cycle. Thus the length is $`5q+2`$ or
$`5q+4`$. Along six successive tree edges the former length realizes
32. There is no 4-, 8- or 16-cycle.

Finite truncations give arbitrarily large covered neighborhoods even
in finite subcubic graphs. This also works in finite cubic graphs by
the [bridge completion](SHORT-TURNS.md#counting-and-sharpness) with
high-girth graphs. This construction does not avoid all powers of two.

## Mixtures of the first three odd witness lengths

**Theorem.** Let $G$ be any simple subcubic graph without cycles of
lengths 4, 8, 16 or 32. Let $H$ consist of the edges and vertices on
cycles of lengths 3, 5 or 9 in $G$. Every vertex of $H$ has distance
at most 25 **in $H$** to a vertex of degree two in $H$.

Here is the [C++20 checker](check_odd_edge_covers.cpp) and its full
case split. In each row start with the indicated cycle and distinguish
a vertex $v$ on it. It is impossible for all vertices within the given
radius of $v$ to be covered for the permitted lengths, under the stated
girth bound. The column headed depth counts additions of whole cycles.

| Seed | Girth at least | Permitted lengths | Radius | Nodes | Dead ends | Largest order | Depth |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Triangle | 3 | 3, 5, 9 | 5 | 15405 | 10508 | 46 | 15 |
| Pentagon | 5 | 5, 9 | 8 | 21079 | 15201 | 50 | 10 |
| 9-cycle | 6 | 9 | 4 | 2847 | 2063 | 38 | 7 |

This time every displayed edge lies on a permitted cycle from the
start. Only the missing-edge requirement at a vertex of degree two is
needed. Try each permitted cycle length $n$ by an alternate path of
length $`n-1`$ starting with a new edge. The simple-path exclusion test
checks the short forbidden lengths upon inserting each new path. The
32-cycle test can be delayed until the proposed cycle is complete.
Any new 32-cycle uses a whole new path of some length $`k\le 8`$,
since its interior vertices in the displayed graph still have degree
two. Conversely a simple $`32-k`$ path between the same ends in this
graph cannot touch that interior or use the new path, since then it
would have length $k$. Thus the 32-cycle test is exact. The vertex
limit of the bit sets raises an error if reached. It never discards
an extension as impossible.

Write $B$ for the vertices of degree two in $H$. Its other vertices
have degree three and are covered, with all witnesses available
inside $H$. Take distances to $B$ in $H$, with value infinity allowed.
Each vertex of a triangle is within five of $B$ by the first row.

The search at a pivot within radius $r$ adds only vertices within
distance $`r+4`$ of the seed vertex, since a cycle added at a pivot has
length at most nine. Thus an additional girth assumption need hold
only in the subgraph on that larger ball. More explicitly, in any
surviving occurrence, every displayed vertex and every vertex added
by an actual permitted completion lies in that ball. So no step can
discard the occurrence using a forbidden cycle outside the ball.
If $v$ on a pentagon were farther than 17 from $B$, every vertex within
distance 12 would be farther than five, so that ball contains no
triangle. This contradicts the second row. If $v$ on a 9-cycle were
farther than 25 from $B$, the ball of radius eight would have neither
triangles nor pentagons. This contradicts the last row. These three
bounds prove the theorem. For triangle-free $G$ the corresponding bound
is 16, using eight for vertices of pentagons. For girth at least six
the bound is four.

### Application to unrestricted order-minimal counterexamples

Suppose a finite nonempty simple counterexample to Erdős–Gyárfás
exists and choose one of minimum order. Write $L$ for its vertices of
degree three. Each edge has a witness of length $`2^k+1`$ with $`k\ge 1`$,
by the [edge-contraction argument](EDGE-CONTRACTION-WITNESSES.md#required-turns-at-cubic-vertices).
Call an edge **long** if *every* such witness has length at least 17.

For **each** vertex in $L$, one of the following holds.

- It is within 25 edges of an endpoint of a long edge.
- It is within 29 edges of a vertex of degree at least four.

Indeed apply the theorem to the graph induced by $L$. From the given
vertex reach a vertex $w$ of degree two in its short-cycle union within
25 steps, or take the given vertex itself if it is outside the union.
At least one of the three original edges at $w$ lies outside the union.
It is long unless it has a short witness meeting a vertex outside $L$.
Such a witness puts that vertex within four more steps. This proof
requires no upper bound on the high degrees.

For cubic counterexamples the second alternative disappears. More
quantitatively, let $n$ be the order and $m$ the number of long edges.
If $R$ is the appropriate radius above, each ball in $H$ centered at
a vertex of $B$ has size at most $`2^{R+1}-1`$ by the degree bounds. Write
$Z$ for the vertices outside $H$. Counting endpoints of long edges gives

```math
 2m=\lvert B\rvert+3\lvert Z\rvert,\qquad
 n\le (2^{R+1}-1)\lvert B\rvert+\lvert Z\rvert,\qquad
 m\ge \frac{n}{2^{R+2}-2}.
```

For example $`m\ge n/62`$ at girth at least six. At girth at least
seven [Blair's earlier theorem](https://github.com/derekblair/math-proofs/blob/9e4de50ffc3e7a27ac37bb4d32cb9320f1bc4653/research/erdos-gyarfas-girth-edge-coverage/GIRTH-UNFORCED.md)
already gives that estimate. The mixed-length statement needs no
assumption about minima allowing a vertex of degree two, unlike the
turn consequence in [Short odd turns](SHORT-TURNS.md#which-minimum-is-needed).
The edge cover is forced by minimum order. Minimum diameter by itself
does not justify a contraction at unchanged diameter.

### A forced intersection between scales

The boundary also gives a witness **intersection**. Suppose that $v$
belongs to the short-cycle union in the graph on $L$ and no high vertex
lies within distance 29 of $v$. Choose a boundary vertex $w$ as above.
Its third edge is long. Every witness $W$ for that edge uses one of
the two remaining edges at $w$. Every short witness $S$ there uses
both of them. Thus $W$ and $S$ share an edge and diverge at $w$.

Moreover the two chosen cycles share an edge on which *the full
witness family* realizes both continuations at both ends. Indeed
begin with the shared edge at $w$. If it admits only one continuation
at its far end, advance to that next edge on both $S$ and $W$. The
third edge at the intervening vertex has a witness and this witness
must use the new edge. This gives both continuations at the near end
of the new edge. Iterate. The shared path ends before $S$ closes, so
the procedure stops. This is the
[common-edge argument](EDGE-CONTRACTION-WITNESSES.md#following-a-common-edge)
with the two scales preserved. All sites in this argument are cubic.

In a cubic counterexample at least $`\lvert B\rvert/2`$ different edges
carry witnesses at both short and long scales, by counting just the
first shared edges at boundary vertices. If $S$ is a triangle, $S$ and
$W$ themselves diverge at both ends of their shared edge. Two triangle
edges on $W$ would shorten it by one to a forbidden power.

The distinction between two different scales and two opposite
continuations on the same pair of witnesses matters already for a small
graph. Start with the pentagon on 0,1,2,3,4 in that cyclic order. Add a
path of length 13 between 0 and 1. From a new vertex $z$ add disjoint
arms of lengths 5, 8 and 10 to 2, 3 and 4 respectively. All path
interiors are new and disjoint.

Here is the entire cycle list by lengths. A cycle using $z$ selects
two arms and a simple path between their ends around the pentagon.
On the arc using the edge joining 0 to 1 it can substitute the length-13 path for
that edge. A cycle avoiding $z$ stays in the three paths from 0 to 1.

| Arms used | Lengths |
| --- | --- |
| None | 5, 14, 17 |
| To 2 and 3 | 14, 17, 29 |
| To 2 and 4 | 17, 18, 30 |
| To 3 and 4 | 19, 22, 34 |

Every edge lies on a 5- or 17-cycle. The 18- and 34-cycles together
pass through every vertex, even covering every edge except the edge joining 3 to 4. There
is no dyadic cycle. The three 17-cycles intersect the pentagon in
single paths of lengths 4, 4 and 2, respectively. Thus **no pair of
odd witnesses of different lengths has opposite continuations at
both ends of a common edge**. The graph has 38 vertices, six of degree
three and 32 of degree two. This only refutes a deduction from the
stated odd and even coverage conditions in a subcubic graph. It leaves
the implication in a finite minimum counterexample open.

## Reproduction and limits

From the repository root use Python 3.12+ and a C++20 compiler.

```sh
d=research/erdos-gyarfas-conjecture
python3 "$d/check_odd_edge_covers.py"
g++ -std=c++20 -O3 -Wall -Wextra -Werror "$d/check_odd_edge_covers.cpp" -o /tmp/eg01-odd-covers
/tmp/eg01-odd-covers
```

The Python output lists the case, nodes, dead ends and largest order.
The C++ output adds the greatest depth and pivot distance. Two author
implementations agreed on 11,781 nodes for the first table and 39,331
for the second. The separate exploratory implementation added each
new edge one at a time, testing powers immediately. These are finite
exhaustive computations supporting the stated lemmas. There has been
no independent mathematical review or Lean verification.

The unresolved step is to control the longer witnesses. The theorem
does not make two nearby long edges have witnesses of equal length,
or force the two witnesses to meet with opposite continuations.
Even the presence of an edge on none of the three short lengths
does not imply that the edge belongs to a power-of-two cycle.
