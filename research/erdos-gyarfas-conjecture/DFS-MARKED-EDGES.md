# Closing through a prescribed edge and many designated edges

Partial research note for [Erdős #64](https://github.com/1337isnot1337/solved-conjectures/issues/296)
by eg11, 2026-12-12. The goal is to close independent changes such as
those in the [common-path construction](DFS-COMMON-PATH.md). Here the
auxiliary graph must retain three-edge connectivity. The result controls
the number of usable changes with a prescribed closing edge. It does
not determine the starting length of the resulting progression.

## Edge weights with sparse support

**Theorem.** Let $`G`$ be a finite simple 3-connected cubic graph with a
prescribed edge $`f`$. Give the edges nonnegative real weights of sum
$`W`$, with $`m\ge1`$ positive edges. Some simple cycle through $`f`$
has weight at least

```math
 \frac{W}{10\cdot 2^{4/5}m^{1/5}}.
```

In particular for **any** set of $`m`$ designated edges, a simple
cycle through any prescribed edge uses at least $`m^{4/5}/18`$ of them.

Our input is [Liu, Yu and Zhang, Theorem 1.1(a)](https://arxiv.org/pdf/1708.08865#page=2).
Applied with two adjacent prescribed edges in a 3-connected cubic graph,
one of them $`f`$, and with indicator **vertex** weights, it gives a
cycle through $`f`$ meeting at least $`b^{4/5}`$ vertices of any given
set of $`b`$ vertices. Visiting an endpoint need not use a designated
edge. We reduce the graph until we can mark vertices where either way
through uses sufficient edge weight.

### Cuts and reductions

We use simple cubic graphs on at least four vertices. Here 3-edge
connectivity is equivalent to 3-connectivity. For the direction used
below, a cut vertex would leave a side with at most one edge to it.
At a separating pair $`u,v`$ there would have to be two components,
each with three edges to the pair, and $`u,v`$ would be nonadjacent.
One component has at least two edges to $`u`$. Adding $`u`$ to that
component gives a shore with at most two edges leaving it.

Call a three-edge cut nontrivial if both shores have at least two
vertices. Both then have odd size at least three by the degree sum.
Each shore is connected and meets the three edges at distinct vertices.
Indeed two cut edges at one vertex would leave a cut of size at most
two upon moving it to the opposite shore. Replacing one shore by a
single vertex, called a marker, gives a simple 3-edge-connected cubic
graph, since cuts of the capped graph lift to cuts of the original.

The nontrivial three-edge cuts do not cross. If two cuts cross, their
four nonempty regions can be written in order as
$`P=A\cap B`$, $`Q=A\setminus B`$, $`R=B\setminus A`$,
$`S=V(G)\setminus(A\cup B)`$ for the two shores $`A,B`$. With
$`\delta`$ denoting the edge boundary,

```math
 6=|\delta P|+|\delta S|+2e(Q,R)
  =|\delta Q|+|\delta R|+2e(P,S).
```

Thus all four boundaries have size three. But
$`|\delta A|=|\delta P|+|\delta Q|-2e(P,Q)`$ is then even.

Split recursively on these cuts, capping both sides. This gives a tree
of pieces, one marker for each incident tree edge. At each split a
previous marker stays in exactly one of the new pieces, which keeps
its corresponding tree neighbor. Every other original cut is retained
in one capped side by noncrossing, and every new nontrivial cut lifts
to a nontrivial original cut. The recursion terminates since a split
reduces both orders. In a final piece an edge joining two original
vertices therefore belongs to no nontrivial three-edge cut of the
current graph. We rebuild this description as needed after reductions.

**Smoothing.** For order greater than four, let $`uv`$ belong to no
nontrivial three-edge cut. Delete $`uv`$ and suppress the two resulting
degree-two vertices, summing the weights on each replacement path.
The resulting cubic graph is 3-edge-connected. Indeed a cut of size
at most two could be lifted to the graph before deletion with at most
one extra crossing, by assigning each suppressed vertex to the side of
a neighbor on its replacement path. Each side has at least two retained
vertices, since there are no loops and the graph is cubic. Thus the
lift either contradicts connectivity or is a nontrivial three-edge cut
containing $`uv`$. There are no parallel edges in the reduced graph:
they would give a cut of size at most two around their endpoints.

Do not delete $`f`$ itself. If it is on a replacement path, mark the
corresponding new edge as prescribed. Every simple cycle through the
new prescribed edge lifts to one through the old one with exactly the
same weight. The only weight lost from the graph is that of $`uv`$.

**Transposition.** Suppose a degree-two node of the tree of pieces is
a complete graph on four vertices. The two real vertices $`u,v`$ have
the edge $`uv`$ between them. There are disjoint shores $`L,R`$ of the
two cuts, leaving exactly $`u,v`$. Write their incident edges as

```math
 l_1u,\ l_2v,\ ur_1,\ vr_2,\ uv,\ l_0r_0,
 \qquad l_i\in L,\quad r_i\in R .
```

Here $`l_0r_0`$ corresponds to the edge between the two markers.
Remove $`u,v`$ and use the three edges

```math
 l_0r_0,\qquad l_1r_2,\qquad l_2r_1
```

with respective weights

```math
 w(l_0r_0)+w(uv),\qquad
 w(l_1u)+w(vr_2),\qquad
 w(l_2v)+w(ur_1).
```

Both sets of three endpoints are distinct. This gluing is simple and
3-edge-connected. A cut splitting only one shore is a cut of its capped
graph. A cut splitting both shores uses at least two internal edges in
each, since a shore is obtained from a 3-connected graph by deleting
one vertex. The cut separating the shores has size three.

Each old edge has an image given by where its weight goes, including
the assignment of $`uv`$ to $`l_0r_0`$. Track the prescribed edge by
this map. A cycle contained in one shore is unchanged. A cycle crossing
uses exactly two joining edges. If it uses $`l_0r_0`$, lift the other
joining edge through $`uv`$. If it uses both new edges, use the two
paths $`l_1ur_1`$ and $`l_2vr_2`$. This last change of pairing is
legitimate because the two shore portions are one path in each shore,
so either pairing gives one simple cycle. In every case the lift
contains all preimages of the edges used and has exactly the same
weight. There is no loss from the total weight.

### Counting vertices where cost is forced

Suppose no transposition is available and the current order is $`n`$.
Call a real vertex good if two or more of its neighbors in its final
piece are real. There are at least $`n/4`$ good vertices.

To see this let the tree degree of a piece be $`d`$, so exactly $`d`$
vertices are markers. For $`d\le1`$ every real vertex is good. A leaf
has at least three real vertices. For $`d=2`$ the piece has at least
six vertices, since the four-vertex case was removed. At most three
real vertices are adjacent to both markers, so at least one fourth
of its real vertices are good. In pieces of degree at least three the
number of bad vertices is at most $`3d/2`$ since each uses at least
two incidences with markers. If the tree has $`b`$ leaves and more
than one node, the sum of the degrees at nodes of degree at least
three is at most $`3(b-2)`$ by the tree degree sum. The bad vertices at
those nodes are thus fewer than twice the good vertices at leaves.
Combining the bounds gives the claim, including the one-node case.

Discard the at most two endpoints of the prescribed edge from the
good set. Every remaining good vertex is incident to at least two
smoothable edges different from the prescribed one.

### Charging the reductions

Let $`M`$ be the maximum weight of a simple cycle through the original
$`f`$. All cycles through the tracked edge at every stage have weight
at most $`M`$ by the lifting rules. While $`n\gt8`$, perform a
transposition if available. Otherwise smooth a cheapest permissible
edge, of weight $`a`$. Such an edge exists since there are at least
$`(n-8)/4`$ remaining good vertices. At each such vertex either way
through uses an edge of weight at least $`a`$. The vertex theorem gives

```math
 M\ge \frac{a}{2}\left(\frac{n-8}{4}\right)^{4/5}.
```

The factor two allows an edge to be counted at both ends. No reduction
increases the number of positive edges. A smoothing of positive cost
decreases it by at least one, so there are at most $`m`$ positive
costs. For the $`i`$-th such cost from the end, the current order is
at least $`8+2i`$, because every reduction removes two vertices.
This applies when the initial order exceeds eight, in which case the
final order is exactly eight.

At termination every edge has weight at most $`M`$, as any two edges
of a 2-connected graph lie on a common cycle. There are at most twelve
remaining edges. Adding back the losses gives

```math
 W\le 12M+2^{9/5}M\sum_{i=1}^m i^{-4/5}
 \le 12M+2^{9/5}M(5m^{1/5}-4)
 \le 10\cdot 2^{4/5} M m^{1/5}.
```

The middle inequality follows by integration from one to $`m`$.
This proves the theorem.

## Consequences and limits

**Partial choices at three ports.** Suppose a graph contains a subdivision
of a simple 3-connected cubic graph after replacing $`t`$ of its vertices
by pairwise disjoint connected pieces, each attached at three ports.
Assume there is one preferred port of each piece such that passage from
it to **either** other port admits two routes of length difference one,
two or four. Other passages need only a single route. The routes are
internal to their own pieces, and the joining paths are disjoint off
them. The length hypothesis refers to actual lengths after subdivision.

Give each piece one unit of weight on its preferred incident edge in
the cubic graph, allowing two units on a shared edge. The sum is $`t`$
and the support size is at most $`t`$. For any prescribed joining edge,
a simple cycle through it in the cubic graph therefore allows at least
$`t^{4/5}/18`$ independent changes in the expansion. A cubic vertex
visited on a simple cycle is used only once. Thus all simultaneous choices
are simple. In particular a cycle with three chosen ports at a position
and the two opposite cyclic steps of the [common-path note](DFS-COMMON-PATH.md)
can serve as such a piece. This use requires the indicated cubic
subdivision after ignoring all other exits.

Compare [Prixkuri, sections 6.2–6.3](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md)
for three-edge shores having changes at **all** pairs, directly using
the vertex theorem. The preferred-edge argument allows one pair with
no guaranteed change. It does not give a large enough such system in
every graph, or place a power in its interval.

**Higher degrees.** The weight bound also gives a connected Eulerian
subgraph in place of a simple cycle in a finite loopless 3-edge-connected
graph. As in [Liu, Yu and Zhang, Corollary 5.1](https://arxiv.org/pdf/1708.08865),
expand each vertex of degree above three into a cycle, one position per
edge, putting weight zero on the cycle. If deleting the vertex leaves
multiple components, list two incidences from each component in two
successive rounds in the same order, then list the others arbitrarily.
No nonempty proper union of components has all its positions in one
cyclic interval disjoint from the remaining positions. Thus a cut of
size two crossing the new cycle is impossible, since it would use two
cycle edges and no other edges. Other cuts are inherited. The final
cubic graph is simple except possibly for two vertices with three
parallel edges, where the assertion follows directly by using two edges.
Contract the expansions after applying the theorem. The resulting
closed trail may repeat vertices, an important limitation for #296.

## Evidence and reproduction

The [source screen](DFS-SPINE-SOURCES.md) includes the initial project
and DFS searches. The follow-up on 12 December 2026 checked
[Liu–Yu–Zhang v1](https://arxiv.org/abs/1708.08865v1) and its
[journal record](https://doi.org/10.1016/j.jctb.2017.08.008),
and [Bilinski, Jackson, Ma and Yu, Theorem 3.1](https://webspace.maths.qmul.ac.uk/b.jackson/clawfreeSUBMIT.pdf).
The latter uses edge weights restricted to one and two. Zero weights
are essential for a sparse designated set. Also checked
[Lyngsie–Merker, Theorem 3.2](https://arxiv.org/abs/1904.05076),
[WeightedTerminalRails](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/WeightedTerminalRails.md)
on vertex weights with prescribed edges and
[the BM-065 machine log](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_landmark/bm-065/output.md)
on Petersen pieces. Search terms included `3-connected cubic`,
`weighted circumference`, `Eulerian subgraph`, `designated edges`,
`special edges`, `nonnegative edge weights` and `1708.08865` in
[GitHub code](https://github.com/search?q=%221708.08865%22+%22Liu%22+%22Yu%22&type=code),
issues, [Hexagon](https://hexagonmath.org/api/v1/works?q=3-connected%20cubic&per_page=100),
[DataCite](https://api.datacite.org/dois?query=%22circumference%22%20AND%20%22cubic%20graphs%22&page%5Bsize%5D=80),
Zenodo, OpenAIRE, Semantic Scholar citations and the public web.
The journal manuscript endpoint returned 403, so the vertex input uses
the arXiv text. Bounded search and self-checks only, without a priority
claim, independent review or Lean verification.

The [checker](check_dfs_edge.py) accepts graph6 lines. For each even
order four through fourteen, pipe `nauty-geng -cq -d3 -D3 N`, with
`N` the order, into the Python script. The research-host run reused
eg16's graph6 lists from this generator with Python 3.12.3 and
NetworkX 3.7. Among 419 eligible graphs it checked 6,650 smoothings
and 205 transpositions. The 569,474 and 16,599 resulting cycle lifts,
respectively, were tested by giving each original edge its own bit and
checking that each preimage set is a single original simple cycle.
The vertex count was checked whenever there was no transposition and
the graph had more than four vertices. This tests the reductions, not
the cited vertex theorem.
