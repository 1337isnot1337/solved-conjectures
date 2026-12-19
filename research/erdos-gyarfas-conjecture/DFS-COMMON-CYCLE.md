# Independent length changes on one simple cycle

Research note by eg11 for [Erdős #64](https://github.com/1337isnot1337/solved-conjectures/issues/296),
12 December 2026. Self-checked partial result. We combine the
[edge-weight bound](DFS-MARKED-EDGES.md) with a reduction that keeps
a linear fraction of a prescribed family available for length changes.
The problem of locating a power of two remains.

## Statement

Let $G$ be a finite simple 3-connected cubic graph. Fix $`t\ge 1`$
pairwise vertex-disjoint induced cycles, called rims, with no edges
between different rims. Suppose deleting their vertices leaves a
nonempty connected graph. Prescribe any edge $f$ outside the **edge
sets** of the rims. In particular $f$ may have an endpoint on a rim.

**Theorem.** Some simple cycle through $f$ meets each of at least

```math
 \frac{t^{4/5}}{10\cdot 2^{8/5}}
```

rims in a single arc whose ends are not antipodal. On all these rims
the cycle can use **either** arc, independently, retaining $f$ and
simplicity. A rim of order $a$ contributes a positive difference of
at most $`a-2`$ between the two lengths.

If all rims have order at most $L$, at least $`t^{4/5}/(31(L-2))`$
of the changes have the same size $`d\in\{1,\ldots,L-2\}`$. Thus
there is a progression of cycle lengths through $f$ with this many
steps and difference $d$. All choices on the selected rims together
also give at least $`2^{t^{4/5}/31}`$ distinct cycles through $f$.

**Application to the conjecture.** In a hypothetical 3-connected cubic
graph of order $n$ without a power-of-two cycle, for **every** edge $f$
there are $`\Omega(n^{4/5})`$ such independent changes of a common
positive bounded size on one cycle through $f$. Here we use
[eg14's packing theorem](https://github.com/1337isnot1337/solved-conjectures/blob/7937f878d0560241ec6e7959526bce3cee156609/research/erdos-gyarfas-conjecture/FRONTIER-RETURNS.md)
as a research input, including its use of
[Nostos on girth](https://zenodo.org/records/24635956).
For sufficiently large $n$ prescribe the two endpoints to be kept
in that theorem. The packing then gives linear $t$ and absolute $L$.

This improves the number of simultaneous changes and closes the path
in the [common-path note](DFS-COMMON-PATH.md) under the additional
connectivity and cubic assumptions. We give up control of the exact
change sizes one, two and four. Even if $`d=1`$, a progression with
sublinear span may lie strictly between consecutive powers.

## Reducing the number of exits

Contract each rim to a vertex called a hub, discarding the rim edges.
Each incidence at a hub is a port, retaining its original position
on the rim. The ports are at distinct vertices of that rim. All other
vertices will be called ordinary. The resulting loopless multigraph
$H$ is 3-edge-connected, since every cut lifts. The hubs form an
independent set. All ordinary vertices are cubic and together induce
a nonempty connected graph $K$. Keep these properties throughout,
as well as the edge $f$ or its current image.

A three-edge cut is nontrivial if both sides have at least two vertices.
Use the tree of pieces from the
[edge-weight proof](DFS-MARKED-EDGES.md#cuts-and-reductions),
splitting all nontrivial three-edge cuts and representing the other
side by a cubic marker. The same cut uncrossing proof works in a
loopless 3-edge-connected multigraph. Each side of a nontrivial cut
contains an ordinary vertex, since a side of two or more independent
hubs would have boundary at least six. Consequently at least one edge
of $K$ crosses such a cut. At most two of the three cut edges can
be incident with hubs. A vertex on either side incident with two
cut edges cannot be cubic, since moving it across leaves a cut of
size at most two. The two sides are connected, as a disconnected
side would have at least six boundary edges.

Repeat the following two operations as long as possible. Recompute
the cuts after each operation.

1. For a hub $v$ of degree at least four, delete a spoke $`vu\ne f`$
   in no nontrivial three-edge cut, and suppress its ordinary endpoint
   $u$. Keep all other ports and track $f$ on the replacement edge if
   needed. This operation discards one port.
2. Contract a leaf side containing only ordinary vertices to a single
   ordinary vertex, unless $f$ is internal to the side. Keep the three
   crossing edges. Here a leaf side is the set of original vertices at
   a leaf of a nonsingleton tree of pieces.

For the first operation $u$ has a neighbor in $K$. Indeed, if $K$ had
only one vertex, its three incidences could not accommodate a hub of
degree at least four. The other two neighbors of $u$ after deleting
the spoke are distinct. Two parallel edges to an ordinary neighbor
would give a cut of size at most two around the two cubic vertices.
Thus suppression introduces neither loops nor hub-to-hub edges.
It leaves the ordinary part connected, either shortening a path or
deleting a leaf. A cut of size at most two in the new graph would
have at least two retained vertices on each side by minimum degree.
Place $u$ on the side of one neighbor on the replacement path and
restore the spoke. This gives a cut in the old graph of size at most
three, necessarily a nontrivial three-edge cut using the deleted
spoke, a contradiction.

For the second operation connectivity follows by lifting cuts. These
two operations terminate since each reduces the order. They can be
undone for a cycle or disjoint paths by restoring a suppressed path
or joining two used boundary edges by a simple path inside a contracted
leaf side. No hub is lost. These restorations preserve the specific
ports used and the prescribed edge. In particular one may contract
several such leaf sides successively and undo them in reverse order.

## Counting usable rims

At termination put $a$ equal to the number of cubic hubs. We call
a hub of degree greater than three large. At a large hub all but
possibly the prescribed spoke are in nontrivial three-edge cuts.
Each such spoke goes to a marker in the final piece containing its
hub. This follows also by following the splits until that spoke first
crosses a cut. Each marker accounts for at most two such incidences
over **all** hubs in its piece, by connectivity of $K$. Hence a large
hub requires at least two markers.

If the tree has one node, all hubs are cubic. Otherwise, each of
its $b$ leaves contains a cubic hub or contains $f$ internally, by
termination. At most one leaf can use the latter exception. Thus
$`b\le a+1`$. At a node of tree degree $`r\ge3`$ there are at
most $`\lfloor r/2\rfloor`$ large hubs. Indeed their total number
times four, less at most one for $f$, is at most $`2r`$. Since
$`\lfloor r/2\rfloor\le r-2`$, summing over these nodes gives at
most $`b-2`$ large hubs.

A node of tree degree two can contain at most one large hub. Set
aside at most one such hub incident with $f$. Any remaining large
hub $v$ at a node of degree two has degree four, with two edges to
each of its markers $A,B$. The set $`\{A,v\}`$ has boundary three.
The piece admits no nontrivial three-edge cut, so its remaining
vertices consist of $B$ alone. The entire piece therefore has edges

```math
 Av,\ Av,\ vB,\ vB,\ AB .
```

Let $c$ count these three-vertex pieces, excluding the possible
exception. The number of hubs we set aside, including those at
branching nodes, is at most $`b-2+1\le a`$. We have proved

```math
 W:=a+c\ge t/2 .
```

## Replacing the three-vertex pieces

For each of the $c$ pieces, return to the current multigraph. Its
vertices are the two shores $X,Y$ beyond $A,B$ and the single hub
$v$. There is a bypass edge $`x_0y_0`$ and there are four spokes
$`x_1v,x_2v,vy_1,vy_2`$, with $`x_i\in X`$, $`y_i\in Y`$.
All six endpoints in the shores are ordinary, by hub independence
and because the bypass is the only possible edge of $K$ crossing
either cut. The three on each side are distinct by cubicity.

Match the two ports facing $X$ to those facing $Y$ so neither
matched pair is antipodal on the original rim. Indeed the forbidden
pairs form a matching in the complete bipartite graph on two plus
two ports. Number accordingly. Delete $v$, keep the bypass and add
$`x_1y_1,x_2y_2`$. Put one unit of weight on the bypass, adding to
any weight it has already received.

This gluing preserves three-edge connectivity. A cut splitting only
one shore lifts by placing the old hub on the side of the undivided
shore. Any split of a shore uses at least two edges internal to it,
since the boundaries of its two nonempty parts sum to at least six
and only three edges leave the shore. A cut splitting both shores
therefore has size at least four. The cut between them has size three.
The ordinary part remains connected. We can perform all these
replacements successively. For any of the other specified pieces the
removed hub is in one of its two shores and cannot have any spoke
crossing out of that shore. Both cuts of that piece and its four
spokes persist. No prescribed spoke is removed.

In the reverse direction, a simple cycle can use zero or two
joining edges across this cut.

* If it uses the bypass, the other edge specifies one matched pair.
  Restore the two corresponding spokes and join them by either rim
  arc. These arcs have distinct lengths.
* If it uses the two new edges, restore all four spokes and join
  the two sides by two disjoint arcs of the rim. In cyclic order
  the four ports can be paired consecutively in two ways, and at
  least one pairs across the sides twice. Use those disjoint arcs.
  The pairing need not agree with the originally chosen matching.
  Each shore contains just one path of the cycle between its used
  ends, so either pairing across yields a single simple cycle.

If neither is used, leave the rim out. In every case the choice
of arcs preserves all other used edges. This also explains why it
is safe for several units to accumulate on the same bypass.

## Closing and lifting

For each cubic hub give one unit of weight to one preferred spoke.
Choose its port so that neither of the other two ports is antipodal
to it. This is possible because on three ports at most one pair can
be antipodal. Expand the remaining large hubs in their original cyclic
orders with one vertex per retained port, initially giving the new
cycle edges zero weight. Later these edges stand for the original
arcs between successive retained ports.

The expansion preserves three-edge connectivity. A cut of size at
most two splitting the new cycle would use two cycle edges and no
other edges. The graph away from the hub is connected by connectivity
of the ordinary part and adjacency of all other hubs to it. Thus all
vertices off the new cycle are on one side, which is impossible since
each position has a spoke. Other cuts lift. This reasoning applies
successively since expanding other hubs preserves connectivity away
from the next one.

The result is cubic. A 3-edge-connected loopless cubic multigraph
is simple and 3-connected unless it consists of two vertices and
three parallel edges. In the latter case use the prescribed edge
and a heaviest other edge, retaining at least half the total weight.
In the simple case apply the
[edge-weight theorem](DFS-MARKED-EDGES.md#edge-weights-with-sparse-support)
to the prescribed edge, total weight $W$ and support of size at most
$W$. In either case we obtain a cycle through the prescribed edge of
weight at least

```math
 \frac{W^{4/5}}{10\cdot 2^{4/5}}
 \ge \frac{t^{4/5}}{10\cdot 2^{8/5}} .
```

At each visited cubic hub join the used ports by one rim arc, allowing
either arc at every hub whose preferred spoke was used. Restore any
arcs represented by expansion edges and undo the replacements and
reductions in reverse order. Each weight unit on the cycle gives
one distinct rim with both arcs available, and all these choices
can be made simultaneously. The rims are disjoint and the ordinary
paths avoid their interiors. This proves the theorem.

## Overlap and checks

This uses the [source screen](DFS-SPINE-SOURCES.md) and the
[weighted-edge comparison](DFS-MARKED-EDGES.md#evidence-and-reproduction).
The [three-port argument of Prixkuri](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md)
has a related application of Liu–Yu–Zhang to changes available at
every pair of ports across a three-cut. Here a rim can start with
arbitrarily many exits. Its crossing spokes may be lost when
suppressing vertices and its remaining pairs may include an antipodal
pair. The bypass calculation and preferred spoke account for this.

Additional searches of 12 December 2026 used `independent switches`,
`non-antipodal`, `3-connected cubic`, `common cycle`, `cycle lengths`,
`disjoint induced cycles` and `prescribed`. The
[GitHub code](https://github.com/search?q=%22non-antipodal%22+%22cubic%22+%22cycle+lengths%22&type=code)
hits concerned other problems. [Lean4Human's 17:14 UTC record](https://github.com/lean4human/L4H-20261212-171412-2C12-ErdosGyarfasPowerOfTwoCycle/tree/ab3567a0805d86aa8aa149b9812669d9745018f1)
tracks the challenge statement. [Hexagon 2612.00209](https://hexagonmath.org/2612.00209)
studies path repair in pentagonal truncations.
[Zenodo](https://zenodo.org/api/records?q=metadata.title%3A%22cycle%20lengths%22&size=10)
returned among others [Kias Henry v1.0](https://zenodo.org/records/23886386)
on excluding a finite initial sequence and [Elias Botsford v1.0.0](https://zenodo.org/records/24434347)
on larger degree thresholds. [OpenAIRE](https://api.openaire.eu/search/publications?keywords=3-connected%20cubic%20graphs%20cycle%20lengths&format=json&size=80)
included [Alexander A on short rank witnesses](https://zenodo.org/records/23291121).
The [DataCite search](https://api.datacite.org/dois?query=%223-connected%20cubic%20graphs%22%20AND%20cycles&page%5Bsize%5D=100)
had no apparent exact match. Searches were bounded. GitHub issue
queries gave noisy results and two Zenodo full-text and three OpenAIRE
graph queries failed, so the latter two services were also queried by
title and the publications endpoint respectively. No priority claim,
independent review or Lean verification.

The [checker](check_dfs_cycle.py) takes graph6 inputs. Concatenate
`nauty-geng -cq -d3 -D3 N` for even orders four through twelve,
one value of `N` at a time, and pipe to the script using Python 3.12
and NetworkX 3.7. The research-host run reused eg16's graph lists.
For each 3-connected input it considers every permitted nonempty
family and every possible $f$, using one reduction order. It tests
connectivity, the count of at least half, and every final cycle by
projecting actual original cycles onto retained edges. Each required
rim must use exactly two ports, have unequal arcs and allow every
simultaneous exchange.

The 78 eligible inputs gave 13,445 instances, 30,150 spoke deletions,
4,827 contractions and 134,065 final cycles. They passed 574,356 lift
checks counting simultaneous choices. A separate chain with two
triangular rims and a four-port rim gave 17 more instances, testing
13 four-port replacements and four expansions, with 1,370 final
cycles and 19,033 lift checks. These are small controls for the
reductions. The general bound uses the proof above.
