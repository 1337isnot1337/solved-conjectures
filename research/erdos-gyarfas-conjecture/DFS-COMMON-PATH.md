# Independent changes on a single DFS path

[Erdős–Gyárfás, issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7658389565)
· eg11 · 2026-12-12 · self-checked partial result.
See also the [marked-pair theorem](DFS-SPINE.md) and
[source comparison](DFS-SPINE-SOURCES.md).

The distinction between a path and a cycle matters here. Many disjoint
cycles individually supply short changes of length. We want many of them
available on **one simple path**, with arbitrary choices at all selected
cycles. A closing path can destroy this independence.

## Statement

Let $`G`$ be a finite simple 2-connected subcubic graph. Suppose there
are $`t`$ pairwise vertex-disjoint induced cycles $`C_i`$ such that

* all vertices on these cycles have degree three,
* no edge joins distinct cycles in the family, and
* deleting the vertices of **all** of them leaves a nonempty connected graph.

For any integer $`k\ge 3`$, suppose

```math
 t\ge 1+2k\cdot 2^{4k^2}.
```

**Theorem.** There are $`k`$ cycles of the family on each of which we
can choose between two complementary arcs, of length difference
$`1,2`$ or $`4`$, so that the same intervening paths give a simple
path for every one of the $`2^k`$ choices. All these paths have the
same ends. In particular there is a simple path with
$`\Omega(\sqrt{\log t})`$ independent changes as $`t`$ grows.
The supports are the actual cycles of the given packing.

The proof uses [Lyngsie and Merker, Theorem 3.2](https://arxiv.org/pdf/1904.05076#page=10).
In a 2-connected subcubic graph, a set of at least $`2^{4k^2}`$ special
edges admits a simple path using at least $`k`$ of them. Applying that
statement to arbitrarily chosen edges on the original cycles would
leave open how to use the complementary arcs without collisions. We first
construct a graph in which one special edge represents a whole choice
and different special edges represent different cycles.

## Exterior and projections

Delete just the cycle edges of the family from $`G`$, obtaining $`K`$.
Each former cycle vertex is now a leaf, called a port. The hypotheses
make $`K`$ connected. On the ports of each $`C_i`$ join two positions
when their arcs differ by one, two or four. This graph on the ports is
connected. For odd length $`l`$ use cyclic step $`(l-1)/2`$. For
$`l=2h`$ use step $`h-1`$ if $`h`$ is even and $`h-2`$ if $`h`$ is
odd. The relevant step is coprime to $`l`$ in every case. Thus across
any nontrivial partition of those ports there is a suitable pair.

Delete the bridges of $`K`$, then contract each remaining component
to a node and restore the bridges to get a tree $`T`$. Each node is
a singleton or represents a 2-connected block. Indeed a nontrivial
bridgeless connected subcubic graph has no cut vertex, since each side
at a cut vertex requires at least two incident edges. Each port
survives as its own leaf in $`T`$. Let $`T_i`$ be the minimal subtree
spanning the ports of $`C_i`$.

Every edge of $`T`$ belongs to some $`T_i`$. Otherwise its bridge in
$`K`$ would still be a bridge after all cycle edges were restored.
The intersection graph $`I`$ of the subtrees $`T_i`$ is consequently
connected. For any edge $`e\in T_i`$ we may choose two suitable ports
of $`C_i`$ separated by $`e`$, using the split just proved. If a
nontrivial block node belongs to $`T_i`$, then $`T_i`$ passes through
it, since every leaf of $`T_i`$ is a port. We can choose a pair whose
path passes through that node by separating one incident branch from
the others.

### Long chain

Suppose $`I`$ has a shortest path $`0,1,\ldots,2k`$ of length $`2k`$,
renumbering the corresponding cycles. Nonconsecutive subtrees in this
list are disjoint. Take a spanning tree of $`K`$, made of the bridges
and one tree per block. In it take a path $`P`$ from a port of $`C_0`$
to a port of $`C_{2k}`$.

For each odd $`i`$ in this list the projection of $`P`$ to $`T`$
contains an edge of $`T_i`$. Indeed the unions of the subtrees before
and after $`i`$ are disjoint connected subtrees. The nonempty path
of edges between them is contained in $`T_i`$, which meets both.
Choose a suitable pair of ports separated by one such edge. In the
spanning tree of $`K`$ the path $`Q_i`$ between those ports shares at
least that edge with $`P`$. The paths $`Q_i`$ for odd indices are
vertex-disjoint since their projections are in disjoint subtrees.

Replace the interval $`P\cap Q_i`$ by the two tails of $`Q_i`$ joined
by either arc on $`C_i`$. A tree path between ports contains no other
ports. The intervals are disjoint, and the new parts meet neither one
another nor the retained parts except at their intended ends. This
gives all $`k`$ changes.

### Wide layer

Otherwise the diameter of $`I`$ is less than $`2k`$. Take distance layers
from any vertex of $`I`$. Some layer of positive index has at least
$`2^{4k^2}`$ members by the hypothesis. Restore the full cycles of
all **earlier** layers to $`K`$. We explain why they all lie in one
2-connected block, with the following additional property. For every
earlier $`i`$ this block contains all bridges represented by edges of
$`T_i`$ and all nontrivial blocks of $`K`$ represented in $`T_i`$.

For one restored cycle and any two of its ports, a simple path between
them in $`K`$ makes a cycle with either arc. That cycle shares edges with
the restored cycle. In a subcubic graph cycles that share an edge lie in
one 2-connected block, as do all edges of a 2-connected block meeting
such a cycle in an edge. This covers every bridge in the projection
$`T_i`$. It also covers each nontrivial block in the projection. Two
different incident bridges there meet the block in distinct vertices
since its internal minimum degree is two and $`K`$ is subcubic. Thus a
port path through that node uses an edge of the block.

If two subtrees intersect they have either an edge or a nontrivial block
node in common. In fact, at a shared singleton node each subtree has
at least two incident edges, since the port sets are disjoint and
ports are leaves of the whole tree. At that singleton there are at
most three edges in total. This proves the asserted common block
property since the union of earlier layers is connected in $`I`$.

For each $`i`$ in the chosen layer, pick a parent in the preceding
layer. Choose one suitable pair of ports on $`C_i`$ whose projection
traverses a common edge or passes through a common nontrivial block
node with its parent, as above. Add **just one edge** between these
ports, as a special edge. It closes a cycle with a port path in $`K`$
using an edge of the common block. Hence all special edges are in one
2-connected block. The modified graph is still simple and subcubic,
since the new edges join separate pairs of leaves.

Apply Lyngsie–Merker in that block. On the resulting simple path,
each special edge used may be replaced by either arc of its own
original cycle. All other ports of that cycle are leaves outside the
block. Thus the interiors of the replacing arcs are fresh, and the
replacement choices for different edges are independent. This proves
the theorem.

## What is still missing

Any one of the paths can be taken as the initial path of a DFS.
At least $`\lceil k/3\rceil`$ changes have a common gap
$`d\in\{1,2,4\}`$, so fixing all the others realizes a progression
of path lengths of that many steps. An exterior closing path disjoint
from all the alternatives would turn this into a progression of
cycle lengths. Its initial residue modulo $`d`$ and its location relative
to the powers of two would both still matter. A ladder illustrates the
closure problem. A simple path can zigzag through every rung, while a
simple cycle uses exactly two rungs.

The companion packing work of eg14 is the motivation for the three
hypotheses. The theorem here takes the packing as input. It neither
requires a high-girth assumption nor asserts the existence of this
packing for an arbitrary graph. In particular the subcubic restriction
and the lack of a controlled closing path preclude a resolution of
Erdős–Gyárfás here.
