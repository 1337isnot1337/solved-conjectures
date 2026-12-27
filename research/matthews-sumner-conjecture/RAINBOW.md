# Dominating cycles in graphs built from squares and pentagons

This is an independent special case of the cubic problem in
[issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
The proof does not assume any of the minimum-counterexample reductions.

For squares alone, the Hamilton cycle construction using prescribed
external edges is classical. See Boyd and Sebő,
[Lemma 2](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/lncs17ipcofund.pdf#page=6),
using Kotzig's theorem. Here we allow pentagons and must prevent
omissions at the two ends of the same external edge.

Take a simple triangle-free 4-regular 4-vertex-connected graph $S$.
Add any matching $D$ on its vertices. An added edge may be parallel
to an edge of $S$. Replace each vertex by a cycle, giving the incident
edges separate ends on the cycle in **any** cyclic order. This gives
a cubic graph $G$ with one square for each vertex outside the matching
and one pentagon for each endpoint of the matching.

**Theorem.** Given up to three specified vertices of $G$, there is
a cycle containing all of them and all the external edges coming from
$S$, containing no edge of $D$, and meeting every edge of $G$.
Its length is at least

```math
 |V(G)|-|D|\ge 9|V(G)|/10.
```

Here an external edge joins two different replacement cycles. As usual,
a cycle meeting every edge is called dominating. In fact there is a
necessary and sufficient condition with the same external edges when
$S$ is any connected loopless 4-regular multigraph. We prove it first.

## A tree criterion with the external edges fixed

Let $W$ be any set of vertices required to be visited. The four ends
of edges of $S$ in each replacement cycle are active. A square has
two ways of joining them in pairs by edges of the square. Choose
one as the initial pairing. In a pentagon write $0,1,2,3,4$ in cyclic
order with $0$ the end of the edge of $D$. Use the paths $4,0,1$
and $2,3$ as the initial pairing. The alternative uses the edges
$1,2$ and $3,4$, omitting $0$.

These are the only local choices for a cycle with the prescribed
external edges. Each active vertex must use one internal edge. An
inactive vertex must use either both its internal edges or neither.
The only possible missed edges are those of $D$ for which both
endpoint pentagons use the alternative pairing.

Join the initial pairings along $S$. They give disjoint circuits
covering every vertex of $G$. Build a multigraph $L$ with these
circuits as vertices. Each replacement cycle through which two
different circuits pass gives an edge between them. A replacement
cycle used twice by the same circuit contributes no edge.
Give each square edge of $L$ a private colour. Give a pentagon
edge of $L$ the colour of the edge of $D$ at its inactive vertex,
using distinct colours for distinct edges of $D$ and for the
squares. Delete the edge of $L$ for any pentagon whose inactive
vertex belongs to $W$, if there is such an edge. Write $L_W$ for
the result.

**Criterion.** A dominating cycle through $W$ with external edges
exactly $E(S)$ exists if and only if $L_W$ has a spanning tree with
distinct edge colours. The minimum number of omitted vertices equals
the minimum number of pentagon edges in such a tree, when one exists.

Indeed, for a solution take all replacement cycles whose pairing
differs from the initial one. Their edges of $L$, when present,
must connect the initial circuits. Otherwise every local transition
keeps the traversal within one of the resulting classes of circuits.
They avoid the deletions for $W$ and have distinct colours since no
edge of $D$ is missed. A spanning tree chosen from them uses at
most as many pentagon edges as there are omitted vertices.

Conversely take such a spanning tree and change the pairings at
its edges, in any order. When changing a pairing its two paths
belong to different current circuits. Indeed the components of the
forest of changes already made correspond to those circuits, starting
from the empty forest. The new pairing joins two circuits into one,
proving the correspondence by induction. The final circuit is a
cycle since each retained vertex of $G$ has degree two. Its omitted
vertices are exactly the inactive vertices of the changed pentagons.
The colour restriction ensures that no edge is missed, and the
deletions ensure all of $W$ is visited. This proves both assertions.

## The partition test for the tree

We use the standard rainbow spanning tree criterion of Suzuki and,
independently, Akbari and Alipour. See
[Suzuki's account](https://arxiv.org/abs/1102.4802).
A coloured multigraph has a spanning tree with distinct colours if
and only if each partition into $r$ nonempty parts has at least
$r-1$ different colours on edges between parts.

Here is a proof for completeness. Necessity follows on contracting
the parts. For sufficiency induct on the number $n$ of vertices,
starting with the trivial tree at $n=1$. If there is a partition
into $r$ parts with exactly $r-1$ crossing colours and $1<r<n$,
contract the parts. The resulting graph inherits the test, so
has the desired tree by induction. Inside each part discard all
the crossing colours. Identify one chosen
vertex from each part into a single vertex, using just the internal
edges retained. This graph has $n-r+1$ vertices. A partition of it
into $s$ parts restricts to $s_i$ parts on original part $i$,
with the part of the identified vertex counted in every restriction.
Hence the sum of $s_i-1$ is at least $s-1$. Refining the original
partition by these restrictions shows that at least this sum of
further colours occurs across the restrictions, since just $r-1$
colours went between original parts. The smaller graph passes
the test. Its rainbow tree gives disjointly coloured trees within
all the original parts by undoing the identification. These and
the quotient tree give the result.

If there is no such tight partition, contract any nonloop edge and
delete its colour, discarding loops. An edge exists by the test on
singletons. Every partition into $s\ge2$ parts in the contraction
came from one into $s<n$ parts, so it had at least $s$ crossing
colours before deletion. Apply induction and add the contracted
edge back. This finishes the proof of the test.

## Four-vertex-connectivity

Now take $S$ as in the theorem. Unless the initial pairing gives
just one circuit, every nontrivial cut of $L$ has size at least
four. To see this, colour the edges of $S$ according to the two
classes of initial circuits defining the cut. Each colour class
is a nonempty even subgraph. The vertices incident with both colours
are precisely the edges counted in the cut of $L$. If there were
at most three, each colour would have a vertex outside this set,
since a nonempty even subgraph of the simple triangle-free graph $S$
contains a cycle of length at least four. Deleting those at most
three vertices would disconnect $S$, a contradiction.

Each partition of $L$ into $r\ge2$ parts therefore has at least
$2r$ crossing edges, by adding the individual cut bounds and
dividing by two. For $|W|\le3$ at least $2r-3$ survive in $L_W$,
and each colour occurs at most twice. Thus there are at least
$r-1$ crossing colours. The criterion gives the required cycle.
Each omitted vertex consumes a different edge of $D$. Since
$2|D|\le |V(S)|$ and $|V(G)|=4|V(S)|+2|D|$, the length bound follows.

These graphs also satisfy the cyclic connectivity hypothesis in
the original cubic question. A cut splitting two of the replacement
cycles costs at least four. A cut splitting none costs at least four
by the edge connectivity of $S$. If just one is split and there are
other whole cycles on both sides, deleting the corresponding vertex
of $S$ leaves a 3-vertex-connected graph. At least three external
edges already cross between the two groups of whole cycles. Otherwise
one side is contained in a proper subset of one replacement cycle
and has no cycle.

This argument requires the specified external structure. The tree
test need not detect a dominating cycle using different external
edges, and it gives no general existence proof for arbitrary
cyclically 4-edge-connected cubic graphs.
