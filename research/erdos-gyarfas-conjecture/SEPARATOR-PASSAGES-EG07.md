# Balanced cuts, physical lengths and a cycle through the branches

Research on [Erdős 64](https://www.erdosproblems.com/64) for
[issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
Worker eg07, 12 December 2026. Written partial results, no independent
review, formal verification or priority claim. See the
[comparison and checks](TWO-VERTEX-SOURCES.md#balanced-cuts-and-branches).

A dyadic cycle is a simple cycle with $`2^k`$ edges for $`k\ge2`$. Here are
three steps toward the proposed use of separators.

* In a 3-connected graph, nested edge cuts of size three give three
  ordered paths. Many intervening regions admit two simultaneous
  passages on the **same** pair of paths and supply closures.
* Even for cubic graphs of bounded treewidth, the mean length paid on
  **any** long nested sequence of these cuts can be exponential in the
  number of cuts. The examples have dyadic cycles. This rules out a
  purely structural inference about the cost of the proposed paths.
* For the branching pattern of these examples, we can leave the
  sequence of nested cuts altogether. With $`h`$ complete levels of
  triangular composition and arbitrary bottom pieces of mean order
  $`S`$, absence of a dyadic cycle implies

```math
                    h=O((1+\log S)^2).
```

  This last assertion is local. It concerns a single region, with no
  degree bound at the bottom and no hypothesis on the graph outside it.

## What a tight sequence supplies

Take a finite simple 3-vertex-connected graph and sets
$`X_0\subsetneq\cdots\subsetneq X_m`$ with $`m\ge1`$. Each edge boundary
has size three. Assume $`X_0`$ and the complement of $`X_m`$ each have
at least three vertices. Set $`D_i=X_i\setminus X_{i-1}`$.

There are three vertex-disjoint paths from the first end to the other
by Menger's theorem. Trim them at the ends. Each cut uses exactly one
edge of each path, so all three paths cross it once, in the same order
of cuts. Call them rails. An edge may cross consecutive cuts at once.

For a given layer $`D_i`$, at most one edge bypasses it from
$`X_{i-1}`$ to the exterior of $`X_i`$. Indeed with $`q`$ such edges its
boundary has size $`6-2q`$, at least three by edge connectivity.
Every component of the layer has equally many edges to the left and
right. All these edges lie on the rails, each of which visits the
layer in one contiguous segment or skips it. Thus each component has
even boundary of size at least four, and the layer is connected.
If there is no bypass the layer separates the two ends.

There is a pair of rails meeting at least $`m/3`$ layers together.
Keep this pair throughout the chain. In each such layer take their
two entrance and two exit vertices. An entrance may equal its own
exit, in which case the corresponding path can be trivial. Allow
**all** vertex-disjoint through pairs between the entrance set and
the exit set, in either matching. Choices in different layers are
independent. To see this, leave the two rails fixed in the intervening
gaps and across the boundaries. Each chosen pair connects the two
incoming tips bijectively to the outgoing tips. Induction gives two
simple disjoint paths, even if their order has changed. No interior
vertex belongs to two layers.

At an end layer use its baseline pair and a shortest path inside the
layer between the two baseline paths. This connector meets them only
at its ends. The two portions on the left and this connector give a
left cap, and the two portions on the right and the connector give a
right cap. Their lengths sum to the baseline total plus twice the
connector length. Between **any two** end layers use the right cap
of the earlier and the left cap of the later. The two disjoint paths
in between close into one simple cycle. Only one cap in each end layer
is used. This proves the parity and independence conditions in
[eg16's passage bound](https://github.com/1337isnot1337/solved-conjectures/blob/d72fba2a3687eac2480aabee94fadececed33c28/research/erdos-gyarfas-conjecture/EG16-DYADIC-ENTROPY.md).
A fixed gap to the next retained layer is charged to the right cap
and every through total of the preceding retained layer.

For example, retain $`t`$ layers on this pair in which each through-total
set has difference gcd one or two. Let $`N`$ be the total number of
vertices in the layers and gaps used, from first through last. Each
layer costs at most its order before adding its outgoing gap, and
the two rail segments in a gap cost at most its order plus two. Thus
the total in the passage bound is at most $`N+2t`$. In a dyadic-free
graph and for $`t\ge1`$ it gives

```math
           \log_2 t\le64(10+\log_2(2+N/t))^2 .
```

For four distinct ports the stronger counting estimate of
[eg10](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md)
applies to the corresponding connected pieces. Neither an adequate
number of adjustable layers nor the needed small mean cost follows
from the three rails alone.

## An exponential cost on every long nested sequence

A three-port piece has three marked vertices, with an incident edge
available at each for joining it to other pieces. To form a triangle
from three disjoint pieces, use one edge between each pair of children.
Use different ports at each child, retaining its third port as one
of the three ports of the parent. All port assignments are allowed.
For the example only, let $`H_0`$ be one vertex with all three ports
there, and recursively make $`H_{j+1}`$ from three copies of $`H_j`$.
These are the [three-peg Hanoi graphs](https://users.fmf.uni-lj.si/klavzar/preprints/ColorGasketFinal.pdf).
The distance between different ports of $`H_j`$ is $`2^j-1`$. A path must
cross the first and last child, with at least one joining edge.
Equality follows by using the direct edge between these children.

For $`d\ge1`$ join two copies of $`H_d`$ by a matching on the corresponding
ports. Write $`G_d`$ for this graph of order $`n=2\cdot3^d`$.

1. It is simple, cubic and 3-connected. Start with two vertices joined
   by three parallel edges and repeatedly replace every vertex by a
   triangle. A cut of size at most two cannot split two triangles.
   If it splits one, all the other triangles must stay together since
   deleting the old vertex leaves a connected graph. The split then
   costs two internal edges and at least one external edge. A cut
   splitting none descends to the preceding graph. This proves
   3-edge-connectivity by induction. A connected cubic graph with this
   edge connectivity has no cut vertex. A separating pair must be
   nonadjacent and leave two components with three edges to each.
   Both sites meet both components. Put each site on the side receiving
   two of its three edges. The resulting two-edge cut is impossible.
2. The treewidth is at most eight. Use the six matching ends at the
   root, and at each parent use the union of the port sets of its three
   children. Include singleton leaf bags. Every edge is covered and the
   bags containing a vertex run along its ancestor chain until its port
   stops being retained. The top split is equal and the recursive splits
   are into thirds. For $`1\le K\le n`$, cutting into maximal copies with
   $`3^j\le K`$ costs at most $`3n/(2\cdot3^j)=O(n/K)`$ edges.
3. Every cut of size three isolates a descendant piece, possibly a
   whole half or a singleton. Indeed two such cuts cannot cross.
   If all four corners are nonempty, summing the boundaries of one
   pair of opposite corners gives at most six, with equality only
   if the other diagonal has no edges. Both sums must be six.
   Thus both diagonals are empty and every corner has boundary three.
   Adding the boundaries of adjacent corners and subtracting twice
   their common edges makes an original cut even, a contradiction.
   Choose a shore contained in one half and take its least containing
   descendant piece there. Unless equal to the shore, this piece has
   two whole children in the shore and the third outside by the same
   noncrossing property. Two children together have boundary four.

Now take **any** strictly nested sequence of $`t\ge4`$ three-edge cuts.
On one side of the midpoint at least $`r=\lceil t/2\rceil`$ of the
shores, complementing and reversing order if necessary, form a branch
of descendants within a single half. The largest selected piece
$`H_j`$ on that branch has $`j\ge r-1`$. The smallest is inside a child of
that piece. Of two disjoint paths from the smallest to outside the
largest, at most one can leave the largest by the exposed edge of
that child. The other has to traverse a sibling between two distinct
ports. Trim at first exit from the largest and last entry into the
exit child. Even just inside that sibling the cost is at least

```math
                   2^{j-1}-1\ge 2^{\lceil t/2\rceil-2}-1 .
```

This charge applies also after selecting a subsequence, using the
number of cuts actually retained. Thus two physical passages across
the chain need an exponential total and hence an exponential mean.
In particular the bounded-degree edge fragmentation estimate of
[eg05, Theorem E](https://github.com/1337isnot1337/solved-conjectures/blob/752e579d5b3b8596d22ec48c1039d9f8285c4c50/research/erdos-gyarfas-conjecture/VARIABLE-EXPANSION-CUTS.md)
and a bound on width of the type used by
[eg17](https://github.com/1337isnot1337/solved-conjectures/blob/96fc694bdbb93c5bdb7767a83d79ca1d08255c3c/research/erdos-gyarfas-conjecture/EG17-CYCLE-ROOTS.md)
cannot by their numerical conclusions alone pay this cost. The example
has an eight-cycle in every $`H_2`$. Go round the top triangle using
internal lengths two, two and one. The test says nothing against
arguments using dyadic exclusion or a different order of visits.

## An alternative through sibling pieces

A bottom piece $`P`$ is any finite simple 2-connected graph with three
distinct marked ports. Every vertex other than the ports has degree
at least three inside $`P`$. Define

```math
  s(P)=|V(P)|,\qquad
  a(P)=\max_{u,v\ \mathrm{distinct\ ports}}(1+d_P(u,v)).
```

**Theorem.** Start with $`3^h`$ disjoint bottom pieces and form $`h`$ full
levels of triangles as above. Write $`S_0,A_0`$ for the arithmetic means
of $`s(P),a(P)`$. Set

```math
\begin{aligned}
     m(S)&=\lceil 256 S\rceil,
     \\ p(S)&=\lceil\log_3(4096\,m(S)^2)\rceil,
     \\ k&=1+\lceil\log_{256/255} A_0\rceil.
\end{aligned}
```

If the resulting graph has no dyadic cycle, then

```math
       h\lt\sum_{i=0}^{k-1}\big(16+p(256^i S_0)\big).
```

In particular the depth is $`O((1+\log A_0)(1+\log S_0))`$. This
allows arbitrarily large individual bottom pieces. The same proof
works with $`s(P)`$ replaced by any upper bound on the vertex counts
of the particular paths used below in $`P`$, including the routes for
all three possible pairs. One can for instance use the largest order
of a simple path between ports.

The argument uses triangular branching.
[EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/HeterogeneousThreePoleGrowth.md)
treats bounded-size cubic templates of many shapes.
We use their minimum versus maximum comparison and count a transit
by its number of vertices. On a cycle through disjoint pieces using
a single joining edge between visits, these counts add to exactly
the length in edges.

### Three choices of transit

In each bottom piece fix a tree spanning the ports of order at most
$`2a(P)`$. Take two shortest paths from a common port to the others,
then a spanning tree of their union. For any prescribed pair there
also exists a path of order at least $`a(P)`$. By 2-connectivity we
can go through the third port using a two-fan. This path contains
all three ports, in particular a pair attaining the maximum distance.

For any prescribed pair there are two paths whose orders differ by
one or two. For a triangle this is direct. At larger order use
[Chiba, Ota and Yamashita, Theorem 3](https://arxiv.org/pdf/2008.09783#page=3)
with $`k=2`$, the given pair as roots and the third port as the
exception. The rooted graph is 2-connected and there is at least
one vertex subject to the degree hypothesis.

At every level a prescribed pair can be joined by visiting **all**
the bottom pieces exactly once. In a triangle enter the first
child, go through the third child and leave through the second.
Recurse with the prescribed ports in each. Alternatively the direct
edge from first to second uses just two children. Making direct
choices for $`b`$ levels visits $`2^b`$ of the $`3^b`$ descendants at
that depth. These two facts use no coordination between the port
assignments.

### The descent

Work in a node of remaining height $`d`$, with $`D=3^d`$ bottom pieces,
and write $`S,A`$ for their two means. For a set $`U`$ of bottom pieces
write $`a(U)=\sum_{P\in U} a(P)`$. Put

```math
       m=m(S),\quad p=p(S),\quad t=3^p,\quad b=16 .
```

Suppose $`d\ge p+b`$. The following dichotomy suffices. There is
a dyadic cycle inside the node or some descendant at depth $`p+b`$
from it has means

```math
                   A'\le(255/256)A,\qquad S'\le256S .
```

If the second conclusion holds, descend to that node. In the absence
of a dyadic, $`k`$ descents would make the mean port cost less than one.
The stated depth bound follows since at step $`i`$ we need at most
$`16+p(256^i S_0)`$ levels and $`p`$ is nondecreasing.

Assume the second conclusion fails. At most a $`1/256`$ fraction of
the descendants at depth $`p+b`$ have size mean greater than $`256S`$.
All others have port-cost mean greater than $`(255/256)A`$. Since
the descendants have equal numbers of bottom pieces, every union
$`U`$ of whole such descendants satisfies

```math
  \left|\frac{a(U)}{AD}-\frac{|U|}{D}\right|\le\frac{2}{256}.
```

Indeed the lower bound follows by discarding the exceptional fraction.
Apply the lower bound also to the complement for the upper bound.

### One cycle with cheap reference paths

Partition into $`t`$ blocks at depth $`p`$, each with $`Q=D/t`$ bottom
pieces. The graph on the blocks is $`H_p`$. Within each block take the
union of the three direct routes for the three pairs of ports down
to depth $`b`$ in that block, stopping at the descendant pieces there.
This connected collection meets at most $`3\cdot2^b`$ of these descendants.
Let $`U`$ be the union, over all blocks, of their bottom pieces. Then

```math
                  |U|/D\le 3(2/3)^{16}\lt 1/200 .
```

Inside each touched descendant keep all its bottom pieces. Contracted
to one vertex per bottom piece, the selected subgraph of each block
is connected and contains its three terminal sites. Take a spanning
tree and expand its vertices using the fixed port trees. This gives
a reference tree in each block. Its three possible transits each cost
at most twice the total $`a`$ of the selected bottom pieces in that block.
Also every reference transit in a block costs at most the sum of its
$`s(P)`$, since a tree path traverses each expanded vertex at most once.

Color each reference tree properly with two colors. Give a joining
edge the binary label one plus the two colors at its ends, taken
modulo two. On any cycle of blocks the sum of these labels is the
parity of the actual cycle obtained using reference paths. A transit
in a tree has length in edges congruent to the sum of the colors
at its ends.

There is a label-even simple cycle visiting at least $`t/9`$ blocks.
Take a Hamiltonian cycle in $`H_p`$ by traversing each of its top three
children in full between the joining edges. In the first of these
children the path passes through all three grandchildren. The unused
edge between the first and last grandchild is a chord skipping at least
the middle grandchild of $`t/9`$ vertices. The other arc contains the
other two top children. The Hamiltonian cycle and the two chord cycles
sum to zero modulo two as edge sets. At least one is label-even.
Fix such a cycle throughout. Its reference lift costs at most

```math
           2a(U) \le 2(1/200+2/256)AD .
```

### Paying for the length adjustments

Say a block is light if its total $`s`$ is at most $`M=mQ`$. At most
$`t/256`$ blocks are not light. Among the light blocks on the chosen
cycle set aside $`2m+2`$ as a reserve. This many are available since
$`t\ge4096m^2`$. At each reserve block take an all-pieces transit,
using the smaller of the two orders from the one-or-two difference
choice at every bottom piece. If the total change from the reference
has odd parity, return one reserve block with odd change to its
reference path and drop it from the reserve. The resulting base cycle
has even length $`L`$ and

```math
 L\le 2(1/200+2/256)AD+(2m+2)M\lt 0.03AD .
```

Here $`(2m+2)M\le3m^2Q\le3D/4096`$ and $`A\ge1`$. Still available
are at least $`(2m+1)Q`$ independent changes of size one or two.
Pair the ones, discarding at most one. This permits every even
increase from zero through $`2M`$, using paths on disjoint sets of
vertices within the reserved blocks.

In every other light block on the cycle offer an all-pieces transit
using the long choice of order at least $`a(P)`$ in each bottom piece.
Group odd changes from the reference in pairs, ignoring at most one.
Switch the even changes singly and the odd ones in pairs. Each step
has absolute size at most $`2M`$. All lengths stay even. Let the final
one be $`L'`$ before using any of the reserved increases.

The light blocks on the cycle contain at least a $`1/9-1/256`$ fraction
of all bottom pieces. By the descent estimate their total $`a`$ is
at least $`(1/9-3/256)AD`$. A light block has total $`a`$ at most $`M`$.
Thus omitting the reserve and the possible one unmatched block gives

```math
       L'\ge(1/9-3/256)AD-(2m+3)M>0.09AD>2L .
```

Take the least power of two greater than $`L`$. Just before the first
step reaching or exceeding this target, its shortfall is even and at
most $`2M`$. Use the reserve to fill it exactly. No monotonicity of
the steps was needed. The same cyclic order of blocks is used at
every step. Within a block a chosen transit is a single simple path
with its prescribed endpoints. Thus all simultaneous replacements
give simple cycles. This proves the dichotomy and the theorem.

## Scope still missing

The tight-cut argument does not turn a general balanced separator
into a minimum cut, or give three disjoint passages through a large
set of prescribed interfaces. The branching theorem requires an
actual ternary assembly with the stated independent ports. Neither
argument forces this structure in an arbitrary graph of minimum
degree three, even assuming a smallest counterexample. An application
to the full question still needs a way to find enough adjustable
ordered passages at affordable total cost, or an alternative covering
the failure of that extraction.
