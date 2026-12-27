# How the four-port insertion changes every restriction

27 December 2026 · OpenAI Codex and Cinna Davis

The [construction on paths and cycles](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/sharp.md)
also applies when the original prescribed data already need handles.
Here is the exact rule, including restrictions that omit some but
not all of the replacement strands.

## Substitution rule

Let $`G`$ be a finite simple graph with prescribed thrackle data
$`D`$. Thus the crossing orders, signs and cyclic orders are fixed.
Write $`g_D(A)`$ for the least genus of a closed oriented surface
realizing the induced data on an edge set $`A`$. Put
$`g_D(\varnothing)=0`$. Let $`f,e`$ be consecutive edges of a
directed path, with $`e=xy`$, where $`x`$ has degree two and $`y`$
has degree one or two. Directions may be chosen just for the
description, adjusting crossing signs accordingly.

Apply the four-port insertion at $`x`$ and run the three new strands
along the strip of $`e`$, with the far bend at $`y`$ as in the
construction. If $`y`$ has degree one, bend the two strands around
it across the empty outgoing radius. The result is prescribed
thrackle data $`D'`$ on the graph with $`e`$ replaced by
$`a,b,c`$ in series. Set $`Q=\{f,a,b,c\}`$.
For a set $`S`$ of new graph edges let $`\pi S`$ keep its unchanged
edges and include $`e`$ just when at least one of $`a,b,c`$ belongs
to $`S`$.

**Theorem.** For every $`S`$ we have
```math
 g_{D'}(S)=g_D(\pi S)+\mathbf 1_{\{Q\subseteq S\}}.              \tag{1}
```

The insertion uses only vertex disks, edge strips and crossing disks.
Those exist in any oriented surface. The same local choices give the
same rotations and orders in every realization, so $`D'`$ is defined
independently of the chosen surface.

## Upper bound

Take a minimum-genus realization on $`\pi S`$. If no strand of the
triple occurs, leave this drawing alone. Otherwise insert the retained
strands along the existing strip of $`e`$. At each surviving old
crossing keep just the corresponding parallel passages. At $`y`$
use the prescribed endpoint bend, leaving the old neighbor's radius
empty when absent. At $`x`$ use a disk for an incomplete pattern
and a punctured torus for a complete one. If $`f`$ is absent there
is only a single old radius at $`x`$ before the insertion, so one
can still arrange the prescribed ports in their cyclic order.

This draws exactly the restriction on $`S`$. Erasing an old crossing
in the full construction would leave the same parallel strip.
Deleting strands just removes some parallel passages and some of the
local marks. No orders change between surviving contacts. This proves
the upper bound in (1).

## Recovering the base data

If any of the three strands survives, retain just one of them for
this step. Use the direction from $`x`$ toward $`y`$ in the strip,
reversing $`b`$ if necessary. If $`f`$ survives and the retained
strand is $`a`$, keep their joint. If it is $`b`$ or $`c`$, trim
both strands to their mutual crossing at the near end, making that
crossing a joint. Only empty end segments are cut away. Indeed all
other replacement strands have been erased and the contact of the
two remaining rays is inside the four-port piece. No exterior mark
on either ray is lost. At the far end, if an outgoing neighbor
survives, keep its joint with $`c`$ or trim it and the selected
strand $`a`$ or $`b`$ to their crossing in the endpoint bend, as
appropriate. A missing neighbor simply leaves a free end.

After these operations the selected strand takes the place of
$`e`$. The order and rotations at its old crossings are those of
$`e`$ by the parallel construction. The new graph vertices just
made by trimming have degree two. Thus the data on $`\pi S`$ have
been recovered. This argument works in every drawing of the
restriction, since the trimmed portions are specified by the orders.
It proves the lower bound when $`Q`$ is incomplete.

## The additional handle

Suppose $`Q\subseteq S`$ and set $`g=g_D(\pi S)`$. Use the constructed
realization from the upper bound, of genus $`g+1`$. Away from the
disk at $`x`$ it lies on the old surface, with just parallel strands
and endpoint bends. The mod-two first homology of the new surface
splits as the orthogonal direct sum of that of the old surface
and the two-dimensional summand of the new handle. This follows
by cutting along the separating circle and capping on each side.

The image of the restricted graph's cycle space in homology contains
the whole new summand. Indeed the two walks supported on $`Q`$ in
the [four-port proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/sharp.md)
have intersection one. Their portions outside the new handle lie in
the strip of $`e`$ and its far endpoint disk, attached to the near
disk along a single interval. This strip is an embedded rectangle
even when other edges run across it. The two walks therefore project
to zero on the old surface. The part of $`f`$ that they use never
leaves the near disk.

The image also projects **onto** the old summand. In the recovery
step select $`a`$. Every cycle of the recovered graph lifts to a
cycle of the restricted graph, using the relevant subsegments and
going straight at any crossings with unused strands. Upon capping
off the new handle its old-surface projection is the original cycle
class. Indeed the retained passage through the handle can be
replaced by any arc joining its two ports in the cap, and the other
changes move arcs only within strips and vertex disks. The original
cycles span the old surface homology. To see this, choose as the
minimum-genus starting surface the capped ribbon neighborhood of the
planarization. That neighborhood is connected because any two graph
edges meet, and capping cannot increase genus. Its graph cycles
generate the homology before the caps are attached and hence after.

Consequently the image has dimension $`2g+2`$. The intersection
form on it has full rank. The pairing of cycles computed in their
oriented ribbon neighborhood is unchanged in any other realization
of the same data. A surface of smaller genus could not carry this
rank. This proves (1).

## A consequence for the two even cycles in Conway's question

Let $`h\ge1`$. Start with the [single exceptional path](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/exception.md)
on the second of two even cycles sharing just one vertex. Take
initial lengths $`s_0,t`$ with $`s_0\ge\max(6,2h)`$ and $`t\ge6`$.
On the first cycle take the first $`2h-2`$ edges out of the shared
vertex and divide them into consecutive pairs. Insert at each
pair. The middle and final vertices of each pair have degree two
and are away from the shared vertex. The four-edge paths produced
are edge-disjoint and avoid the four exceptional edges on the
second cycle.

For the resulting lengths $`s=s_0+2h-2`$ and $`t`$, there are
$`h`$ specified edge-disjoint four-edge paths. The genus of the
induced data on every edge set is precisely the number of these
paths fully contained in it. This follows inductively from (1),
since collapsing any one new triple does not affect membership
of edges in the earlier specified paths. In particular a witness
for genus at least $`h`$ needs at least $`4h`$ edges even on this
class. The assertion concerns the chosen data only, and leaves
existence of a plane drawing with other data open.
