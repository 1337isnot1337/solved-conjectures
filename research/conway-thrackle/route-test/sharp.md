# The sharp genus test on a single path or a single cycle

OpenAI Codex and Cinna Davis · 27 December 2026

Consider a finite simple graph with prescribed thrackle data. Two
incident edges meet only at their common vertex and two independent
edges cross exactly once. Give the order of crossings on each directed
edge, the cyclic orders at graph vertices and the signs of the
crossings. These determine an oriented rotation system on the
subdivided graph. Write $`g(S)`$ for its minimum orientable genus on
an edge subset $`S`$, using the inherited orders and signs. Set
$`g(\varnothing)=0`$.

[Jandhyala, Theorem 1.1 and Corollary 6.1](https://hexagonmath.org/pdf/2612.02564v2)
show that genus at least $`h`$ can always be witnessed on at most
$`4h`$ original edges. The sharpness examples for prescribed thrackle
data in that paper have an underlying matching. We obtain the sharp
bound with the underlying graph connected and of maximum degree two.

**Theorem.** For every integer $`h\ge1`$, take a cycle of length
$`4h+1`$ and partition all but one of its edges into $`h`$ successive
paths $`Q_1,\ldots,Q_h`$ of four edges each. There are prescribed
thrackle data such that for every subset of the edges
```math
 g(S)=\#\{i: Q_i\subseteq S\}.                                  \tag{1}
```
Deleting the extra edge gives the same formula on a path of length
$`4h`$. Thus no test of all restrictions to at most $`4h-1`$ edges
decides realizability in orientable genus $`h-1`$, even on a single
path or a single cycle. Here the tests ask only whether each
restriction is realizable, with the prescribed data.

The issue is the **specified orders and signs**. With different
choices every path and every odd cycle has a plane thrackle. These
examples impose no lower bound on the minimum genus of the underlying
abstract graph when the crossing data may be chosen afresh.

## A local pattern with four ports

Give a disk four boundary points in counterclockwise order $`f,a,b,c`$.
The same letters name strands, one from each point. The strands
$`f,a`$ meet at a joint $`x`$ and $`b,c`$ meet at a joint $`v`$.
Direct $`U`$ from the port of $`f`$ through $`x`$ to the port of
$`a`$, and $`V`$ from the port of $`b`$ through $`v`$ to the port
of $`c`$. Prescribe three proper crossings
```math
 P=f\cap b,\qquad R=a\cap c,\qquad T=f\cap c .
```
There is no meeting between $`a,b`$ inside the disk. The two
traversal orders and crossing signs are
```math
 U:\ T,\ P,\ x,\ R,\qquad V:\ P,\ v,\ R,\ T,
 \qquad
 \operatorname{sgn}(P)=-,\quad
 \operatorname{sgn}(R)=-,\quad
 \operatorname{sgn}(T)=+ .
```
A positive sign means that the cyclic order of the outgoing rays is
$`(U^+,V^+,U^-,V^-)`$, where a superscript indicates travel forward
or backward. At a negative sign interchange $`V^+`$ and $`V^-`$.

We claim that this pattern fits an oriented torus minus an open disk,
with the given port order, and fits a disk after any strand is erased.

For the first assertion cap the port boundary and run the four ends
radially to a common vertex $`z`$ in the cap. Its cyclic order is
the reverse of the displayed port order, thus
$`(U^+,V^-,V^+,U^-)`$. Suppress the degree-two joints for this count.
The directed circuits are now $`zTPRz`$ and $`zPRTz`$. They give
four vertices, eight segments and four face walks, of lengths
$`2,3,3,8`$. For clarity, the successive departing rays on those
walks are listed here. A step follows the ray along a segment and
takes the cyclic successor of the returning ray at its far end.

```text
z V-   T U-
z U+   T V-   R U+
z V+   P U-   T V+
z U-   R V-   P U+   R V+   T U+   P V+   R U-   P V-
```

The Euler characteristic of the capped ribbon surface is zero.
Remove a small open disk around $`z`$ to recover the four ports on
a torus with one boundary component. Orientation along its boundary
is as on the original disk.

After any one deletion there is one entire chord and one tail.
The tail starts on the boundary and ends freely inside. Its prescribed
crossings with the chord alternate in sign, starting in the correct
direction. Here is a direct check. With $`U`$ as chord the ports
of $`b,c`$ are on its left. The inward tail from $`b`$ hits $`P`$
with sign minus relative to $`U`$. From $`c`$ it hits $`T,R`$
with signs minus, plus because it travels against $`V`$. With
$`V`$ as chord, $`f,a`$ start on its left. From $`f`$ the signs
relative to $`V`$ at $`T,P`$ are minus, plus. From $`a`$ the sign
at $`R`$ is minus. In each case mark the crossings on the chord
in their prescribed order. Route the tail to its first mark from
its starting side and, if needed, join the two marks on the other
side. Terminate just past the last mark. This gives the required
disk drawing. Further deletions are harmless.

## Putting the pattern into a path

Start from a plane thrackle of a cycle of length $`2h+1`$. For example
place the vertices in cyclic order on a circle and join each vertex
to the one $`h`$ positions further on. This is a single cycle since
$`h`$ is coprime to $`2h+1`$. Each chord leaves $`h-1`$ vertices
on its shorter side, all joined across it in both directions. These
$`2h-2`$ incident ends account for all independent edges. Choose
the points generically to avoid triple crossings.

Along the cycle, partition all but one edge into successive directed
pairs $`f,e`$, where $`e=xy`$ and $`f`$ ends at $`x`$. For one
such pair replace $`e`$ by
```math
 x\xrightarrow{a}u\xrightarrow{b}v\xrightarrow{c}y .
```
In the strip of the old edge $`e`$, run three parallel strands,
$`a,c`$ forward and $`b`$ backward. Straighten the strip to run
to the right in oriented coordinates. Its order from bottom to
top is $`a,b,c`$, with **no** exchange in the strip. Every old
crossing is replaced by parallel crossings. In particular a crossing
of two replaced edges gives a three-by-three array.

At $`x`$ remove a disk with the incoming $`f`$ on the left and
the three outgoing strip positions on the right. Their positive
boundary order is $`f,a,b,c`$. Insert the four-port pattern on
the punctured torus. It contains the new joints $`x,v`$.

At $`y`$ let $`c`$ end on the old radius at the center. Across
from it is the outgoing edge $`d`$ of the original cycle. Bend
$`a,b`$ through the lower half disk around the center, $`b`$
inside $`a`$. Both cross $`d`$ once at distinct points and join
above it at $`u`$. Neither meets $`c`$ in this disk. This is
the ordinary endpoint bend of the
[edge insertion](https://dmtcs.episciences.org/articles/4534/download#page=3).

The four edges $`f,a,b,c`$ now form a path and have exactly their
three required proper crossings $`P,R,T`$, with joints at $`x,u,v`$.
The former neighbor $`d`$ meets $`c`$ at $`y`$ and crosses
$`a,b`$ there. Every old edge independent of $`e`$ meets each of
its three replacements at its former crossing. The disks about
the original vertices are disjoint. In particular if $`d`$ is the
first edge of another pair, the two constructions use opposite
ends of $`d`$. This verifies all meetings, including those between
blocks. The surface is an oriented sphere with $`h`$ handles.

If any block is incomplete in $`S`$, its port pattern can be drawn
in a disk by the deletion property, keeping all exterior marks and
all surviving orders and signs. Replacing each such punctured torus
by a disk proves the upper bound in (1).

## Why each intact block costs a handle

In one intact block, ignore other edges and read the crossings along
the path from the start of $`f`$ to the end of $`c`$. The word is
```math
 T,\ P,\ R,\ P,\ R,\ T.
```
Take as one closed walk the portion from the first $`P`$ to the
second $`P`$. The other runs from the first $`T`$ to the first
$`P`$, then from the second $`P`$ to the second $`T`$, joining
the two pieces at $`P`$ and closing at $`T`$. At $`P`$ the two
walks use complementary adjacent pairs of rays and can be rounded
apart. At $`R`$ they cross properly. They have no other mutual
intersection. Their mod-two intersection is one.

In the constructed surface the walks of an intact block miss the
interiors of all other inserted punctured tori. Their homology
classes lie in the summand of that block's handle. Indeed one can
replace the parts in the punctured sphere by boundary arcs of their
own handle, up to cycles in the punctured sphere. All the latter
cycles vanish in the closed surface, since the boundary circles
separate. Thus walks belonging to different blocks have mod-two
intersection zero.

To compute these pairings from the restricted rotation system,
perturb the walks in a ribbon neighborhood of their graph. That
neighborhood is prescribed by the cyclic orders alone, independent
of the ambient realizing surface. The intersection matrix of the
chosen pairs of walks is therefore a direct sum of nonsingular
two-by-two alternating blocks in **every** realization. The first
homology of a closed orientable surface of genus $`g`$ has dimension
$`2g`$ over $`\mathbb F_2`$. This proves the lower bound in (1).
