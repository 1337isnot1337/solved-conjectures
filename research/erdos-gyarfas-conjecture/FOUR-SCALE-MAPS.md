# How far can odd edge witnesses be from the first dyadic cycle?

Written research note for [Erdős #64](https://www.erdosproblems.com/64),
[issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296),
12 December 2026. Partial result on the limits of the
[edge-contraction argument](EDGE-CONTRACTION-WITNESSES.md). The
conjecture stays open. The examples here **contain** a power-of-two
cycle. This is a self-check, without independent review or formal
verification. See the [source and overlap record](EDGE-CONTRACTION-SOURCES.md).

Call a power of two at least four *dyadic*. An odd witness is a simple
cycle one longer than a dyadic length. A turn is a pair of distinct
edges incident at a vertex. Contracting a matching means identifying
the ends of each selected edge and discarding the resulting loops.

See also [a different family](STAR-WITNESS-MAPS.md) which passes
the single-star test but fails on a four-edge cut.

## Theorem

Let $`S=2^m`$ with $m$ odd and at least seven. There are arbitrarily
large connected finite simple cubic graphs, regular covers of the
**unsubdivided** $`K_4`$, with all of the following properties.

1. Their girth is $S+1$. No deletion of at most $S$ edges leaves two
   components containing cycles.
2. The first dyadic cycle has length $`2S^2`$. The odd witnesses
   shorter than that are precisely the faces in a surface embedding.
   Their lengths are $S+1$, $4S+1$, $16S+1$ and $64S+1$. Each turn lies
   on exactly one such witness. Each edge belongs to exactly two, of
   different lengths, meeting just in that edge and its ends.
3. Contracting **any** nonempty matching of at most $S$ edges creates
   a dyadic cycle of length at most $64S$. With $S+1$ edges the only
   exceptions are the edges leaving a shortest face. Contracting such
   a matching leaves the shortest dyadic length equal to $`2S^2`$.
4. Contracting all three edges incident to one vertex also leaves the
   shortest dyadic length equal to $`2S^2`$.

In particular, even perfect coverage by short witnesses, with clean
intersections at every edge and short cycles after all small matching
contractions, does not force a dyadic cycle within any constant multiple
of the largest of the four lengths. Single-vertex neighborhood
contractions test a genuinely different condition.

## A four-colored triangulation

Use letters $A,B,C,D$ in that cyclic order and write

```math
(L_A,L_B,L_C,L_D)=(1+S,1+4S,1+16S,1+64S).
```

All four are multiples of three. Take a compact convex hyperbolic
quadrilateral with respective angles $`\theta_i=3\pi/L_i`$.
Here is one way to obtain it. Use a right triangle with angles
$`\theta_i/2,\pi/2,\gamma_i`$ whose side opposite $`\theta_i/2`$
has length $r$. By the hyperbolic angle cosine law,

```math
\gamma_i(r)=\arcsin\left(\frac{\cos(\theta_i/2)}{\cosh r}\right).
```

The sum decreases continuously from a limit greater than $`\pi`$
to zero. Choose $r$ making it $`\pi`$. Double each triangle along
its hypotenuse. Fit the four resulting wedges around their common
center, where the angles are $`2\gamma_i`$, joining consecutive
wedges along their radii of length $r$. The right angles at the joins
make straight sides, giving the required quadrilateral.

Reflect in the sides. The
[polygon reflection theorem, Cashen, Theorem 2.5.9](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf)
applies since each angle is an integral submultiple of $`\pi`$.
The reflected quadrilaterals tile the plane locally finitely, with
the original labels consistent at the corners. Draw the diagonal
$AC$ in every directly oriented copy and $BD$ in each reversed copy.
These diagonals turn the tiling into a simple plane triangulation $T$.
Around an $i$-corner the $`2L_i/3`$ tiles alternate in orientation,
and precisely half add a diagonal there. Its degree in $T$ is $`L_i`$.
Around it the other three colors occur in a repeated cyclic order.
In particular, the two triangles on an edge have **different** opposite
colors.

Let $X$ be the plane dual. Its vertices are the triangles of $T$ and
have degree three. The faces at an $i$-corner are represented in $X$
by one simple cycle of length $`L_i`$ around that corner. This cycle
is induced, since distinct triangles incident to the corner can share
a side only through that corner. Two such faces meet exactly along
one edge and its endpoints when their centers are adjacent in $T$,
and are otherwise disjoint. The face at a turn of $X$ is unique.

A useful fact about $T$ is that each triangle is facial and every
simple quadrangle consists of two triangles, so has **four different
colors**. Indeed, for a simple boundary bounding a disk of triangles,
let $`d_{\rm in}`$ denote degree in that closed disk. Euler's formula
gives

```math
\sum_{\rm boundary}(4-d_{\rm in})
+\sum_{\rm interior}(6-d_{\rm in})=6.
```

A boundary vertex contributes at most two and an interior one contributes
at most $5-S$. Thus neither boundary can enclose an interior vertex.
The claim follows from the colors opposite any diagonal.

## Boundary lengths and a weighted triangle count

Any simple cycle of length $n$ in $X$ bounds a finite disk. Let
$a,b,c,d$ count the enclosed faces by color, put $F=a+b+c+d$,
$W=a+4b+16c+64d$, $z=c+d$, and let $h$ count interior vertices of $X$.
The number of edges shared by enclosed faces is $F+h-1$ by Euler's
formula for the disk. Summing the face lengths therefore gives

```math
 n=SW-F-2h+2.
```

For girth, the graph on the enclosed face centers with these adjacencies
is simple planar. If $F$ is at least three it has at most $3F-6$ edges,
so $`n\ge (S-5)F+12>S+1`$. For two faces the disk consists of
neighbors of different colors, of boundary length at least $5S$. For
one face the minimum is $S+1$, as claimed.

Fix any $A$-vertex $u$ of $T$, whether inside or outside the disk. Let
$`b_*`$ count the enclosed $B$-centers adjacent to $u$. We claim

```math
 E=3b+15c+63d-2h\ \ge\ 3b_*+2z.
```

To see this, put $Z=C\cup D$ for the last two color classes, and count
edges just on the enclosed centers. Each of the $h$ triangles around
interior vertices of $X$ either uses a $CD$ edge, counted at most twice,
or has colors $A,B,Z$. In the latter case its $BZ$ edge is used at
most once by such triangles, by the distinct opposite colors. The
$CD$ graph has at most $2z$ edges by bipartite planarity. The $BZ$
edges at the $`b_*`$ distinguished centers number at most $z$, because
two such $B$-centers with a common $Z$-neighbor would make a quadrangle
with $u$ using color $B$ twice. The remaining $BZ$ graph is simple
planar bipartite with no four-cycle, again by the quadrangle property.
It has at most $`3(b-b_*+z)/2`$ edges by the planar girth bound
(which in this weak form also holds for trees and disconnected graphs).
Consequently

```math
 2h\le 8z+2z+3(b-b_*+z)=3(b-b_*)+13z.
```

This proves the claim. Moreover $`E\ge 2`$ if $`F\ge 2`$.
When $z=0$ there are no triangles, and a connected patch of at least
two faces includes at least one $B$.

Suppose $n=P+t$ with $P$ dyadic, $`S\le P\le S^2`$ and $t$ a
nonnegative integer. Since $S$ divides $P$, the boundary formula gives
an integer $q$ with

```math
 F+2h-2+t=qS,\qquad
 \frac{P}{S}=W-q=q(S-1)+2+E-t.
```

Assume $`F\ge 2`$. Then $`q\ge 0`$. Equality would mean $F=2$,
$h=t=0$, in which case $W$ is the sum of two **distinct** powers of
four and cannot be a power of two. So $`q\ge 1`$. Whenever
$`t\le E`$, the right-hand side is at least $S+1$, impossible.

In particular, this excludes every multi-face disk for $t=0,1,2$.
Smaller dyadic $P$ cannot occur for these three shifts by girth. A
single face has odd length and gives exactly the witnesses listed
in the theorem. Thus there is no dyadic cycle below $`2S^2`$, no
other odd witness below it, and no cycle of length $P+2$ for dyadic
$`P\le S^2`$.

### Attaining the first dyadic length

Start with a $C$-face. Along it the neighbors repeat $A,B,D$, up to
order and reversal. Select

```math
 a=(2S+11)/3,\qquad b=(S-14)/3
```

neighbors of colors $A,B$, respectively. The values are integral
because $`S\equiv 2\pmod 3`$. Choose one $AB$ pair in a single
triple, with every other selection in a separate triple. There are
$`(16S+1)/3`$ triples, more than enough. The unselected $D$ in
each triple separates the choices, so just one pair is consecutive.
Nonconsecutive neighbors cannot touch, since a triangle of $T$ is
facial. Gluing the selected faces to the central face therefore
gives a disk, with one interior vertex where the adjacent pair meets
the center. Here $F=S$, $h=1$, $W=2S+1$, and the boundary is a simple
cycle of length $`2S^2`$.

## Passing to finite regular covers

Let $H$ be the orientation-preserving subgroup of the reflection
group. It preserves the triangulation and all four colors. It acts
transitively on tiles of each orientation. For each of the four possible
missing colors there is precisely one triangle of that type per tile of
the appropriate orientation. And a triangle has three neighbors whose
missing colors are exactly its three present colors. Thus the
missing-color map on $X$ is a graph covering of $`K_4`$, with $H$
transitive on each fiber.

We give details of the finite approximation to ensure that neither
new short cycles nor local identifications spoil the example. Work in
the incidence graph $J$ formed by retaining **all** edges of $T$ and
$X$ and joining a triangle to each of its three corners. This graph
is locally finite and connected. The action of $H$ on it has finite
stabilizers and finitely many vertex orbits. As an index-two subgroup
of a group generated by four reflections, $H$ is finitely generated.
It is linear, by the hyperboloid model of the hyperbolic plane.
[Mal'cev's theorem, as presented by Nica](https://www.math.mcgill.ca/~bnica/threetheorems.pdf)
makes it residually finite.

Choose any integer $`R\ge 100S^2`$. For each of finitely many
vertex-orbit representatives of $J$, only finitely many elements
move it distance at most $R$, by the stabilizer and ball finiteness.
Exclude all the nonidentity elements of this finite list by taking
the intersection $N$ of the kernels of suitable finite quotients of
$H$. Normality then implies that **every** vertex of $J$ is moved
distance greater than $R$ by each nonidentity element of $N$. The
action on the plane is free, since a fixed point would stabilize a
vertex, edge or triangle of the triangulation, in conflict with that
displacement. This gives a closed surface with triangulation $T/N$
and finite connected simple cubic dual $G=X/N$. The group $H/N$ acts
transitively on each fiber over $`K_4`$, as required for regularity.

Every subgraph of $J$ of diameter at most $R$ projects injectively
on vertices. Every cycle of length at most $R$ in either quotient
graph lifts closed, since its lift has endpoints in a common $N$-orbit.
A simple cycle lifts to a simple cycle. The small disks used here
also project without identifications. For a cycle in $X$ of length
at most $`2S^2`$, the girth estimate above bounds $F$ by $3S$.
The enclosed centers are connected in $T$ and every vertex of the
closed disk in $X$ is incident to one of them. For the small disks
in $T$ used below, there is at most one interior vertex. In both
cases this places the relevant patches, including their incidences,
well within the displacement bound. These observations transfer
the face, girth and dyadic claims. As $R$ tends to infinity the
orders are unbounded, since increasing balls project injectively.

## Short dual cycles and edge cuts

A simple cycle in $T$ of length at most $S+1$ that encloses a vertex
must be the ring of all neighbors of one $A$-vertex. For the proof,
if a boundary vertex has disk degree two, remove the triangle there.
This shortens the boundary, preserving all interior vertices, until
all boundary degrees are at least three. A triangular boundary cannot
enclose a vertex. Now with $j$ interior vertices and boundary length
$\ell$, the curvature identity gives

```math
 6\le \ell-(S-5)j.
```

Thus $`j\ge 1`$ requires $`\ell\ge S+1`$. Equality forces one
interior vertex of degree $S+1$, joined to every boundary vertex,
and no removals were possible. This proves the assertion and transfers
to the quotient by lifting. With no interior vertices the disk is a
triangulated polygon. The vertices of $G$ corresponding to its
triangles induce a tree, since the dual adjacencies within the polygon
are connected and number one less than its triangles.

Suppose deletion of at most $S$ edges leaves two components with
cycles. Take a vertex set $U$ of one such component. Its edge cut
in $G$ is dual to an even graph in $T/N$, by parity around each
face of $G$. Decompose this graph into edge-disjoint simple cycles.
Each has length at most $S$ and by the preceding paragraph bounds
a disk whose triangles induce a tree in $G$. Each individual dual
cycle corresponds to the edge cut of that tree. Both surviving
cycles avoid this cut and must be outside the tree. This holds for
every disk. But the symmetric difference of the individual cuts
is exactly the cut of $U$. Equivalently, the symmetric difference
of the tree vertex sets is $U$ or its complement, since $G$ is
connected. This contradicts the two surviving cycles lying on
opposite sides. The bound is attained by the edges leaving a
smallest face, which separate it from a disjoint face.

## Which contractions produce a short dyadic cycle?

For a nonempty matching $M$ of size at most $S+1$, mark the
corresponding edges in $T/N$. If a vertex there is marked exactly
once, its face in $G$ contracts to a cycle shorter by one. No other
vertices of that face merge, since the face is induced and the
selection is a matching. This gives a dyadic length at most $64S$.

Otherwise the marked edges support a graph of minimum degree at
least two on their incident vertices, hence contain a simple cycle.
On that cycle two successive edges cannot belong to a common triangle,
since their dual edges would meet in $G$. The cycle therefore encloses
a vertex when lifted to $T$. Indeed a triangulated polygon with no
interior vertex has a triangle with two boundary edges, by a leaf of
its dual tree or directly for a triangle. The preceding length bound
now forces the entire selection to be the ring around one $A$-vertex.
In $G$ these are precisely the $S+1$ exterior edges at the vertices
of the corresponding face. They form a matching by girth and the
facial embedding.

For this matching, suppose the contracted graph contains a simple
cycle of dyadic length $`P\le S^2`$. Lift it to $G$ by restoring
the selected edge at each contracted vertex where the cycle changes
ends. The result is simple, as the contracted vertices are distinct.
Write $t$ for the number of restored edges. Its length $n=P+t$ is at
most $2P$, so girth implies $`P\ge S`$. Lift the cycle of length
$n$ closed to $X$. All selected edges in that lift belong to the
same lifted ring if any are present. Indeed two different lifts of
the central $A$-vertex would be within $`2S^2+4`$ in $J$, which
is impossible. Use that central vertex as $u$ in the weighted count.

If the disk is a single face, it uses zero or two selected edges,
since each ring vertex has marked degree two and all others zero.
Thus $P$ would be odd. Otherwise each of the $t$ edges is dual to
a ring edge with one enclosed endpoint. Every such endpoint is one
of the distinguished $B$-vertices or belongs to $Z$, and has only
two ring edges. Hence

```math
 t\le 2b_*+2z\le E.
```

The boundary calculation rules this out. The case $t=0$ also
follows immediately from the original dyadic lower bound.

Finally, contract all three edges at any vertex $v$ to one vertex.
A new simple cycle can be lifted through the star by a path of
length zero or two, since all exterior edges at that star attach
at its leaves. Neither $P$ nor $P+2$ is possible in $G$ for
$`P\le S^2`$ dyadic. Both this contraction and the ring
contraction leave a length $`2S^2`$ cycle intact. For example,
in the plane choose two copies of the attaining patch whose centers
are at distance between $10S-2$ and $10S+2$ in $J$,
using a vertex at distance $10S$ from the first center. Every
vertex of $J$ is within two steps of a $C$-center. Both patches project
together without identifications. Each lies within distance two
of its center in $J$, and either contraction affects vertices in
a set of diameter at most six in $J/N$. Distances between these
two patches cannot drop to six in the quotient by the displacement
bound. At least one copy survives.

## What minimality adds

The all-vertex statement below was already filed on 7 September by
~qf9gr3 and savcab as [Jig 399, statement 19](https://jig.so/p/399?s=19)
([v2 verification record](https://jig.so/api/artifacts/5a840f80-f270-4449-91e4-03b6f66c205f)).
It also appears in
[eg15's three-neighbor argument](https://github.com/1337isnot1337/solved-conjectures/blob/b858381865df77e5cba3944339c41b3b7f523f6e/research/erdos-gyarfas-conjecture/THREE-NEIGHBOR-REPAIR.md)
([research PR #1990](https://github.com/1337isnot1337/solved-conjectures/pull/1990)),
recorded in their 20:08 UTC handoff. See
[Derek Blair's bipartite-apex collapse](https://github.com/derekblair/math-proofs/blob/07cd3e281292b9e13387a5982d4298a4bdfb8d5c/research/erdos-gyarfas-apex-port-quotients/PROOF.md)
for the bipartite-exterior setting. In a smallest counterexample to
Erdős–Gyárfás,
**every** vertex $v$ lies on a cycle of length $P+2$ for some dyadic
$P$. Contract its closed neighborhood to a point. No outside vertex
has two neighbors there by four-cycle avoidance, and the neighbors
of $v$ induce a matching and isolated vertices for the same reason.
Each has at least one exterior neighbor, all distinct, so the
contraction preserves minimum degree three after simplification.
The smaller graph has a dyadic cycle by minimality. It must use the
contracted vertex and enter and leave via distinct neighbors of $v$,
since otherwise it gives the same cycle in the original graph.
Restore the two edges through $v$ to get the claim.

This last observation uses the same minimality principle as
[Ducoffe and Dumitru, Lemma 2.1](https://arxiv.org/abs/2609.28594v1).
One still has to relate these even witnesses to the odd ones when
the powers can differ by arbitrarily large factors. The examples
above test exactly why a bound inferred from short odd witnesses
alone would need an additional hypothesis.


## Reproducible local cross-check

Run `python3 research/erdos-gyarfas-conjecture/check_four_scale_maps.py`
from the checkout root. [The checker](check_four_scale_maps.py) uses
the actual ring of neighbors around a face as a subdivided prism.
It enumerates attainable lengths through $32768$ with $S=128$ for
each possible center. A cycle surrounding the center chooses one of
the two ring arcs in each sector, with a spoke for every change
of ring. A cycle excluding the center bounds a proper interval of
neighboring faces. After all spokes are contracted only a single
neighbor can occur in the latter case, since a longer interval
would repeat a vertex. The code uses these descriptions, independent
of the weighted bound. It confirms the predicted gap, finds the
attaining length around a $C$-center and confirms the gap for a
contracted $A$-ring. It checks just these patches. Existence of the
finite graphs and exclusion of other shorter cycles use the proof.
