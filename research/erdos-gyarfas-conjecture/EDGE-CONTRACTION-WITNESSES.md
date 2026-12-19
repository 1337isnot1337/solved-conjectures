# Intersections of odd cycles through specified edges

**Research note, 12 December 2026.** Partial necessary conditions for an
unrestricted minimum counterexample to [Erdős #64](https://www.erdosproblems.com/64).
The conjecture remains open here. This develops
[Ducoffe–Dumitru, Lemmas 2.1 and 3.2](https://arxiv.org/abs/2609.28594)
and [MathLab (Chengyi Fang), Lemma 9.1 and Theorem 9.2](https://hexagonmath.org/pdf/2612.01080v1).
See the [source and overlap record](EDGE-CONTRACTION-SOURCES.md).
Author checks only.

**Earlier cubic result.** [Derek Blair, 4 December](https://github.com/derekblair/math-proofs/blob/9e4de50ffc3e7a27ac37bb4d32cb9320f1bc4653/research/erdos-gyarfas-girth-edge-coverage/GIRTH-UNFORCED.md)
already proved the global cubic near-girth consequence below, with a
count of missed edges, and gave a sharp subcubic example. See also his
[localization argument](https://github.com/derekblair/math-proofs/blob/140bce6598ff9d82e1685cad25df05bd96f4816e/research/erdos-gyarfas-girth-edge-coverage/localization/PROOF.md).
Here the endpoint estimate permits crossings of degree four in the
witness union and the component argument allows higher degrees elsewhere.
For a mixed-length calculation at triangles see [short odd turns](SHORT-TURNS.md).

Assume that a nonempty finite simple graph of minimum degree at least three
with no simple cycle of length $`2^k`$, $`k\ge 2`$, exists. Choose such a graph
$G$ first of minimum order and then of minimum size. Let $L$ consist of
the degree-three vertices and call the remaining vertices high. All paths
and cycles below are simple. Length counts edges. Call a cycle of length
$`P+1`$ for a power of two $`P\ge 2`$ a witness of scale $P$.

## The local obstruction

Fix any component $B$ of $`G[L]`$ and any edge $a$ in $B$. There is an edge
$`e=uv`$ in $B$ such that every witness using $a$ uses $e$, and one of the
following holds.

1. There are witnesses of two different scales through $e$.
2. All witnesses through $e$ have the same scale $`P\ge 8`$. At least one
   endpoint of $e$ lies on a cycle of length at most $`P-2`$ in the union of
   two of those witnesses. They diverge at both ends of $e$.

In particular, take a witness of length $`P+1`$, with $`P\ge 8`$, and suppose
none of its vertices in $B$ lies on a cycle of length at most $`P-2`$.
If the witness uses an edge of $B$, it shares an edge of $B$ with a
**longer** witness. Indeed a smaller scale would give length at most
$`P/2+1\le P-2`$. Every witness uses some edge of $`G[L]`$, since high vertices
are independent and witnesses are odd.

## Required turns at cubic vertices

There is no edge joining two high vertices, since deleting it would keep
minimum degree at least three. Each cubic vertex has a cubic neighbor,
since otherwise deleting the vertex would do the same. Thus $L$ is
nonempty and no component of $`G[L]`$ is a singleton.

For $B$ consider these requirements on a family of witnesses.

- Every edge incident with a vertex of $B$ is covered.
- Whenever a vertex $v$ of $B$ has a high neighbor $h$, some witness
  contains **both other edges** at $v$. Impose this separately for
  each such $h$.

All witnesses together meet these requirements. For the first assertion
take a triangle if possible. Otherwise contract the specified edge.
There are no common neighbors of its endpoints, so the smaller simple
graph has minimum degree at least three. A dyadic cycle there must lift
through the edge, increasing length by one, as in Ducoffe–Dumitru.

For the second assertion write $x,y$ for the two other neighbors of $v$.
If $x,y$ are adjacent take the triangle. Otherwise remove $v$ and add
$xy$. This restores the degrees at $x,y$ and only $h$ has a net loss
among remaining vertices. A dyadic cycle in the smaller graph must use
$xy$, and replacing this edge by $xvy$ gives the required witness.

## Following a common edge

Let $`\mathcal F`$ be **any** family meeting these requirements. For an
edge $b$ let $`F_b`$ be its set of witnesses in the family. An edge is
mixed at a cubic endpoint if the cycles in its set use both possible
continuations there, in the terminology of MathLab.

If an edge $b$ in $B$ is unmixed at an endpoint $v$, let $f$ be its
unique continuation at $v$ and $g$ the third edge. The edge $g$ is
covered, and any witness using $g$ must pair it with $f$. Hence
$`F_b\subsetneq F_f`$. Also $f$ belongs to $B$. Otherwise the second
requirement would pair $b$ with $g$.

Starting at $a$, repeat this step at either unmixed endpoint as long
as possible. The sets strictly increase and the graph is finite. Thus
an edge $e$ mixed at both endpoints is reached, with
$`F_a\subseteq F_e`$. The two choices of continuation at each endpoint
give pairs in $`\{0,1\}^2`$ projecting onto both coordinates. Such a subset
contains two opposite pairs. Choose corresponding witnesses $C,D$.
They share $e$ and take different edges from each other beyond both
its ends. So far no restriction has been put on the lengths in
$`\mathcal F`$.

## The four lengths at an intersection

Suppose these two witnesses have the same scale $P$. Removing $e$ gives
two paths of length $P$ from $u$ to $v$, with different first and last
edges. If they have no common interior vertex, their union gives the
forbidden cycle of length $`2P`$. Otherwise record each common interior
vertex by its distances $`(i,j)`$ along the two paths from $u$. Both
coordinates are injective on this set.

For each of the following expressions its **minimum** over the set is the
length of a cycle through at least one of $u,v$.

```math
 i+j,\qquad 2P-i-j,\qquad P+1+i-j,\qquad P+1+j-i.
```

Indeed the first two take two prefixes or two suffixes, and the other
two take a prefix, the opposite suffix and $e$. At a minimizing vertex
the two pieces have no additional interior intersection, which would
give a strictly smaller value. For two prefixes or two suffixes the
different initial or final edges rule out a doubled single edge.

If there were no such cycle of length at most $`P-2`$, every point would
satisfy

```math
 P-1\le i+j\le P+1,\qquad \lvert i-j\rvert\le 2.
```

The case $`P=2`$ cannot have a common interior vertex. Otherwise the
minimum of $`i+j`$ cannot be $P$ and hence is odd. At a minimizing point
the two coordinates therefore differ by exactly one. Take the shorter
prefix, the suffix on the other path and $e$. The length is $P$. This
is a simple cycle even if the minimizing point for the sum was not
chosen to minimize this third expression. An additional intersection
would decrease the smaller coordinate by at least one and increase the
larger by at least one, violating $`\lvert i-j\rvert\le 2`$. This contradiction
proves the short-cycle alternative. For $`P=4`$ it would require a cycle of
length at most two, impossible in a simple graph.

Applying this to the full family proves the local obstruction.

## A simultaneous consequence

Let $`P\ge 8`$ be a power of two. Suppose no vertex of $B$ lies on a cycle
of length at most $`P-2`$. Then **some requirement for $B$ has every
witness of length at least $`2P+1`$**. Otherwise choose a shorter witness
for each requirement. They must all have length $`P+1`$, and the preceding
mixed-edge argument and four-length test contradict the hypothesis.
The same conclusion holds for $`P=4`$ if no vertex of $B$ lies on a triangle.

For example, if the girth is $`P-1`$ or $`P+1`$ with $`P\ge 8`$, each component
has such a requirement. In a cubic graph it is an actual edge. For
general graphs it may be the two-edge path specified by a high neighbor.
This distinction is essential to the argument. The test does not
exclude different scales sharing an edge or equal scales meeting near
a shorter cycle.

### Sharpness of the intersection test alone

For a power $`P\ge 8`$ take disjoint pairs of branch vertices $u,x$ and
$v,y$. Join $u$ to $x$ by two internally disjoint paths of length
$`P/2-1`$, and do the same from $v$ to $y$. Add $uv$ and an $x,y$ path
of length two, with every interior vertex fresh. The cycles staying on
one side have length $`P-2`$. Every crossing cycle uses both connecting
paths and one choice on each side, giving length $`P+1`$. Choosing the
two opposite pairs of routes makes the divergence at $uv$ exact.
Thus the bound $`P-2`$ cannot be decreased for just the pair of witnesses,
even at cubic endpoints. The example has degree-two vertices and does
not satisfy the counterexample hypotheses.
