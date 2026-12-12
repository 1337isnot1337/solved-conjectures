# Exceptional vertices and paired cubic components

**Research note for [Erdős problem 64](https://www.erdosproblems.com/64), 12 December 2026.**
This is a partial written argument for [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
It has no independent review or formal verification.

Suppose a nonempty finite simple graph of minimum degree at least three
exists without any simple cycle of length $2^k$ for $k\ge 2$. Among all
such graphs choose $G$ of least order, then fewest edges. Write $n$ for its
order and call $4,8,16,\ldots$ dyadic. Different occurrences of a dyadic
length can use different exponents. All paths below are simple.

The results concern the unrestricted minimum, including the two-connected
case. A comparison need not preserve two-connectivity. The strongest local
conclusion is that any two consecutive arrows defined below force cycles
of lengths $D+1,D+2,D+3$ for a common dyadic $D$. In particular the
comparison itself misses the target length $D$.

## Set-up and earlier results

Write $H$ for the vertices of degree at least four and $L$ for the cubic
vertices. The set $H$ is independent by edge minimality. Every cubic
vertex has a cubic neighbor, since otherwise deleting it preserves minimum
degree three. Each cubic vertex with two high neighbors gives an edge
between them in the graph $M$ on $H$. This graph is simple and has no
4-cycle, since a parallel pair or a square would lift to a square or an
octagon in $G$. See [Ducoffe and Dumitru, Lemmas 3.2 and 3.5](https://arxiv.org/abs/2609.28594).

Consider a component of $G[L]$ consisting of an edge $uv$. Deleting
$u,v$ must lower a remaining degree below three, so some high vertex $a$
of degree four sees both. No second vertex sees both. The other high
neighbors $p,q$ of $u,v$ respectively are distinct. Denote the five
edges $au,av,uv,up,vq$ by $T(a;p,q)$, calling $a$ the center and $p,q$
the outside vertices. One center cannot serve two such components.
Their four outside vertices would be distinct by simplicity of $M$, and
removing the two components and the center would preserve minimum
degree three. These facts are in [MathLab, version 2, Section 4](https://zenodo.org/records/25118064),
building on the [component deletion argument](https://doi.org/10.5281/zenodo.21574476).

For each $T(a;p,q)$ draw arrows $a\to p$ and $a\to q$. The underlying
simple graph $J$ is a subgraph of $M$. Between $a$ and either outside
vertex the component gives paths of lengths 2 and 3. Between the outside
vertices it gives length 3, or length 4 through $a$.

A useful fact about inserting a new $T$ is that a cycle using its edges
is either the inner triangle or uses a single path of the types just
listed. Indeed, the three vertices where the insertion meets the rest of
the graph cannot support four distinct ends of disjoint path segments.
Two segments meeting at the center combine into the length-four option.
When lifting a path we must avoid introducing an extra old vertex that
could already occur in the rest of the cycle. In particular a length-four
transit through the center may be lifted through that same center.

## No triangles in the arrow graph

**Proposition 1.** The graph $J$ is triangle-free.

A directed triangle lifts to an octagon by taking lengths 3, 3 and 2
in the three different components. For the other orientation we have
$T(a;x,b)$ and $T(b;x,t)$. The four labels are distinct, since $t=a$
would duplicate $ab$ in $M$.

Delete the four cubic vertices of these components and insert
$T(b;x,a)$ using two fresh vertices. The degrees of $a,b,x,t$ each
decrease by one. All other surviving degrees stay unchanged, so the
smaller simple graph must contain a dyadic cycle.

Every new transit from $b$ to $x$ or $a$ lifts with the same length
using the old component centered at $b$ or $a$, respectively. A transit
from $a$ to $x$ of length 3 lifts in the original component centered at
$a$. One of length 4 already visits $b$, so use a two-edge path from
$a$ to $b$ and one from $b$ to $x$, with one deleted vertex from each
component. The lifts stay simple. This contradiction proves the claim.

The transitive case is the extra restriction here. The interval in
[MathLab, Theorem 4.4](https://hexagonmath.org/pdf/2612.01080v1)
for a triangle with one sink is only $[5,7]$.

## Consecutive arrows

**Proposition 2.** Suppose $a\to b\to x$. Delete the two corresponding
cubic components and call the remaining graph $F$. There is a path
from $a$ to $x$ in $F-b$ of length $D-3$ for some dyadic $D\ge 8$. In $G$ it
extends to three cycles of lengths $D+1,D+2,D+3$.

Write the components as $T(a;p,b)$ and $T(b;x,q)$. All five high
vertices are distinct by simplicity and Proposition 1. The losses at
$a,b,p,x,q$ are respectively $2,3,1,1,1$. Insert $T(b;a,x)$.
The degrees now suffice, and two vertices have been saved. Transits from
$b$ to $a$ or $x$ lift using one of the original components. The transit
of length 4 between $a$ and $x$ lifts via $b$ as before. Thus a forced
dyadic cycle uses the length-three path between $a$ and $x$, leaving
the asserted path in $F$. The vertex $b$ has degree one there, so cannot
lie on the path. The high vertices $a,x$ are nonadjacent, excluding
$D=4$.

The deleted components between them, joined at $b$, give all lengths
4, 5 and 6, disjoint from the path except at its ends. This proves the
cycle assertion. It also forbids every path from $a$ to $x$ in $F-b$ of lengths
$D-4,D-5,D-6$. In particular the asserted path admits no shortening by
one, two or three edges within $F-b$ that preserves simplicity.

## Two arrows entering a common vertex

**Proposition 3.** Suppose $a\to x\leftarrow b$ with $a\ne b$. In
the graph $F$ obtained by deleting both corresponding cubic components
there are paths from $a$ to $b$ of lengths $D-2$ and $D'-3$ for some dyadics
$D,D'\ge 8$. The second path avoids $x$ if its two remaining neighbors
in $F$ are adjacent and $d_F(x)=2$.

Write the two components as $T(a;x,p)$ and $T(b;x,q)$. Again the
five labels are distinct. Here $p=q$ would give a square in $M$.
The losses at $a,b,x,p,q$ are $2,2,2,1,1$. Insert one new vertex joined
to $a,b,x$. The transits of length 2 from $x$ lift directly, leaving
only $a$ to $b$ as a possible new transit of a dyadic cycle. This
gives $D-2$. Independently insert $T(x;a,b)$ into $F$. The same
argument as for Proposition 2 leaves only the transit of length 3
from $a$ to $b$, giving $D'-3$.

A path of length 2 between $a,b$ in $F$ would avoid $x$ since $H$ is
independent. Together with a length-six route through the two components
and $x$ this gives an octagon. Length 1 is impossible as well.
If $x$ has degree two in $F$ with adjacent neighbors, a path of length
$D'-3$ through $x$ could be shortened to $D'-4$ by skipping $x$.
A length-four route via the deleted vertices and $x$ would then close
a dyadic cycle. This proves the last assertion, which applies whenever
$x$ is itself a center.

In particular, if two incident edges in $J$ have different tails,
their other ends cannot be adjacent even in $M$. In the directed case
use the same length-six route as above. The third edge would require a
different cubic vertex, since neither removed component gives that
edge. In the common-target case this follows from the exclusion of
length 2. The common-tail case is different, because the two arrows then
use the same component.

## Deleting arbitrary cubic components

For any nonempty proper family of components of $G[L]$, delete their
vertices $W$. Keep the other cubic vertices $U$ and precisely the high
vertices $S$ with neighbors in $U$. For $x\in S$ put $r_x=|N(x)\cap U|$.
Take the edges of $M[S]$ whose cubic middle vertices lie in $W$, and let
$t_x$ count the triangles of this graph through $x$. Let $t$ be the
total number of these triangles.

**Proposition 4.** Some $x\in S$ satisfies $r_x+t_x\le 2$. At least two
do if $2(|U|+|S|+t)\le n$.

To the retained graph add a fresh cubic vertex joined to the three
labels of each such triangle. No two triangles share an edge, since
$M$ has no 4-cycle. Thus $3t\le |W|$. Any simple cycle through one or
more fresh vertices lifts with its length unchanged. At each fresh
vertex replace the transit by the corresponding two-edge path through
a deleted cubic vertex. These middle vertices are all distinct because
the triangles share no edge. This also proves that adding all the
vertices simultaneously is legitimate.

The graph obtained has order $m=|U|+|S|+t\lt n$, is nonempty, and has
degrees $r_x+t_x$ on $S$ and three elsewhere. Hence there is a deficient
vertex as asserted. If it is unique and of degree one, delete it. Its
neighbor is cubic, leaving a unique vertex of degree two. With one
degree-two vertex, identify that vertex in two otherwise disjoint copies
of the graph. Every cycle stays in a single copy and all degrees are
at least three. This is impossible if $2m\le n$.

The usual argument for one deleted component is the case of no added
vertices. The correction by $t_x$ requires all three edges of the
triangle to come from deleted vertices. Including even one retained
middle vertex can invalidate the lift.

## When the cubic vertices are connected

Deleting whole components has no force in this case. The following
comparison also applies independently of connectivity. Let $x$ be high
and $u,v$ two nonadjacent cubic neighbors of $x$, each with two high
neighbors. Denote their respective cubic neighbors by $s,t$.

**Proposition 5.** In $`G-\{u,v\}`$ there is a path from $s$ to $t$ of length
$D-2$. If $d(x)\ge 5$ and $s,t$ are nonadjacent, there is also a
path from $s$ to $t$ of length $D'-1$.

The vertices $s,t$ are distinct by square exclusion. The second high
neighbors of $u,v$ are distinct for the same reason. They lose only one
incidence each. Insert one fresh vertex adjacent to $s,t,x$ after the
deletion. This restores both $s,t$ to degree three and leaves $x$ with
degree at least three. Transits between $x$ and $s$ or $t$ lift directly
using $u$ or $v$. A forced dyadic cycle therefore gives the first
path. Under the additional hypotheses insert the edge $st$ instead,
which proves the second assertion. Neither argument requires the
paths to avoid $x$.

## Checks, overlap and scope

For the comparisons in Propositions 1–3 there is a short reproducible
local check. For each inserted $T$, take the six simple paths with
distinct ends in its three labels. For each path look for an old path
of the same length with the same ends using a subset of the same
internal high vertices. For the inserted star there are three paths.
Enumeration of edge subsets on 12 December 2026 gave the following
numbers of missing paths.

| Insertion | Paths tested | Missing transits |
| --- | --- | --- |
| Transitive triangle | 6 | none |
| Consecutive arrows | 6 | $a$ to $x$ of length 3 |
| Two incoming arrows, star | 3 | $a$ to $b$ of length 2 |
| Two incoming arrows, triangle | 6 | $a$ to $b$ of length 3 |

The preceding proofs give the actual lifts. This check only concerns
the small inserted and deleted graphs.

The [project claim](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7658365718)
concerns exceptional degrees, separate from the equal-half cut
arguments. The 12 December literature check compared the [1997
question](https://doi.org/10.1016/S0012-365X(96)00173-2), the
[public claim tracker](https://www.erdosproblems.com/forum/thread/64),
the [two-edge reduction](https://arxiv.org/abs/2609.28594v1),
[MathLab on Hexagon](https://hexagonmath.org/pdf/2612.01080v1) and the
[later Zenodo version](https://zenodo.org/records/25118064). Both
versions contain the marked-triangle interval argument. Related
arguments include [Doshi on critical components](https://github.com/adoshi-6/3-core-critical-girth),
[rosharma719 on the component quotient](https://github.com/rosharma719/erdos64/blob/consolidated/canonical/defect.md),
[Cameron-Lyons on degree-three components](https://github.com/Cameron-Lyons/formal-math-lab/blob/38106d72c9812c4edcfb8de714539c71d40d2506/erdos/64-power-of-two-cycles/notes/degree-components.md)
and the [EvanDashRust density argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/DimerDensityGap.md).
The comparisons here change which high vertex centers a pair and
preserve the available path lengths through the deleted components.
The [author's audit](https://github.com/FragileTech/hypostructure/blob/ce38eab15f90798d11e2455d7df769571e77e5fe/audits/erdos-64-red-team/lean-vs-paper-discrepancies.md)
records unresolved cases of the August exhaustion proposal.

The screen is bounded. It confers no priority and supplies no proof of
the full conjecture. These restrictions can be vacuous for cubic graphs
or when few cubic vertices have two high neighbors. The remaining
problem includes the two-connected case even with the restrictions.
