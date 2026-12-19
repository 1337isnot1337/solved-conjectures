# Intersections of three odd witnesses near the girth

Research for [issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296),
12 December 2026. Partial results for Erdős–Gyárfás. Written proof,
author checks only. See the [source record](EDGE-CONTRACTION-SOURCES.md)
and the [earlier two-path argument](EDGE-CONTRACTION-WITNESSES.md).
These results do not assume that the cycles being counted are shortest
cycles or that they form the faces of an embedding.

A turn consists of two edges incident at a vertex. Graphs are finite
and simple. All paths and cycles are simple. Fix an integer $L$ and a
family of distinct cycles of length $L$ in a graph of girth $g$.
All multiplicities below count members of the chosen family.

## Two obstructions

1. **Edge coverage.** Suppose $L$ is odd and at least five, $`4g>3L`$, and a nonempty
   cubic graph has a family covering each edge once or twice. Then
   there is a cycle of length $`2(L-1)`$. More locally, if the
   family covers all edges but this cycle length is absent, then
   for **each** member of the family some edge used at least three
   times has an endpoint at distance at most one from that member.
2. **Turn coverage.** Suppose $`P\ge 16`$ is a power of two,
   $L=P+1$, $`g\ge P-2`$, and a cubic graph has no cycle of
   length $P$ or $2P$. Counting all cycles of length $L$, at least
   $`3/13`$ of the vertices have a turn used zero times or at
   least twice. If all turns are covered, then at least three quarters
   of the vertices have a turn used more than once.

For example, in a cubic counterexample of girth at least $P-2$, either
some edge lacks a length $P+1$ witness, or **every** choice of enough
such witnesses to cover the edges uses some edge at least three times.
In the latter case the local conclusion applies. With unrestricted
minimum-order minimality, a missing edge witness must instead have
length at least $2P+1$, by [Ducoffe and Dumitru, Lemma 2.1](https://arxiv.org/abs/2609.28594v1)
and the girth bound. Concentration of witnesses on edges, mixed lengths,
smaller girth and arbitrary degrees remain important limits.

## Two cycles through one edge

Assume $`4g>3L`$ and no cycle of length $`2(L-1)`$. Suppose two
members share the edge $vu$ but take different continuations at both
ends. Deleting $vu$ leaves two paths from $u$ to $v$ of length $P=L-1$. They
have a common interior vertex, or their union gives the forbidden
length. Record each common interior vertex by the two positions $i,j$
from $u$. As in the [four-minima test](EDGE-CONTRACTION-WITNESSES.md),
two prefixes, two suffixes, or a prefix and the opposite suffix with
$vu$ give

```math
  g\le i+j\le 2P-g,\qquad \lvert i-j\rvert\le L-g.
```

Indeed the minimum of each walk length over the common vertices is
attained by a simple cycle. An additional intersection would make it
strictly smaller. For any two recorded vertices, the sum of the two
distances along the paths equals the larger absolute change in $i+j$
and $i-j$, hence is at most $`2(L-g)\lt g`$. The two subpaths must
coincide, or their union would contain a shorter cycle. Thus the
intersection away from $vu$ is one path $R$. In a cubic graph $R$
has at least one edge, since two turns at a common vertex must have
a common edge.

### Where the second intersection lies

Regard edges as intervals of length one. Let $h$ be the length of $R$.
In each cycle measure the distance along the cycle from $v$ through
$vu$ to the midpoint of $R$. Write the distances as $L/2+x,L/2+y$,
respectively. We have

```math
 \lvert x\rvert+\lvert y\rvert\le L-g.
```

To check it, write $`\rho=L-g`$. The four arms joining $vu$ to
$R$ are internally disjoint. If the two traversals run the same
way through $R$, taking the two arms at $u$, the two at $v$, or
the two alternate routes using both $vu$ and $R$ gives cycle lengths

```math
 L+x+y-h-2,\quad L-x-y-h,\quad L+(x-y),\quad L-(x-y).
```

If they run opposite ways, the cycles using both arms at one end now
use $R$ and the alternate routes omit it. The lengths are

```math
 L+x+y-2,\quad L-x-y,\quad L-h+(x-y),\quad L-h-(x-y).
```

All four are at least $g$, so both $`\lvert x+y\rvert`$ and
$`\lvert x-y\rvert`$ are at most $`\rho`$. Their maximum is
the asserted sum. We will only use this calculation for $`h\ge 1`$.
In the same direction it also gives $`h\le \rho-1`$ and in opposite
directions $`h\le \rho`$.

## Three turns and their common vertex across the cycles

Take three cycles using the three turns at a cubic vertex $v$.
Suppose that for each of its three edges the two cycles using that
edge also go different ways at its other end. Write $`R_1,R_2,R_3`$
for the second intersection paths, one for each pair. Suppose all
three have positive length, as is automatic in a cubic graph.

Each cycle now has two distinguished midpoints, one for each of its
pairs. Join them on that cycle along the arc avoiding $v$. Measured
in the same direction around the cycle, their coordinates are
$L/2+x$ and $L/2-y$ for the offsets at its two incident edges.
This arc has length $`\lvert x+y\rvert`$. The arcs may have length
zero. By the preceding bound summed over the three pairs, their
combined length is at most $`3(L-g)\lt g`$. The union is a tree,
possibly a single point. In that tree the three paths joining the
three midpoints pairwise have a common point, their median. Thus
the three cycles meet again away from $v$.

The common point belongs to each $`R_i`$. In fact, each joining
arc stays in the interval $`[L/2-\rho,L/2+\rho]`$ around its cycle
measured from $v$, away from the incident edges. For our applications
$`L\ge 5`$, so this follows from $`\rho\lt L/4`$. Consequently
the three paths $`R_i`$ have a common vertex, even if the median
lies inside an edge.

## Parity forces an edge used at least three times

Fix a cycle $C$ in a family covering every edge. Suppose all edges
with an endpoint at distance at most one from $C$ are used at most
twice. At every vertex at distance at most one, the cycles must use
at least two different turns. No turn can be repeated there, since
that would saturate its two edges and leave the third uncovered.

Where $C$ passes through a vertex with just two turns used, one of
its two edges is used only by $C$. Conversely each such singly used
edge pairs two vertices of this kind on $C$.

At every remaining vertex $v$ of $C$, three distinct turns are used.
The three cycles include $C$ and no two can continue together at a
neighbor of $v$. The preceding argument applies. For either pair
involving $C$, its second intersection is a single edge, since any
longer path on $C$ would repeat a turn. These two edges are distinct
by the multiplicity cap on $C$. They share an endpoint $w$ by the
median argument. At $w$ the same three cycles use three distinct
turns. Applying the argument at $w$ returns $v$, since the other
two shared edges on $C$ are exactly the original incident edges
at $v$. Thus these remaining vertices also pair off without fixed
points. This contradicts odd $L$ and proves the first obstruction.

## A sharper calculation at girth two below a power

Write $P=2p+2$, so $L=2p+3$. Assume $`p\ge 7`$,
$`g\ge 2p`$, and lengths $2p+2$ and $4p+4$ are absent. Use the
following two local conditions at $v$, now counting all $L$-cycles.

- Exactly one member uses each of the three turns there.
- For each incident edge the two members using it take different
  continuations at the other endpoint.

Call a vertex satisfying both conditions *selected* in the following
argument.

### The short list of pairs

At a selected vertex $v$ fix an incident edge $vu$. For the pair
using it, let $p+a,p+b$ be the distances from $v$ through $vu$ up
to the first point of the second intersection $R$, of length $h$.
These distances stop at the start of $R$, without following it.
By the two-cycle calculation $`1\le h\le 3`$. The following list
is exhaustive up to exchanging the two members.

| Direction through $R$ | $h$ | Possible $(a,b)$ |
| --- | --- | --- |
| Same | 1 | $(0,3)$ |
| Same | 2 | $(0,2)$ |
| Opposite | 1 | $(1,3)$ |
| Opposite | 2 | $(0,0)$ or $(2,2)$ |
| Opposite | 3 | $(1,1)$ |

Here are the details of the filtering. Use $r=0$ for the same
direction, $r=1$ for opposite directions. After subtracting $2p$
from each of the four cycle lengths, the list is

```math
 a+b-2+rh,\quad 6-2h-a-b+rh,\quad
 3-rh+a-b,\quad 3-rh+b-a.
```

All are nonnegative and none equals two. Moreover, the last three
cannot equal three. The last two would give another $L$-cycle using
$vu$ and a turn already used at $v$. The second would be a new
$L$-cycle using the remaining turn at $v$. Indeed it would follow
one of the existing cycles for at least two edges out of $v$, unlike
the third cycle by the second condition. The arms from $v$ avoiding
$vu$ have length at least two by the earlier position bounds, since
$`P/2-(P-g)\ge p-1`$.

For $r=0$ the last two tests give
$`\lvert a-b\rvert\in\{2,3\}`$. For $r=1$ they give two for $h=1$
and zero for $h=2,3$. In each case the sum satisfies

```math
 2-rh\le a+b\le 6-2h+rh.
```

Requiring the parity of the difference and testing the first two
entries gives exactly the table.

### The three cycles form three paths of length $p$ to a common vertex

Apply the median argument, available since $`3(L-g)\le 9\lt 2p`$.
We show the second intersections meet in a single vertex $w$ and
all have the first type in the table.

Suppose the common part contains a path of positive length $k$.
It is a single path since the second intersections are short paths
in a graph of girth at least $2p$. At each end two of the three cycles
continue along the same next edge, so one of the three pair intersections
extends beyond that end. No more than one pair extends at a given end,
taking the common part maximal. Thus some pair has $h=k$, and $k$
is one or two since some $h$ is larger.

Measure from $v$ in both directions of each cycle up to the midpoint
of the common part. Each of the two lengths is at least $p+k/2$
by the table, so at most $p+3-k/2$. If $k=1$, a pair with $h=1$ has
a distance at least $p+3+1/2$, impossible. If $k=2$, an extending
pair has $h=3$ and entry distances $p+1,p+1$ from opposite ends
of its intersection. The one arriving at the extension has length
at least $p+1+1+1$ to the midpoint, again impossible.

The common part is therefore one vertex $w$. The three cycles use
different turns at $w$ since any repeated turn there would share an
edge with the third cycle too. Hence the three second intersections
are paths from $w$ along its three distinct edges. Each cycle runs
between $v$ and $w$ by two paths. Each length is between $p$ and
$p+3$ and they sum to $2p+3$.

Label the three edges at $v$ by the pairs of cycles that use them.
Give the edges at $w$ the corresponding labels. Within each cycle
the two paths either join equal labels or exchange the two labels.
For a path starting along the edge of a given pair, its length
to $w$ is the table entry distance plus $h$ in the equal-label
case, and just the entry distance in the exchange case. In fact
in the latter case it reaches $w$ before traversing that pair's
second intersection.

If both cycles of a pair join equal labels, they run the same way
through $R$, and the larger length to $w$ in either same-direction
row is $p+4$, impossible. If just one joins equal labels, the
opposite-direction rows show that its path along this incidence
must have length $p+2$. For $h=1$ this uses the entry one, for
$h=2$ it uses the entry zero, and $h=3$ is impossible. Thus a
cycle joining equal labels would have length $2p+4$, impossible.

All three cycles exchange labels. Only the same-direction rows
remain, so path lengths are $p,p+2$ or $p+3$. Within each cycle
they sum to $2p+3$, forcing $p$ and $p+3$. This eliminates
the second row as well. At each of the three edges at $v$ there
is exactly one path of length $p$ to $w$. These three paths are
internally disjoint. Two with a common interior vertex would
have a cycle in their two prefixes of total length less than
$2p$, since they start differently. In particular the distance
between $v$ and $w$ is $p$, since a shorter path together with
one of these paths would also violate the girth bound.

### Selected vertices are independent

Suppose $v,u$ are both selected and adjacent. At $v$ write $w$ for
the common vertex just found. The two cycles through $vu$ meet again
on an edge $ww'$. Looking from $u$, the corresponding common vertex
must be $w$ or $w'$, since it is an endpoint of that same second
intersection. It cannot be $w$. One of the three paths of length $p$
from $v$ to $w$ starts with $vu$, leaving a path of length $p-1$
from $u$ to $w$. Call this remaining path $Q$. So the common vertex
for $u$ is $w'$.

The path $Q$ followed by $ww'$ is one of the three paths of length $p$
from $u$ to $w'$. It lies on one of the two cycles using $vu$,
since on that cycle the two labels are exchanged. Among the paths
from $u$ to $w'$ choose the one starting neither with $uv$ nor with
the first edge of $Q$. Together with $Q$ followed by $ww'$ it gives
a cycle of length $2p$. On the $v$ side take the path $vu$ followed
by $Q$, and one of the other two paths from $v$ to $w$ that does
not end with $w'w$. These give another $2p$-cycle. The two cycles
share $Q$ and diverge at both ends of $Q$.

Their two complementary paths from $u$ to $w$ each have length $p+1$.
An interior intersection would give two prefixes or two suffixes
with total length at most $p+1$, containing a cycle by the divergence.
This is less than the girth. Hence the two complementary paths
form a simple cycle of length $2p+2=P$, a contradiction.

### Counting vertices

Let $A$ be the selected vertices. Let $B$ consist of vertices failing
the first condition and $C$ of vertices satisfying only the first.
Every edge incident to $A$ or $C$ is on exactly two $L$-cycles. Two
neighbors from $A\cup C$ at a vertex force two of its incident edge
counts to be two. If the third count is also two, solving the three
turn-count equations gives one on each turn. Hence each vertex of
$B$ has at most two neighbors outside $B$.

Every vertex of $C$ has a neighbor in $B$, since failure to diverge
at the opposite end repeats a turn there. Thus
$`\lvert C\rvert\le 2\lvert B\rvert`$. Counting all available
incidences at $B,C$ for the independent set $A$, and subtracting
both ends of at least $`\lvert C\rvert`$ edges between $B$ and $C$,
gives

```math
 3\lvert A\rvert \le 2\lvert B\rvert+\lvert C\rvert
 \le 4\lvert B\rvert.
```

Consequently the graph has at most $`13\lvert B\rvert/3`$ vertices.
If every turn is covered, every vertex satisfying the first condition
also satisfies the second, as a continued pair across an edge would
leave one turn unused there. Thus $C$ is empty. Also
a vertex with two incident edge counts equal to two must have each
turn used once, since each of those edge counts is the sum of two
positive turn counts. Consequently each vertex of $B$ has at most
one neighbor in $A$. Independence now gives
$`3\lvert A\rvert\le \lvert B\rvert`$, proving the stronger bound.

## Checks and scope

Run `python3 research/erdos-gyarfas-conjecture/check_three_intersections.py`
from the checkout root. [The local check](check_three_intersections.py)
enumerates simple cycles of the possible two-member unions as
weighted multigraphs with separate paths for parallel arms. It
recovers the nine ordered pair types in the table for $P=16,32,64,128$.
It then uses the table to enumerate the possible extensions of a common
path or a meeting at a single vertex. The only surviving assemblies
are the two orientations with three short paths. The symbolic proof,
including the adjacency and parity arguments, is independent of this
finite check.

The edge obstruction permits any covering subfamily. For the turn
obstruction a newly formed cycle of length $L$ matters, so that argument
counts **all** such cycles. Neither result bounds the number of other
scales through an edge. The [four-scale example](FOUR-SCALE-MAPS.md)
illustrates why this matters.
