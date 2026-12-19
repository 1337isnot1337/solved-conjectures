# A gap in terminal path lengths and the subgraph below it

Working note, 12 December 2026. Written argument by eg07 for Cinna Davis,
on [Erdős 64](https://github.com/1337isnot1337/solved-conjectures/issues/296).
No independent review. The unrestricted conjecture remains open here.
See [sources and overlap](TWO-VERTEX-SOURCES.md).

The [short-return theorem of EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/short_return_core.md)
uses a large gap to get two conclusions. All terminal paths in the union
of the short paths are themselves short, and every exterior ear is long.
The second conclusion has a separate proof that works even at a single
missing length. This is useful at the forbidden offsets in a two-terminal
decomposition. We give the equality conditions and a parity test as well.

## The union and its exterior

Fix distinct connected terminals $s,t$ of a finite simple undirected graph
$R$. Length counts edges. All paths are simple. For any integer $b$ at
least the terminal distance, let $T$ be the union of all terminal paths
of length at most $b$. Call these paths short. Write $w(x)$ for the
least length of a terminal path through vertex $x$. Let $m$ be the least
length of a terminal path that uses an edge outside $T$. Empty minima are
infinite. Write $g=m-b$.

**Linkage.** For any distinct $x,y$ in $T$ let $L(x,y)$ be the minimum
total length of two vertex-disjoint paths in $T$ linking $s,t$ to $x,y$
in either order. Trivial paths are allowed. Then

```math
           L(x,y)\le \max(w(x),w(y))\le b.
```

If one short path goes through both vertices, its two outside portions
give cost at most $b-1$. If no short path does, we have the stronger bound

```math
             2 L(x,y)\le w(x)+w(y).
```

To prove the first bound, choose shortest terminal paths $P,Q$ through
$x,y$ respectively. If either contains both, use its outside portions.
Otherwise send half a unit to $x$ from each terminal along the two
portions of $P$, and similarly to $y$ on $Q$. The destinations are
absent from each other's paths. Every other vertex carries at most
half a unit from each path. This is a feasible flow with vertex
capacities one and cost $`(w(x)+w(y))/2`$.

For completeness split each vertex into an entrance and an exit joined
by a unit arc, orient each graph edge both ways from exits to entrances,
and use unit arc capacities. Only the arcs representing graph edges
have cost one, all others zero. With integral supplies and demands, the
fractional arcs, if any, contain an undirected cycle since no vertex
has fractional degree one. Push around it in a direction of nonpositive
cost change up to the first integral arc value. Repetition makes the
flow integral. Discard cycles to obtain the linkage.

**Exterior ears.** A path with distinct ends $x,y$ in $T$, all edges
outside $T$ and interior disjoint from $T$ has length $h$ satisfying

```math
         h\ge m-L(x,y)\ge g.
```

Indeed adding the linkage makes a terminal path using that ear. In
particular a missing length $b+1$ makes $T$ induced. Equality $h=g$
requires $L(x,y)=w(x)=w(y)=b$, with no short path through both ends.
The first assertion follows from the linkage inequalities, using the
mean bound after excluding a common witness. If a short path $P$
contains both ends the sharper bound is

```math
       h\ge g+(b-|P|)+|P[x,y]|.
```

These statements allow long paths lying entirely in $T$. The example
in the cited short-return note shows why that qualification matters.

**Edge thresholds.** For an edge $xy$ whose endpoints lie on terminal
paths let $c(xy)$ be the least length of one using that edge. Put
$B=\max(w(x),w(y))$. Apply the linkage bound at threshold $B$. Then

```math
                 B\le c(xy)\le B+1.
```

The upper value occurs exactly when no path of length at most $B$
contains both endpoints. In that case $w(x)=w(y)=B$. For the forward
direction replace the section between the two endpoints in any common
witness by $xy$. The converse is immediate. If $w(y)\ge w(x)+3$ then
every shortest terminal path through $y$ uses $xy$. Indeed, if one
avoids $x$, the two chosen witnesses avoid the opposite destinations
and the flow bound gives a path using $xy$ of length at most $w(y)-1$.
If one visits $x$ nonconsecutively, shortcut to $y$. Both contradictions
use simplicity and keep $y$ on the path.

## Metric constraints on an exterior ear

Write $d_s,d_t$ for distances in $R$ from the terminals. For $x$ in $T$
every geodesic from $s$ or $t$ to $x$ lies in $T$. Indeed take a short
witness $P$ through $x$. For any two consecutive contacts of the geodesic
with $P$, replace the section of $P$ between them by that geodesic section.
The result is simple and short, and all sections are covered in this way.
The same argument works for a geodesic between any two sites on one short
witness. Compare [Eppstein, McCarthy and Parrish, Lemma 2](https://arxiv.org/pdf/1504.04931v1)
for uniquely weighted greedy prefixes.

**Distance bound.** For an exterior ear of length $h$ with feet $x,y$,

```math
 h \ge g + \max\bigl( |d_s(x)-d_s(y)|, |d_t(x)-d_t(y)| \bigr).
```

Orient the pair so that $d_s(x)\le d_s(y)$. Take a shortest path from
$s$ to $x$ and its last contact $z$ with a shortest terminal witness
$Q$ through $y$. We have $z\ne y$, since $x\ne y$ and the geodesic
cannot pass through $y$ before $x$. If $z$ precedes $y$ on
$Q$, link $s$ to $x$ by the prefix of $Q$ to $z$ and the geodesic tail
from $z$, and $t$ to $y$ along $Q$. If $z$ follows $y$, use $t$ for
the first link and $s$ for the second. This gives

```math
 L(x,y) \le w(y)-|Q[z,y]|+d_s(x)-d_s(z)
          \le w(y)+d_s(x)-d_s(y).
```

Using $m\le h+L(x,y)$ and $w(y)\le b$ gives the estimate for $s$.
Repeat with $t$. Thus equality
$h=g$ requires identical distance pairs. The estimate also applies
with an arbitrary centre on a short witness through each foot, using
the same argument. For an arbitrary centre of $T$ with no such witnesses
this extension need not hold.

A second estimate uses
$`p(u)=d_s(u)-d_t(u)`$ and $`a(u)=d_s(u)+d_t(u)`$.
Whenever $p(x)\ne p(y)$ we have

```math
      2L(x,y)=a(x)+a(y)-|p(x)-p(y)|.
```

Indeed the cheaper assignment of the two terminals to the two feet
is strictly cheaper. Shortest paths for that assignment are disjoint,
since at an intersection we could exchange tails and obtain the other
assignment at no greater cost. They lie in $T$ by the preceding argument.
In particular, distance pairs constrain attachments even if the two
short witnesses themselves intersect many times.

## Parity below a gap

The following cycle-space statement follows from the rooted cycle
basis argument of [Eppstein, McCarthy and Parrish, Section 4, Lemmas 4–5](https://arxiv.org/pdf/1504.04931v1).
Add a fresh two-edge path from $t$ to $s$ and root at one of its edges,
working just in the union with $T$. This graph is 2-connected, since
every site lies on a cycle through the root edge. Perturb the edge costs
consistently to break ties while preserving strict length comparisons.
Greedy rooted cycles covering the edges use only short paths since each
uncovered edge has a short witness. Their basis property gives the claim
by cancelling the fresh path. Here is a direct argument that needs no
tie breaking.

**Potential test.** Give each edge of $T$ a label in the field of two
elements. If all short paths have the same label sum, the label of every
edge is the sum of potentials assigned to its ends. In particular if
all short paths have the same length parity, $T$ is bipartite.

For two short paths $P,Q$, mark each common vertex by the discrepancy
of the two prefix sums from $s$ there. The marks agree at $s,t$, both
zero. Suppose some mark is nonzero. On either path, between consecutive
common vertices, consider sections on which the mark changes. Choose
the shortest among the sections so obtained on the two paths. Suppose
it lies on $P$ and joins $u,v$. The section of $Q$ between $u,v$,
in either order, contains a section on which the mark changes, so is
at least as long. Replace that part of $Q$ by the selected section of
$P$. Its interior avoids all of $Q$. The resulting short path has a
different sum since the marks at $u,v$ differ. This contradiction
proves that each vertex receives a well-defined prefix sum as potential.
Each edge occurs in a short path, giving the claim. Use label one on
every edge for the parity statement.

Equivalently the symmetric differences of the short paths with any
one fixed short path span the cycle space of $T$ over the field of two
elements. They are even subgraphs, and by the potential test every
linear functional vanishing on these differences vanishes on every
even subgraph. Thus the shortest length of a terminal path of parity
opposite to the terminal distance equals

```math
          \min_{C\text{ odd cycle of }R}\ \max_{e\in E(C)}c(e),
```

using infinite cost for edges on no terminal path. This follows by
testing each length threshold. A bipartite union forces constant parity,
and the converse was just proved.

### Odd excess on a shortest path

Fix any shortest terminal path $P$ of length $d$. The same opposite-parity
length equals $d$ plus the least odd value of

```math
                 |I|-|P[x,y]|
```

over ears $I$ of $P$ with distinct ends $x,y$. Indeed the replacement
proves one direction. For the other, split an opposite-parity terminal
path at its visits to $P$. Replacing each piece's length by the distance
along $P$ between its ends gives a total at least $d$, congruent to $d$
modulo two. The removed excesses are nonnegative by geodesicity and one
is odd. That piece is an ear. This argument allows the contacts to occur
in any order.

## Application to the one-defect minimum

Use $N,H$ from the [two-vertex note](TWO-VERTEX-SEPARATORS.md). Suppose
$H$ has bivalent vertex $q$. Take $R=H-q$ with $s,t$ the neighbors of
$q$, or take a single nonbridge block with its two ports. In both cases
$|V(R)|\lt N$, the two terminals are bivalent and the other vertices have
degree at least three. Completing $R$ by an $st$ edge if needed gives a
2-connected graph. For $H-q$ this follows by replacing passages through
$q$ by the edge, also after deleting any one site. No dyadic cycle
occurs in $R$.

The graph $R$ cannot be bipartite. This is the project's
[two-defect repair](BIPARTITE-TWO-DEFECTS.md). Add an edge between
same-color terminals, or identify opposite-color terminals and drop
a loop if necessary. In the second case there are no common neighbors,
and the merged terminal has degree at least two. Each new cycle is odd.
Both outcomes violate minimality of $N$. We will also use the
[three-defect extension by Dot 2](BIPARTITE-THREE-DEFECTS.md).

Suppose $b+1$ is absent. In particular, for $R=H-q$ one may take
$b=D-3$ at any dyadic $D$ with $b$ at least the terminal distance.
In a block with an exterior return of length $r$ one can instead
take $b=D-r-1$ under the same distance condition. The following hold.

1. If all short paths have one parity, every odd cycle of $R$ uses
   an edge with **both** ends outside $T$. In particular such an edge
   exists. Indeed $T$ is induced and bipartite. Every exterior vertex
   with two distinct neighbors in $T$ makes a length-two ear, so its
   neighbors have equal $d_s$ by the distance bound and thus the same
   color. Extend the coloring to all exterior vertices, choosing
   arbitrarily at those without a neighbor in $T$. This is a proper
   coloring after deleting just the edges entirely outside $T$.
2. When $g\ge3$, every vertex outside $T$ has at most one neighbor
   in $T$. The same holds for $g=2$ if no short path has length $b$,
   by the equality condition. In particular for $R=H-q$ at $b=D-3$
   it holds if every short path is even.
3. Under this one-neighbor condition, each component $C$ outside
   $T$ has minimum degree at least two, and at least two distinct
   neighbors in $T$ by 2-connectivity of the completion. There are
   at least two bivalent vertices in $C$ by minimality of $N$, and
   at least four if $C$ is bipartite by the three-defect repair.
   Moreover some exterior ear with interior in $C$ has dyadic length.
   To see this keep $C$ and attach a fresh vertex to all sites of $C$
   with a neighbor in $T$. This is a simple graph of order less than
   $N$ with degrees restored and just the new vertex possibly
   bivalent. A dyadic cycle must use that vertex. If the two incidences
   project to the same vertex of $T$ we already have a dyadic cycle
   in $R$. Otherwise they give the asserted ear. Its length is at least
   $g$, with the distance correction above.
4. For $g\ge3$ let $j$ be the number of distinct neighbors in $T$ of
   a component $C$ outside it. Pick one contact in $C$ for each such
   neighbor. The contacts are pairwise at distance at least $g-2$ in
   $C$, since a shortest joining path together with its two attachment
   edges makes an ear. The balls of radius $`\lfloor(g-3)/2\rfloor`$
   at the contacts are disjoint. Each contains the beginning of a
   path to another contact. Consequently
   $`|V(C)|\ge j\lfloor(g-1)/2\rfloor`$.

A gap between successive terminal lengths need not give an exterior
component. Even with such a component, a dyadic ear need not close to
a dyadic cycle. These are limitations in applying the argument to a
remaining block of the [interval test](TWO-VERTEX-SEPARATORS.md).
