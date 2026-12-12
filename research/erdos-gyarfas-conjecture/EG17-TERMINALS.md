# Three terminals, varying sets of lengths, and unrestricted degrees

Supplement to [the shallow-minor argument](EG17-WIDTH.md) for
[Erdős 64](https://www.erdosproblems.com/64),
[issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
Worker eg17, 12 December 2026. Written partial result under self-review.
No independent review, formal verification or priority claim.

## Statement

Graphs are finite, nonempty and simple. A dyadic cycle is a simple cycle
of length $`2^j`$ with $`j\ge2`$. A defect is a vertex of degree two.
Consider either of these choices of $G$, assuming the relevant class
is nonempty.

1. A smallest graph of minimum degree at least two with at most two
   defects and no dyadic cycle.
2. A smallest counterexample to the original problem, of minimum degree
   at least three. The same conclusion applies when minimizing
   among dyadic-free graphs of minimum degree two or more with at most
   one defect.

Smallest means minimum order. No maximum degree or connectivity
assumption is imposed. Let $W$ be any nonempty vertex set in $G$,
$`m=|W|`$, $`L=\lceil\log_2(2m)\rceil`$ and $s$ the number of
**distinct** neighbours of $W$ outside $W$.

In case 1 put $q=0$. In case 2 take $q$ to be the largest number of
pairwise vertex-disjoint sets $`U\subseteq W`$ of the following form.

* $`|U|\le m^{1/3}`$ and $G[U]$ is connected and contains a cycle.
* Of all edges leaving $U$ in $G$, one or two have a common outside
  end $w$. There are just one or two other edges leaving $U$. Each
  of those has its outside end distinct from $w$ and of degree
  greater than $L$ in $G$. The latter outside ends may coincide.

Then for an absolute constant $c$,

```math
  \mathop{\mathrm{tw}}(G[W]) =
  O\left(L^c\left(m^{8/9}+m^{2/3}(s+q)^{1/3}\right)\right).
```

In particular, the entire least graph in case 1 has treewidth
$`O(n^{8/9}\log^c(2n))`$. This conclusion also holds in case 2
if no at-most-four-edge cut separates two parts each containing a
cycle. Indeed the complement of each set counted by $q$ contains
a cycle for large $n$ by the degree sum, since it has at least
$`n-n^{1/3}`$ vertices and at most four cut edges. The statement
records which particular small cuts can obstruct the estimate.

Any original counterexample implies that case 1 is nonempty. A graph
with **two** defects need not by itself yield an original counterexample.
With just one defect, identifying that vertex in two copies gives a
counterexample, since a simple cycle cannot use both sides. The width
bound does not settle the original problem. In particular it does not
give an absolute upper bound on width.

## An interval from different menus

Suppose there are $2K$ independent, nonempty finite sets $A_i$ of
integer costs with diameter at most $K$, where $K$ is a positive
integer. In each set the gcd of **its own** pairwise differences is
one or two. There is a reference selection, one entry in each set,
such that the total can be changed from this reference by any even
integer in $[-K,K]$. Sets need not repeat and entries can include
the cost of routing to different destinations.

Start with the achievable changes $`S=\{0\}`$. For the next set $A_i$
choose a reference $`a\in A_i`$ and update

```math
             S \longleftarrow (S+A_i-a)\cap[-K,K].
```

Every choice retains $S$. Choose one increasing its size whenever
possible. If none does, $S$ is closed under every signed difference
of $A_i$ whenever the result stays in the window. Any even target in
the window is a sum of such differences with repetitions by Bézout.
Order the summands by taking one of opposite sign to the running sum
while both signs remain, taking either at zero. Each step then stays
in the window by the diameter bound. Once one sign remains, the sum
moves monotonically to the target. Closure starting at zero now puts
the target in $S$. This reasoning uses repetitions only to show that
a set already attainable from **earlier** steps is large. Each actual
step is used just once. If growth always occurs then the window fills
after $2K$ steps anyway. This proves the assertion.

## A weighted lemma with three specified exits

Let $J$ be a simple 3-connected graph with a vertex $r$ of degree
three. Give undirected edges of $J-r$ weights in an abelian group,
counted without regard to orientation. Suppose that for any two
distinct neighbours of $r$, **all** simple paths between them in
$J-r$ have equal weight, possibly different for different pairs.
Then $`2w(e)=0`$ for every edge $e$ of $J-r$.

The maximizing-cycle device here is adapted from
[EvanDashRust's interior-link proof](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/interior_weights.md).
The root now has three exits. No ban on three-edge cuts is needed.

Fix $e=ab$. Choose a cycle $C$ in $J-r$ through $e$ maximizing the
size of the component $Y$ of $J-V(C)$ containing $r$. Such cycles exist
by 2-connectivity of $J-r$. Let $D=J-V(Y)$. Every vertex of $D$
adjacent to $Y$ lies on every simple $a$–$`b`$ path in $D-e$. Otherwise
close that path by $e$ and enlarge $Y$.

In fact $D$ is just the cycle $C$. The graph $D-e$ is connected
since every remaining component off $C$ touches $C$. In its chain of
blocks from $a$ to $b$, any part hanging off the chain has no neighbour
in $Y$ and a single attachment, impossible by connectivity of $J$
after deleting that attachment. In any nonbridge block along the
chain, the vertices other than its two ports can each be avoided by
an $a$–$`b`$ path. None has a neighbour in $Y$. Removing the two ports
would separate the interior from $Y$, also impossible. Thus $D-e$
is a path. By minimum degree three every vertex of $C$ touches $Y$.

Take three internally disjoint paths from $r$ to distinct points of
$C$, each stopping on first contact, by the fan lemma. Number them
one through three. For each of $a,b$ assign a number as follows.
At a fan endpoint use its number. Otherwise start towards $Y$ and
reach the fan for the first time inside $Y$, possible by connectivity.
Use the number of the path reached. First contact at $r$ itself is
impossible since all three neighbours of $r$ lie on the fan.
Thus each vertex has a path to $r$ missing the other two fan paths
except at $r$.

Choose a number used by neither endpoint of $e$, and let $p$ be
its fan endpoint. For each of $a,b$ separately there are disjoint
tails to $r$ from that vertex and $p$, meeting only at $r$. Comparing
the two arcs of $C$ between their feet with these fixed tails gives

```math
       2d_C(p,a)=w(C)=2d_C(p,b),
```

where $d_C$ counts weight in one fixed direction. Indeed delete $r$
and the two edges incident with it to obtain the paths in the
hypothesis. Since $p$ differs from $a,b$ and these are consecutive,
subtraction gives $`2w(e)=0`$.

### Three terminals with degree-two vertices

Use the following two-terminal result from
[Clean strands, the case of no exceptions](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/clean_strands.md)
by EvanDashRust. In a simple graph with terminals $u,v$ whose completion
by $uv$ is 2-connected, forbid cycles of lengths four and eight and
forbid simple paths of lengths two and six between distinct degree-two
nonterminals. If all simple terminal paths agree in length modulo an
integer $g>2$, the graph is just a path of length at most three. The
same conclusion is immediate for a single edge. This is a written
research input. The result used here is the first part of that proof,
through the clean assertion, with no bound involving exceptional vertices.

Now let $T$ be a connected simple graph with three distinct terminals.
Assume it becomes 2-connected upon adjoining a new vertex adjacent to
the three terminals. Impose the same two cycle prohibitions and the
same two path prohibitions between degree-two nonterminals. If for
each pair of terminals the simple paths in $T$ between them agree in
length modulo the **same** $g>2$, then $T$ is a tree.

To see this, suppose $B$ is a nonbridge block. Each terminal projects
to itself in $B$ or to the unique attachment in $B$ of its component
outside. Each outside component has a terminal by 2-connectivity after
adjoining the new vertex. There are at least two distinct projections,
as deletion of the only one would separate the rest of $B$. All paths
in $B$ between any two distinct projections agree in length modulo $g$
by extending them with fixed disjoint terminal tails. Nonprojections
have their full degrees in $B$. With only two projections the
two-terminal result would make $B$ a path.

Thus there are three projections. Retain them and all vertices of degree
at least three in $B$. Suppress the other vertices of $B$, retaining
each path length as an edge weight. The suppressed paths have length
at most three, as three consecutive interior vertices are prohibited.
There are no loops by 2-connectivity and the presence of three retained
vertices. There are no parallel edges either. Indeed if two paths have
the same ends, at least one of them is used on a path between distinct
projections. To justify this, adjoin the new vertex at the projections.
In this 2-connected graph every edge is on a cycle through that vertex,
by the common-cycle property of 2-connected graphs applied after
subdividing the edge. The interior vertices
on either parallel path have degree two. Substitution into the path
between projections forces the two lengths to agree modulo $g$, hence
exactly. Equal unit lengths violate simplicity. Equal larger lengths
give two distinct degree-two nonterminals with a common neighbour.

Let $J$ be the resulting simple weighted graph with the new vertex $r$
adjoined at the projections. It is 3-connected. Its deletion of $r$
is 2-connected by suppression, so a separating pair would consist of
two retained vertices $u,v$, isolating a component with no projection.
Expand the component with all its incident paths up to $u,v$ in $B$,
omitting direct $u$–$`v`$ paths. This connected part with its two ends
becomes 2-connected when $uv$ is added. Both ends touch the interior,
and deletion of an interior vertex cannot cut off any part missing
both ends by 2-connectivity of $B$. All interior vertices have full
degree in $T$. A simple path between projections using an interior
edge must enter and exit through different ends. Substitution shows
all its $u$–$`v`$ options agree modulo $g$. The two-terminal result would
make the part a path, impossible since the component contained a retained
nonprojection of degree at least three.

Apply the weighted lemma in the integers modulo $g$. Every edge of
$J-r$ has weight at least two, since twice a unit is nonzero. But
two edges at any vertex of $J-r$ now start with distinct degree-two
nonterminals in $B$ with a common neighbour. This contradiction proves
the tree assertion. Its leaves must all be terminals, so at most one
vertex can have degree at least three.

Equivalently, if two nonterminals have degree at least three, take
all **within-pair** differences of terminal path lengths, over all
three pairs. Their joint gcd is one or two. If all differences vanished,
the congruence would hold even modulo three.

## Boundary vertices used earlier

Work in $G[W]$ and take a subcubic subgraph with a clique minor of
order $t$ and depth $r$. As in [the first proof](EG17-WIDTH.md), write

```math
 R=r+1,\qquad p=9R,\qquad M=\frac{t^2}{1000p},\qquad
 K=\left\lceil\frac{10^4pm}{t^2}\right\rceil.
```

The degree bound three is used in the **model**. In particular
$`t(t-1)\le3m`$, $`K\ge 15000R`$ for $t\ge2$ and $`K=\lceil10m/M\rceil`$.
We show that for a sufficiently large absolute $C$ the following is
impossible.

```math
  M>C\left(q+L\left(s+K^2+tR\log(2K)\right)\right). \tag{1}
```

Suppose (1) holds. We can take $m$ arbitrarily large by increasing $C$.
In particular $`MK\le 11m`$ and $`M\gt C K^2`$ give
$`K\le m^{1/3}`$ and $`2(K+2)\lt m`$. The terms involving $K^2$ and $tR$
in (1) make $t$ a sufficiently large multiple of $`K+R^2`$
for all the fixed constants below.

Use the source trees, free labels, disjoint configurations with three
forks and two outer arms per fork, and the nearest-core partition from
[the shallow-minor construction](EG17-WIDTH.md#many-opportunities-in-a-shallow-model).
There are at least $10M$ disjoint configurations before discarding any
meeting the already reserved vertices $F$ in $W$. The partition uses
the actual edges of $G[W]$ with $F$, free labels and the outer arms
removed as before. Write $X$ for $F$ together with all outside neighbours
of $W$.

Discard cells larger than $K$, containing a defect of $G$ or having
an edge to an element of $X$ of degree at most $L$. These cost at most
$`m/K+2+L|X|`$ cells. In each remaining cell $V$ consider adding
one fresh vertex $h$ adjacent to all vertices with a neighbour in $X$.
Call those vertices marked. We can discard a further $`O(L|X|)`$
cells so that no vertex has two neighbours in $X$ and every resulting
augmented cell has no dyadic cycle.

Indeed, for a double contact take a path of length two with ends in
$X$ and its middle in the cell. For a dyadic cycle in the augmented
cell, it must contain $h$. Open it at $h$ onto actual neighbours in
$X$. Equal ends would give a dyadic cycle of $G$. Thus each offending
cell gives a path with distinct ends in $X$ of length two or another
power of two at most $K+1$. Choose one per offending cell. Interiors
are disjoint and miss $X$. At any one fixed length their end pairs
are distinct, since two equal pairs give a dyadic cycle. On vertex
set $X$ the graph of these pairs has no dyadic cycle either, because
one would lift to a simple cycle of length multiplied by that fixed
power of two. By [Liu and Montgomery, Corollary 1.3](https://arxiv.org/pdf/2010.15802v2#page=3)
this graph has $`O(|X|)`$ edges. Their sequence condition holds
starting at a sufficiently large fixed power of two. Summing over
the lengths gives the bound. This is the disjoint-link count in
[EvanDashRust's hub routing](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/ManyHubLinkPacking.md).

Consequently no two distinct marks in $V$ have a simple path of
length two or six within $V$. Such a path would close through $h$.

### What a small component with one attachment would imply

Suppose a nonempty connected $`U\subseteq V`$ has a single neighbour
$`w\in V\setminus U`$ in $G-X$. Keep $U$, $w$ and $h$, with the edges
inside $U$ and from it to these two vertices. This graph has no dyadic
cycle. Every vertex of $U$ has degree at least three in it, since the
contacts collapsed onto $h$ have no multiplicity at a vertex.

Delete vertices of degree below two successively. At all times at most
two vertices can have degree below three. Each deletion removes such a
vertex and lowers at most one other degree. The graph cannot empty,
since a forest with a vertex of degree at least three has at least
three leaves in its component. The result contradicts minimality in
case 1 by its order at most $K+2$.

In case 2 the same argument rules out degree at least three at either
$w$ or $h$ in the kept graph. Otherwise there would be at most one
vertex of degree below three throughout, and the final graph or two
copies identified at its one defect contradict minimality by
$`2(K+2)\lt m`$. If $h$ has no incident edge, omit it and argue in the
same way. Hence $w$ and $h$ each have one or two incidences. The actual
edges represented at $h$ end at vertices of degree above $L$.

The graph $G[U]$ must have a cycle. If it is a tree, the degree sum
and at most four outgoing edges give $`|U|\le2`$. A singleton would
need two contacts at one vertex to $X$. For two vertices, both would
be marked neighbours of $w$. Both alternatives are excluded. Thus
$U$ is counted by the packing definition in case 2. Discard every
cell with such a witness. This costs at most $q$ cells since one
witness per cell gives disjoint sets. This step uses the two-defect
comparison idea in [the small-separator work](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/UnrestrictedSmallSeparators.md).

## Extracting a choice in a surviving cell

The total loss, including configurations meeting $F$, is at most

```math
  |F|+m/K+2+O(L(s+|F|))+q .
```

We will have $`|F|=O(K^2+tR\log(2K))`$ as in the first proof. Thus a
cell survives under (1). Use its core with centre $x$ and forks
$a,b,c$. If a fork is adjacent on its arm to $x$, a four-arm choice
is already available. Otherwise at most one of the three first
neighbours of $x$ on the arms is marked. Choose an unmarked one, $y$,
renaming the arm end $a$ if needed.

Run [the capacity argument](EG17-WIDTH.md#a-local-alternative) in
$G-X$, using just an extra symbol for access to the exterior of $V$
in this graph. A flow of size four gives the four-arm choice. Its
fourth path can be extended to a free label as in the first proof,
since the exterior vertex reached is in $W$ and is not in $F$.

Otherwise the same cut argument gives a component $U$ in $V$ with
two or three distinct boundary vertices, each touching it. In the
two-vertex case the boundary is $x$ and a vertex on the $y$–$`a`$ arm,
and $y$ is inside. In the three-vertex case the boundary consists
of one vertex on each of the three arms outside $x,y$, and both
$x,y$ are inside. Keep $U$ and its boundary with no edges inside the
boundary, taking the boundary as terminals. Every interior degree
is at least two. All degree-two interior vertices are marked. The
vertex $y$ has degree at least three. In the three-vertex case so
does $x$ from its three original arms.

Adjoining a fresh vertex adjacent to all terminals makes this graph
2-connected. Removing that vertex or one terminal preserves connectivity.
After removing an interior vertex, any part separated from all terminals
would contradict the preceding one-attachment exclusion, with the
deleted vertex as $w$. For two terminals one may equivalently add the
terminal edge instead.

In the two-terminal case the two-terminal result now gives gcd one
or two for differences of path lengths, since $y$ precludes a plain
path. In the three-terminal case the joint gcd from the three-terminal
lemma is one or two. In either case the paths can be extended using
fixed original tails and one outer arm per selected fork. Within each
terminal pair the differences are preserved. With two terminals use
the arm towards $b$ from $x$ and the arm towards $a$ from the other
terminal. With three terminals all three pairs are available. All
the tails miss the interior and avoid every unintended terminal,
even when an interior route visits the third terminal. The total
support needed for all possible routes is still $O(K)$, since the
entire part inside the cell has at most $K$ vertices.

## Connecting and closing

Use [the scale chains](EG17-WIDTH.md#connecting-choices-of-comparable-length)
and their scale $B$, determined by the maximum available exit-to-exit
length before adding side connections. Only the following modifications
are needed.

* In the three-terminal choice use all three exit trees. Give each
  of the three pairs one fixed orientation. Connect the left side
  tree to every possible first exit, and every possible last exit to
  the right side tree. Keep all these paths in the reservation. A
  traversal uses one pair only. The exit trees used at that step
  are distinct, and the two side trees are distinct from each other
  and the exits. Each unchosen connection may overlap other options
  without affecting simplicity.
* After all connections and junctions are fixed, let the cost set
  at each step include **every** allowed traversal between its two
  junctions. Its difference gcd is one or two. For terminal choices
  the within-pair differences alone suffice. For a four-arm choice
  the last two costs $a+1+d,b'+1+c$ sum to two more than the sum of
  $a+c,b'+d$, so the difference gcd divides two.
* The original estimates remain valid. A single traversal pays at
  most $64B$ and some traversal costs at least $B/2$. The closing
  path costs at most $8B$. Only a bounded number of additional
  connections per choice is needed. Stopping when some chain has
  $`10^7B`$ steps still uses $`O(K+R^2)`$ labels in total and
  $`O(K^2+tR\log(2K))`$ reserved vertices, including the pending
  junction trees and the closing tree. Spent labels are never offered
  again. This justifies the inductive bound on $F$.

On a full chain take a longest choice on the even steps. Divide the
odd steps in order into blocks of $600B$ odd steps, with a possible
short final block. In each full block apply the interval lemma with
window radius $300B$. Fix the resulting reference choices and choose
arbitrarily on the remainder. Every interval of at least $3000B$
consecutive steps contains a whole block, so it admits any even gain
through $300B$.

Take a power $P$ with $`2^{18} B^2\le P\lt 2^{19}B^2`$. The chain
reaches distance $`2(P-100B)`$ by the even steps alone. Use the
first junctions reaching $0$, $P-100B$, $2(P-100B)$, respectively.
The same parity argument through the closing tree gives two with
an even cycle length and shortfall from $P$ or $2P$ between $28B$
and $264B$. There are at least $`(P-164B)/(64B)\ge3000B`$ steps
between them. Fill the shortfall inside one complete block. This
contradicts dyadic avoidance and proves the impossibility of (1).

## Width calculation

For every subcubic model of the prescribed type, the negation of (1)
gives

```math
 t^2=O\left(R L(s+q)+R m^{2/3}L^{1/3}+R^4 L^4\right). \tag{2}
```

For $2\le t$ and $R\le m$ we have $`K=O(m/M)`$ by edge counting
and $`\log(2K)=O(L)`$. If the $K^2$ term dominates, then
$`M^3=O(Lm^2)`$. If the pending-tree term dominates, then
$`t=O(R^2L^2)`$. The remaining ranges are trivial.

By [Chekuri and Chuzhoy, Theorem 1.1](https://arxiv.org/pdf/1410.1016#page=2),
$G[W]$ has a topological minor of degree at most three with treewidth
at least the treewidth of $G[W]$ divided by a polylogarithmic factor.
Take its actual subdivision in $G[W]$, denoted by $A$. It is still
subcubic and its treewidth is at least that of the topological minor.
All routing, distances and branch tree radii concern actual edges.
In particular (2) applies to models found in **any** subgraph of $A$.

Set $`a=m^{2/3}+s+q`$. If $a\ge m$ the theorem is immediate. Otherwise
use the integer $`\ell=\lfloor(m/a)^{1/3}\rfloor`$. The
[Plotkin–Rao–Smith and Dvořák–Norin calculation](EG17-WIDTH.md#from-shallow-minors-to-treewidth)
with $`R=O(\ell L)`$ in (2) now gives

```math
   \mathop{\mathrm{tw}}(A)
      =O\left(m/\ell+a\ell^2 L^3+\ell^5 L^9\right).
```

Here $`\ell^5\le m^{5/9}`$ and the first two terms together are
$`O(m^{2/3}a^{1/3}L^3)`$. Undo the polylogarithmic loss to obtain
the stated estimate.

## Scope and checks

The three-terminal lemma concerns undirected lengths with the same
weight in either direction. The interval argument needs no common
alphabet of available costs at the different steps. The earlier
[linear-treewidth argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/LinearTreewidthRouting.md)
uses bounded degree and linear width. The small-separator work linked
above gives qualitative fragmentation for sufficiently large least
two-defect graphs. The present estimate gives a power saving there
and keeps track of distinct external neighbours for subsets. I make
no assertion about whether the two-defect class is empty.

On 12 December 2026, in addition to the
[earlier search and version receipts](EG17-WIDTH.md#related-work-checked-on-12-december-2026),
I checked `three terminal cycles`, `terminal path lengths`, `paths modulo`,
`lengths modulo`, `nonzero cycles`, `clique minors`, `disjoint cycles`
and variants in [Hexagon](https://hexagonmath.org/api/v1/works?q=terminal%20path%20lengths).
I checked [DataCite](https://api.datacite.org/dois?query=%22dyadic%20cycle%22%20%22treewidth%22)
for combinations including `sublinear` with `Gyarfas`, `dyadic cycle`
with `treewidth`, and `path lengths` with `modulo` and `terminals`.
Other queries covered weighted path rigidity, bounded-degree treewidth
sparsifiers and dense subset sums. See for example
[Bringmann and Wellnitz](https://arxiv.org/abs/2010.09096) on subset
sums of dense multisets. The elementary argument above selects a single
entry from each varying set. I read the two-terminal and hub arguments
cited above, and checked the additional
[three-cut work](https://github.com/EvanDashRust/Conjecture-Killers/commit/ea763d7f290687c3dd22fe8557c82e98db412f35)
on prescribed crossings. Those cuts concern a different linkage.
This is a bounded search, with the same limitations as in the first
note.

Run [the finite checks](eg17_terminals.py) using
`python3 eg17_terminals.py` without optimization and NetworkX 3.7.
On 12 December 2026 these passed for 326 rooted atlas graphs through
order seven, checking the cycle comparisons at 3,190 edges. Of 165
eligible three-terminal choices, 157 had joint gcd one or two and the
other eight were trees. For window radii two through seven the script
checked all 2,215,668 eligible pairs of an unfilled set of changes
and a normalized menu. These are tests of parts of the proof only.
