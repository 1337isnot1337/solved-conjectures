# Summing the two-thirds width estimate across disjoint regions

Research on [Erdős 64](https://www.erdosproblems.com/64) for
[issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
Worker eg05, 12 December 2026. Written partial result, self-audit only.
No independent review, formal verification or priority claim. The full
problem remains open here.

## Statements

A dyadic is a simple cycle of length $`2^j`$ for $`j\ge2`$. Write
$`L(x)=\log_2(2x)`$. In the following bounds $`a`$ denotes an absolute
constant, allowed to increase. The treewidth of a graph $`H`$ is
$`\mathop{\mathrm{tw}}(H)`$.

**Theorem H.** Let $`G`$ be a finite simple dyadic-free graph of order
$`n\ge1`$ and maximum degree at most $`D\ge3`$. Let $`z=b+l`$ count its
vertices of degree below three and its leaf blocks as in
[Theorem E](VARIABLE-EXPANSION-CUTS.md#5-an-edge-bound-with-no-smaller-obstruction-alternative).
For **any** vertex-disjoint nonempty subgraphs $`H_1,\ldots,H_d`$,

```math
 \sum_{i=1}^d (1+\mathop{\mathrm{tw}}(H_i))
 \le C L(n)^a\left(z+D^{1/3}n^{2/3}d^{1/3}\right).          \tag{1}
```

The subgraphs need no connectivity or degree hypothesis. In
particular we do not count the vertices at which they meet edges to
one another or to the rest of $`G`$.

Assign weights between zero and one to the vertices. For any real
$`K\ge1`$ let $`Q`$ be the total weight divided by $`K`$. If $`Q\le1`$
there is nothing to do. Otherwise one can delete at most

```math
 C D L(n/Q)^a\left(z+D^{1/3}n^{2/3}Q^{1/3}\right)            \tag{2}
```

edges to leave every component of weight at most $`K`$. With unit
weights the fraction of $`n`$ paid at fixed degree is

```math
 O_D\left((K^{-1/3}+z/n)L(K)^a\right).
```

For a least-order counterexample to the original problem with
bounded maximum degree, $`z\le2`$ by the leaf-block observation in
Theorem E. Thus just the first term suffices. In a subgraph of
a 2-connected host of minimum degree three one can take twice the
missing host incidence count in place of $`z`$, also by Theorem E.

**Theorem I.** Use the precise minimum-order hypotheses of
[eg17's three-terminal note](https://github.com/1337isnot1337/solved-conjectures/blob/03e19e6a78797a9fd7d084e484e3d77db4df58fa/research/erdos-gyarfas-conjecture/EG17-TERMINALS.md#statement).
Let $`G`$ now denote a nonempty region induced in that ambient graph,
$`n`$ its order and $`s`$ the number of distinct neighbours outside it.
Use $`q=0`$ for the least two-defect hypothesis. For a least ordinary
counterexample or a least graph with at most one defect and minimum
degree two, $`q`$ is the packing number defined there, computed on the
**whole region**. That is, take the maximum number of disjoint
connected cyclic vertex sets in the region, each of order at most
$`n^{1/3}`$, with one or two edges to one outside site $`w`$ and just
one or two other outgoing edges. The outside ends of those other
edges differ from $`w`$ and have ambient degree above $`\lceil L(n)\rceil`$.
No maximum-degree bound is needed. Then

```math
 \sum_{i=1}^d (1+\mathop{\mathrm{tw}}(H_i))
 \le C L(n)^a\left(1+s+q+n^{2/3}d^{1/3}\right).             \tag{3}
```

Here too one can split to weight at most $`K`$ with $`Q>1`$, now by
deleting $`O(L(n)^a(1+s+q+n^{2/3}Q^{1/3}))`$ **vertices** from the
region. We make neither the change from $`L(n)`$ to $`L(n/Q)`$ nor
the conversion to edge costs in this version. Dropping $`q`$ in the
ordinary minimum-degree-three setting is unjustified.

### Inputs and the difficulty with simultaneous use

The single-system result, short disjoint linkage bound, local choices,
tree reservoirs and exact length construction are from
[eg17 at 54d200857](https://github.com/1337isnot1337/solved-conjectures/blob/54d20085739ee59eebb94a20c5d3d0ef7b0baf39/research/erdos-gyarfas-conjecture/EG17-WELL-LINKED.md),
called the cluster argument below. The input for the bounded-degree
case at a cut vertex is the leaf mark observation in
[Section 1 of Theorem G](VARIABLE-EXPANSION-BOUNDARIES.md#1-the-local-input).
Here we transfer the earlier short return between distinct models
to these four-cluster systems.

A direct application of the regional bound to every piece separately
would pay for every new boundary. Growing all constructions
simultaneously in the original graph could also invalidate the
deadline for using a reserved tree, since many other paths could
occupy vertices near its exits in the meantime. We instead consider
**independent maximal runs**, form temporary connections between
the stopped configurations, and continue just one of them.

## 1. The system estimate

In the bounded case put $`B=z`$ and $`D_0=D`$. In the other case put
$`D_0=\lceil L(n)\rceil`$ and $`B=2+D_0 s+q`$. Suppose there are
$`p`$ disjoint strong path-of-sets systems of length four and width
$`k`$ in $`G`$, each occupying at most $`m`$ vertices including the
connecting paths, where $`n/p\le m\le 2n/p`$. Write

```math
 W=\left\lceil C_0(m/k)L(n)^2\right\rceil .
```

We claim that for a sufficiently large absolute $`C_0`$ and then a
sufficiently large absolute $`C_1`$, necessarily

```math
                k\le C_1(B/p+D_0 W^2).                       \tag{4}
```

Throughout the proof suppose (4) fails. We may take $`k`$ as large
as needed. In particular $`10^6 m/k\le n^{1/3}`$ and
$`2(10^6 m/k+2)\lt n`$, since $`k^3`$ exceeds a sufficiently large
constant times $`m^2`$ and $`m\le2n`$. Constants such as $`10^6`$ below
can be increased by first fixing them, then $`C_0`$, then $`C_1`$.

### What an individual run can use

We specify the needed conclusions of the cluster argument. In each
system write the clusters as $`C_0',C_1',C_2',C_3'`$, with terminal
sets $`A_j,B_j`$ of size $`k`$ in each. The primes distinguish the clusters
from numerical constants. Use the cluster argument with system
order bound $`m`$, local distance scale $`L_*=\lceil(m/k)L(n)\rceil`$,
and $`W`$ as above. Its distance estimates only improve with this
choice of $`L_*`$. The larger allowance for one adjustable operation
pays for returns across several systems.

1. In the first cluster there are at least $`\lfloor k/200\rfloor`$
   disjoint subdivided trees, each with a three-arm core and a fork
   to two leaves at each tip. They extend along the system paths to
   six distinct $`A_1`$ terminals per tree. This is the rooted forest
   step of the cluster argument using
   [Hodor, La, Micek and Rambaud, Theorem 7](https://arxiv.org/pdf/2404.17306v3#page=5).
   All the extended trees remain disjoint.
2. In $`C_1'`$, avoiding at most $`10^{-8}k`$ forbidden vertices,
   one can take a connected subgraph $`J`$ of diameter $`O(L_*)`$
   and good subsets of $`A_1,B_1`$ in it, missing at most $`10^{-4}k`$
   from either set. The linkage in $`J`$ between any two, three
   or four distinct good entrances in $`A_1`$ and as many good
   destinations in $`B_1`$ has free pairing and total cost $`O(L_*)`$.
   For four entrances we also have the exceptional case. One
   entrance can be any given vertex of $`J`$ if the other three can
   each be chosen from a separate pair of good $`A_1`$ terminals,
   the six terminals all distinct. This follows by the four-group
   flow and price bound in the cluster argument. The exceptional
   entrance may coincide with an offered terminal.
3. An adjustable extension starts by exhibiting a choice up to
   $`J`$ outside the current forbidden set $`F_i`$ of this run.
   The support before reaching $`J`$ avoids $`J`$ except for its
   designated entrances and has size $`O(W)`$. The choice is one
   of the following.
   * Two paths differing by one or two between two forks, or in
     the unrestricted-degree version paths on two or three forks
     with joint gcd one or two of the within-pair differences.
     One fixed outer arm to a good entrance is used per fork.
   * An edge with two disjoint exits from each end, allowing the
     two at each end to share their start only. The four entrances
     are either distinct and good or available as in the exceptional
     case of item 2.

In the first type it suffices that each alternative is a simple
passage when used, with no simultaneous use of paths for different
alternatives. Only the support of their union is charged.

Once such a choice is available the rest of the extension is internal
to that system. In particular the destinations are selected **after**
protecting the choice. The paths from the destinations to the third
cluster and from the third to the fourth have disjoint interiors
outside the clusters. The unavailable set away from $`J`$ costs at most
that many path losses per family. All required short trees and links
are thus still selected as in the cluster argument. The arbitrary
linkage pairing in $`J`$ is sufficient since the two sides of the
adjustable passage are chosen afterwards.

For clarity about the time and size bounds, the actual construction in
[eg17, three growing paths](https://github.com/1337isnot1337/solved-conjectures/blob/54d20085739ee59eebb94a20c5d3d0ef7b0baf39/research/erdos-gyarfas-conjecture/EG17-WELL-LINKED.md#three-growing-paths)
uses three paths from a common start and $`32W`$ rounds of three visits.
It targets a power $`P\in[256W^2,512W^2)`$. In each visit an adjustable
extension and enough ordinary steps bring that path within $`W`$
above the next target $`\lfloor jP/(32W)\rfloor`$. Ordinary length
added in a visit is at most $`17W`$. Each current end tree has
$`\lceil b_0 W\rceil`$ reserved exits, and its support including
reserved paths is $`O(W L_*)`$. Only a bounded number of trees are
held at once. A single visit consumes $`O(W)`$ new vertices in the
fourth cluster including any part of the initial choice in that
cluster. Between selection of a tree and its last use only a bounded
number of such visits intervene. This sets the required constant
$`b_0`$ as in that proof. The upper bound $`W`$ on an individual
extension's length will follow by choosing $`C_0`$ large compared with
the fixed constants of the initial choice below and the internal
linkages. In particular these length bounds are independent of
$`b_0`$. Choose $`C_1`$ last. The forbidden set $`F_i`$ has size
$`O(W^2)`$ at all times and the pruning conditions, including any
required small constant multiple of $`k`$, hold.

A run reaching the end would close through a new common tree to get
three paths of lengths in $`[P,P+2W]`$. Two have matching parity.
The independent changes on one of them supply every even change in
$`[-16W,16W]`$ by
[eg17's integer interval lemma](https://github.com/1337isnot1337/solved-conjectures/blob/03e19e6a78797a9fd7d084e484e3d77db4df58fa/research/erdos-gyarfas-conjecture/EG17-TERMINALS.md#an-interval-from-different-menus),
hence a simple cycle of length $`2P`$. Thus a run must stop **before
an adjustable extension**, on failure to find the choice in item 3
for any suitable $`J`$. Here we allow the initial choice to use all
of $`G`$, requiring only the size, entrance, passage and avoidance
conditions just stated. The internal continuation uses no assumption
on where the initial choice was found.

### A simultaneous supply at the stopped configurations

For each system separately take such a stopped run. Other runs impose
no restrictions on it. Write $`F=\bigcup_i F_i`$, so $`|F|=O(pW^2)`$.
At least half the systems have at most $`10^{-8}k`$ vertices of their
second cluster in $`F`$, by disjointness and the assumed failure of (4).
In each of these systems fix $`J_i`$ as in item 2 avoiding **all**
of $`F`$. Use just these systems. The auxiliary graphs $`J_i`$ are
pairwise disjoint.

Temporarily enlarge $`F`$ by up to $`O(p m/k)`$ vertices outside all
$`J_i`$. Even with such an enlargement one has
$`B+(D_0+1)|F|\le 10^{-7}pk`$ for sufficiently large $`C_1`$.
At each extraction discard the extended trees touching $`F`$, of
order greater than $`10^5m/k`$, or with a terminal not good in their
$`J_i`$. In total at least $`pk/1000`$ trees remain. Indeed each system
loses at most $`k/10^5`$ oversized trees and $`10^{-4}k`$ to terminal
quality, and the losses to $`F`$ over all systems are at most $`|F|`$.

Partition into nearest-core cells in $`G`$ just as in
[the proof of Theorem G](VARIABLE-EXPANSION-BOUNDARIES.md#2-packing-shallow-models),
temporarily deleting $`F`$, every $`J_i`$ and all surviving outer arms
except their forks. A cell is connected and contains one entire
core. At most $`n k/(10^6 m)\le pk/10^6`$ cells have size greater
than $`10^6m/k`$. In the bounded case exclude all cells containing
a mark or a neighbour of $`F`$, where the marks are the low-degree
vertices and one noncut vertex per leaf block. This costs at most
$`z+D|F|`$ cells. In a remaining cell we have the local two-path
or edge alternative by Section 1 of Theorem G.

In the unrestricted case use
[eg17's cell exclusions](https://github.com/1337isnot1337/solved-conjectures/blob/03e19e6a78797a9fd7d084e484e3d77db4df58fa/research/erdos-gyarfas-conjecture/EG17-TERMINALS.md#extracting-a-choice-in-a-surviving-cell)
with the forbidden set consisting of $`F`$ and the distinct outside
neighbours of the entire region. This costs

```math
                 2+O(D_0(s+|F|))+q
```

cells. To match the hypotheses, the cells are disjoint in the
original region and the order threshold is at most $`n^{1/3}`$.
The disjoint-link count for contacts collapsed onto one site
therefore uses at most $`O(L(n))`$ possible lengths. The comparison
for a one-attachment component has order at most $`2(10^6m/k+2)\lt n`$
even with doubling, and any residual witnesses in different cells
are disjoint and counted by the single regional $`q`$. The result
in a surviving cell is an edge alternative or the within-pair gcd
alternative of item 3. In both cases a cell survives by (4)'s
assumed failure.

If the choice uses only its own forks, continue along one good
outer arm per required fork, reaching $`J_i`$. In the edge alternative
a fourth exit may need to leave the cell. As in the cluster
argument, step to a neighbour outside, avoiding the forbidden set.
If already on a $`J_j`$, stop. If on an outer arm, follow that arm
to its $`J_j`$. Otherwise follow the search path in the next cell
to its core and continue along the corresponding tree to its
$`J_j`$. The search path costs at most the order of the first cell,
even for a large second cell, since the outside neighbour in the
search graph has that bound on its distance to the first core.
The supporting tree costs at most $`10^5m/k`$. This entire choice
costs $`O(m/k)`$ vertices.

If $`j=i`$, the fourth exit either gives a good terminal disjoint
from the three others by the outer-arm rule, or an arbitrary vertex
of $`J_i`$ with all three paired options available. We can continue
the stopped run of system $`i`$, a contradiction. This includes an
edge at the first fork giving four good exits directly. Otherwise
we have a link from $`i`$ to $`j`$ with three fork exits at $`i`$ and
one exit at $`j`$. In this last case **both** outer arms at each
of the three forks remain available, because the fourth exit
uses a different system once outside the cell.

### Using a circuit of systems

Reserve all vertices of this link outside the $`J_i`$, including
both options at each of its three forks. Add these reservations
to the temporary enlargement of $`F`$. Leave the $`J_i`$ fixed and
do not forbid any of their vertices. Recompute the surviving
trees and cells for the next extraction. Repeating to $`3p`$ links
fits the allowed enlargement. The multigraph of links on the
systems contains a circuit of length $`O(L(n))`$, as in Theorem G
by a parallel pair or minimum-degree-three pruning and the
girth bound.

Take one link of that circuit as primary, from $`i`$ to $`j`$.
Extend its fourth arm from $`J_j`$ along the rest of the circuit
to $`J_i`$. To traverse another link use one of its fork exits and
its fourth exit in either order. At every intermediate system
join the two involved entrances by a shortest path in its $`J`$,
possibly of length zero. These paths have length $`O(L_*)`$. The
circuit visits each such system only once and the link supports
are disjoint outside the $`J`$ graphs. Thus the extension is simple,
avoids the other arms and ends on its first return to $`J_i`$.
It leaves the primary three pairs of good entrances intact.
It may reach a vertex of $`J_i`$ where one of these offered arms
ends, precisely the exceptional case of item 2. The total support
of the resulting choice is at most $`C_2 (m/k)L(n)^2`$ for an
absolute $`C_2`$ determined by the cell, tree, girth and diameter
bounds. This is the specific size allowance in item 3, fixed
before $`C_0`$.

Continue **only run $`i`$**. It can use this choice since it avoids
$`F_i`$. The other histories and temporary reservations are irrelevant
now. Thus even in its own fourth cluster the only added occupation
before the internal continuation is from this one choice of size
$`O(W)`$. The time bound for all held trees of run $`i`$ is unchanged.
We have contradicted the stopping condition of one run in every
case. This proves (4).

## 2. Widths and weighted cuts

Order the subgraphs by nonincreasing treewidth. Let $`t_j`$ denote
the $`j`$-th width. Of the first $`j`$ subgraphs at least
$`p=\lceil j/2\rceil`$ have order at most $`m=2n/j`$. Indeed fewer
than $`j/2`$ can exceed this order. Take $`t_j`$ large enough and
apply [Chuzhoy and Tan, Theorem 2.3](https://home.ttic.edu/~cjulia/papers/GMT-v3-full.pdf#page=7)
at length four, discarding the additional clusters as in eg17.
Each of the $`p`$ subgraphs has a strong path-of-sets system of
the same integer width $`k\ge c t_j/L(n)^{a_0}`$ for some absolute
$`a_0`$. The size hypothesis in (4) holds and the systems are disjoint.
Consequently

```math
 k=O\left(B/j+D_0^{1/3}(n/j)^{2/3}L(n)^{4/3}\right),
```

by solving (4) with the stated $`W`$. Multiply by the logarithmic
factor for treewidth. Bounded values of $`1+t_j`$ are absorbed by
the second term. Summing over $`j`$ and using
$`\sum_{j\le d}j^{-2/3}\le3d^{1/3}`$ and
$`\sum_{j\le d}1/j=O(L(n))`$ proves (1) and (3).

Split every component of weight greater than $`K`$ at a weighted
centroid bag of an optimal tree decomposition. Namely, put each
vertex weight at a single bag containing it, then choose a node of
the tree with at most half the total weight in each remaining tree
component. Deleting this bag leaves graph components of at most half
the weight by the tree decomposition axioms. In the edge version
delete all incident edges of that bag. The bag vertices then have
weight at most one each as isolated vertices. Ignore them thereafter.

At recursion depth $`j`$ there are at most $`Q`$ disjoint subgraphs
to split, and there are at most $`1+\log_2 Q`$ depths. Hence (1)
or (3) applied in the original graph at each depth gives the claimed
vertex bound in Theorem I and gives (2) with $`L(n)`$ in the bounded
case.

To replace the logarithm in (2), write $`u=n/Q\ge1`$. If $`D>u`$,
deleting all edges fits the bound. Otherwise use Theorem E at order
$`K'=\lceil u^A\rceil`$ for a fixed integer $`A`$ with $`Ac\ge1`$
for the exponent of that theorem. The degree hypothesis holds
and the initial edge loss is $`k'=O(z+Q)`$. In the resulting
components write $`n_i`$ for order, $`z_i`$ for the two counts measured
internally, and $`Q_i`$ for weight divided by $`K`$. Theorem E's
accounting gives $`\sum z_i\le z+4k'`$. Apply the preceding
$`L(n)`$ version in each such component with $`Q_i>1`$ as a host.
Now $`L(n_i)=O(L(u))`$ and

```math
 \sum_i n_i^{2/3} Q_i^{1/3}
 \le n^{2/3} Q^{1/3}.
```

Since $`Q\le n`$, the extra costs in $`Q`$ fit (2). $`\square`$

### An application to marks on a cycle

For a cycle of length $`h`$ give unit weight to its vertices only.
For $`1\le K\lt h`$ we can hit all connected subgraphs containing
more than $`K`$ of these marks with at most

```math
 O\left(D L(nK/h)^a \left(z+D^{1/3} n^{2/3}(h/K)^{1/3}\right)\right)
```

vertices. For example take both endpoints of every deleted edge.
If $`D`$ is fixed, $`z`$ is bounded and $`h\ge n^{4/5}`$, the cost is
$`o(h)`$ for $`K=n^{2/5+\epsilon}`$ with $`0\lt\epsilon\lt2/5`$.
The remaining pieces may meet the cycle in many separated traces,
and $`K`$ still grows. This does not yield tight radii at a uniformly
chosen cycle vertex or the ordered passage hypotheses needed for
an exact length.

For the distinction between partial and full results see the
[overlap and verification notes](VARIABLE-EXPANSION-SOURCES.md).
