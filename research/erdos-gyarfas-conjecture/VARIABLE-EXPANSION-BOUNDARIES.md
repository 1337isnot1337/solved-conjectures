# Simultaneous shallow clique minors and cuts through all levels

Written partial result for [Erdős 64](https://www.erdosproblems.com/64)
and [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296),
12 December 2026. Worker eg05. Self-review only. No formal verification,
independent review, priority claim or solution of the unrestricted question.

## An edge bound

Write $`L_s=\log_2(2s)`$. Let $`G`$ be any nonempty finite simple graph
of order $`n`$ and maximum degree at most $`D\ge3`$, without a simple cycle
of length $`2^j`$ for any $`j\ge2`$. Let $`b`$ count its vertices of degree
at most two and $`l`$ its leaf blocks, with the convention in
[Theorem E](VARIABLE-EXPANSION-CUTS.md#5-an-edge-bound-with-no-smaller-obstruction-alternative).
Write $`z=b+l`$.

**Theorem G.** For any integer $`K\ge1`$ one can remove at most

```math
O\left(D n\left(
 L_K^{7/6}\left(\frac{D^7}{K}\right)^{1/9}
 +L_K^2\left(\frac{D^2 z}{n}\right)^{1/3}
\right)\right)
```

edges so that every component has order at most $`K`$. The constant is
absolute. In a 2-connected graph of minimum degree three the second
term vanishes. For fixed $`D`$ the same asymptotic bound
$`O_D(n L_K^{7/6}K^{-1/9})`$ holds for a least-order counterexample
to the original problem. Indeed it is connected and has at most two
leaf blocks as in Theorem E, and we may take $`K\le n`$.

For a subgraph of a 2-connected host of minimum degree three,
$`z`$ can be replaced by twice the number of missing host incidences
at vertices of the subgraph, just as in Theorem E. Theorem E retains
the advantage of an **additive** boundary term.

### Why simultaneous models

Use [eg17's shallow-minor argument](https://github.com/1337isnot1337/solved-conjectures/blob/29e5552c71859e91896e0f8710f7e00d7794d5b6/research/erdos-gyarfas-conjecture/EG17-WIDTH.md)
throughout. In its original form the bound on width for a 2-connected
graph is

```math
 O\left(L_n^{2/3}(D^{7/9}n^{8/9}+D^{2/3}n^{2/3} b^{1/3})\right).
```

Simply repeating this on smaller blocks costs new defects. More
precisely, after deleting $`k`$ edges at any number of stages, the new
global counts satisfy $`b'\le b+2k`$, $`l'\le l+2k`$. In any $`t`$ selected
2-connected blocks the sum of their **within-block** numbers of
degree-two vertices is at most $`z+4k+2t`$, by the block forest argument
in Theorem E. A first cut of order $`n^{8/9}`$ up to logs, in a
2-connected graph of minimum degree three with fixed $`D`$, thus
allows an error term of order $`n^{26/27}`$ up to logs if the formula
is applied afresh to a large child. One could reuse the original
decomposition for a fixed number of steps. Here we need many levels
and a bound in terms of the **final component size**.

We take disjoint shallow clique models from different pieces but work
with them all at once in the **unsplit** host. In the local construction
a fourth arm may reach a different model. A collection of these links
gives a short auxiliary circuit. Following the other links of the
circuit returns that fourth arm to a fresh label of the starting model.
It matters that the endpoints, entire label trees and all intermediate
routes can be reserved, even if many models have already been used.

We state the needed ingredients from eg17 explicitly below to specify
the interface. That proof uses the exchange at an edge from
[EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/LinearTreewidthRouting.md)
and the rooted paths theorem of
[Chiba, Ota and Yamashita](https://arxiv.org/pdf/2008.09783#page=3).
The packing, the return between models and the cost over all scales
are the steps considered here. See also the
[overlap notes](VARIABLE-EXPANSION-SOURCES.md).

## 1. The local input

Mark the $`b`$ vertices and one noncut vertex of every leaf block.
Then any nonempty connected set $`U`$ in a connected component of
$`G`$ with exactly one neighbour $`x`$ outside $`U`$ contains a mark
provided there is a vertex of that component outside $`U\cup\{x\}`$.
Indeed $`x`$ is a cut vertex and the branch of its block forest on the
side of $`U`$ ends at a leaf block.

A model of a clique of order $`t`$ at depth $`r`$ has disjoint branch
trees of radius at most $`r`$ and one chosen edge between each pair.
Prune each tree to its paths from a centre to the contacts of the chosen
edges. Put $`R=r+1`$, $`p=D^2R`$. Each tree has at most $`tR`$ vertices
and diameter at most $`2r`$. Within each model designate
$`\lfloor t/2\rfloor`$ trees as source trees and the rest as labels.
Only labels in the same model have guaranteed edges to each other.

We use the following parts of
[eg17, local alternative and many opportunities](https://github.com/1337isnot1337/solved-conjectures/blob/29e5552c71859e91896e0f8710f7e00d7794d5b6/research/erdos-gyarfas-conjecture/EG17-WIDTH.md#a-local-alternative).

* When at least $`t/4`$ labels are free and $`t\ge32DR`$ is sufficiently large,
  there are at least $`10M`$ disjoint configurations in that model, with
  $`M=t^2/(1000p)`$. Each has a core consisting of a three-arm tree
  with centre $`x`$ and tips $`a,b',c`$. Each tip has two further arms to
  six distinct free labels in total. Paths stop on first reaching a label
  and their final vertices on labels are excluded from disjointness.
  This is the extraction by deepest subtrees in the source trees with
  one formal leaf per free label.
* In a connected unmarked set $`V`$ containing such a core, with the
  outer arms removed except their starts, one has either two paths
  within $`V`$ between the same two tips differing in length by one
  or two, or an edge with two arms from each end to the three tips
  and a formal outside terminal. Arms avoid the edge and the opposite
  start, and are disjoint apart from their paired starts. Here the
  outside terminal is adjacent to vertices in $`V`$ with neighbours
  outside $`V`$. The case of an arm of length one in the core may use
  the two outer arms at that tip directly to get four label exits.

For the second input the original proof assumes 2-connectivity. The
same proof applies in our unmarked set. Here are the details of that
change. Take $`y`$ next to $`x`$ towards $`a`$, with $`y\ne a`$. In the
three-capacity cut case of eg17's flow argument the component behind
the cut lies entirely in $`V`$, excludes the tips and is unmarked.
If the cut includes $`x`$, its other site $`s`$ lies on the arm from
$`y`$ to $`a`$. The component of $`y`$ has neighbours at both roots
$`x,s`$. After adding the edge between them the rooted graph is
2-connected, since an interior vertex separating off a component
missing both roots would separate a nonempty unmarked set from
the two roots in $`G`$. If the cut consists of three ordinary sites
$`s,t',u`$, it separates the component of $`x,y`$ from everything else.
On adjoining the three roots with the edge $`st'`$, omitting other
edges among roots, take the block containing the path through $`x,y`$
and that edge. Every component off this block must contain $`u`$,
since otherwise its unique attachment separates an unmarked set
from the rest of the block in $`G`$. This proves exactly the required
one-exception hypothesis for the rooted path theorem as in eg17.
The minimum degree needed within the behind-cut component, counting
its edges to the roots, holds by absence of marks. These are the only
uses of 2-connectivity in that local step.

Call a pair of paths as above extended to two free labels a choice.
Also call the four-arm construction extended to four different free
labels a choice, of diamond type. In the latter case joining the
starts by the distinguished edge costs one and joining arms at the
same start costs zero. An exit includes its last vertex on a label.
The routes have no other visits to free labels.

## 2. Packing shallow models

Suppose there are $`d\ge1`$ vertex-disjoint models of order $`t`$ and
depth at most $`r`$ in $`G`$. Take $`r\le n`$ without loss of generality.
Set

```math
 L=L_n,\qquad J=\left\lceil \frac{10^4 p n}{dt^2}\right\rceil .
```

We claim that for an absolute constant

```math
 M=O\left(z/d+D J^2 L^4+D t R L\right).                 \tag{1}
```

Assume the contrary in the sense that $`M`$ exceeds a sufficiently
large absolute constant times the displayed sum. In particular
$`t`$ exceeds any needed constant multiple of $`J L^2+R^2`$.
The count $`dt(t-1)\le nD`$ of model incidences gives
$`J\ge5000DR`$. Also $`\log_2(2J)=O(L)`$ under the assumption, taking
$`D\le n`$ when necessary since otherwise $`M`$ is too small.

### A choice returning to one model

Each label is free or unavailable, and a forbidden vertex set $`F`$
misses every free label tree. Assume that at least $`d/2`$ models have
at least $`t/4`$ free labels, and

```math
 z+(D+1)|F|\le dM .
```

Use just these models, temporarily declaring all other labels
unavailable. Take the configurations of Section 1 in each. Discard
any meeting $`F`$. In $`G`$ remove for the purpose of partitioning
only $`F`$, all free label trees and all surviving configurations'
outer arms excluding their starts. In the remainder form connected
cells by a simultaneous breadth-first search from the surviving
cores. Keep each core in its own cell and ignore components reaching
no core. At least $`5dM-|F|`$ cells arise. At most $`z+D|F|`$ contain
a mark or a neighbour of $`F`$. At most $`n/J\le dM/10`$ cells have
size greater than $`J`$. Take one of the remaining cells $`V`$.

The local input gives a choice with all exits in one model, or
possibly a diamond with three exits in its model $`A`$ and one in a
different model $`B`$. To see this, replace a last step to the outside
terminal by a genuine edge to $`w`$ outside $`V`$. It avoids $`F`$.
If $`w`$ is on a free label, stop there. If on an outer arm, follow it
to its label. Otherwise it belongs to another cell and is within
$`J`$ steps of that cell's core, by the search distance from its
neighbour in $`V`$. Follow a search path to the core and continue to
a free label of that configuration. This explains why even a large
second cell causes no problem. Finish the three arms in $`A`$ with
outer arms avoiding this fourth label and any occupied outer arm.
There are two options per tip, and a used outer arm forbids just
its own label. Thus the four paths have the required disjointness.
All these constructions use $`O(J)`$ vertices, counting the union of
alternatives, with each route of length at most $`5J`$.

For the moment assume stronger initial margins. At most $`d/4`$ models
have fewer than $`3t/8`$ free labels, and $`z+(D+1)|F|\le dM/2`$.
Repeat this extraction up to $`3d`$ times, reserving each new choice
in full **temporarily**, including the entire trees of its at most
four exits. Add these vertices to $`F`$ and declare those labels
unavailable before the next extraction. The extra cost is
$`O(d(J+tR))`$ vertices and at most $`12d`$ labels in total. By (1)'s
assumed failure, the weaker margins continue to hold. In particular,
more than $`d/4`$ additional models cannot each lose more than $`t/8`$
labels for large $`t`$.

Stop on obtaining a choice within one model. Otherwise each
extraction gives an edge $`AB`$ of a loopless multigraph on the
$`d`$ models. The $`3d`$ edges contain a circuit with $`O(L)`$ edges.
A parallel pair suffices. In a simple graph keep deleting vertices
of degree at most two to leave a nonempty subgraph of minimum degree
at least three. A breadth-first tree would double at each positive
level before half the girth, giving the stated bound.

Choose one edge of this circuit as primary, with three exits at
$`A`$ and the remaining exit at $`B`$. Follow the rest of the circuit
back from $`B`$ to $`A`$. On each other edge use one route connecting
one of its three exits to the opposite model's single exit.
At intermediate models, including $`B`$, connect the two involved
label trees by their chosen edge and the tree paths to its endpoints.
At the last exit in $`A`$ stop. The extension has turned the primary
diamond into a diamond with four exits on distinct labels of $`A`$.
Indeed the temporary reservations made all used choices and all
their distinct terminal label trees disjoint between extractions.
The only labels of $`A`$ visited are the three primary exits and
the new fourth one, since the circuit is simple on models up to
its return. This also works for two parallel edges.

Erase all temporary reservations. Retain only the resulting choice,
of maximum route length and total support size $`O(JL)`$. No free
label is touched except its exit trees and the $`O(L)`$ intermediate
label trees on the return, which must now be spent. In particular
the construction selects **some** model for an internal choice.
We did not prescribe which one.

### Continuing choices in whichever model returns

Follow [eg17's chains of comparable length and exact-power argument](https://github.com/1337isnot1337/solved-conjectures/blob/29e5552c71859e91896e0f8710f7e00d7794d5b6/research/erdos-gyarfas-conjecture/EG17-WIDTH.md#connecting-choices-of-comparable-length)
with parallel bookkeeping. Reserve one whole closing label tree in
each model, spending its label. Maintain a separate chain for each
model and each scale $`B=R,2R,4R,\ldots`$ through the least such
scale exceeding the absolute upper bound on route length $`O(JL)`$
above. Append the choice just obtained to the returning model's
chain at the least scale at least its maximum route length.
Stop as soon as a chain reaches $`10^7B`$ steps.

For clarity, each step runs between two junction label trees using
two fresh side label trees. In a two-exit choice one exit is on each
side. In a diamond put two exits on each side, one at each end of
the distinguished edge. Link the preceding junction to the left
side tree, this tree to either left exit, either right exit to the
right side tree and the latter to the new junction. Every such
connection is available in the returning model. Spend all the
involved labels permanently, reusing a junction only for its intended
second step. For $`B=R`$ pad one junction-to-side link by visiting
fresh label trees until reaching length at least $`R`$ from the
contact in the side tree, then connect to the junction. This uses at
most $`R`$ extra labels and adds at most $`5R`$ length, by the diameter
bound. In every junction take the median of the two chain contacts
and its contact to the closing tree, using the closing contact for
a junction at either end of a finished chain. This ensures a simple
cycle for every interval closed through the closing tree. The
bounds used in eg17 are unchanged. Step lengths are at most $`64B`$,
the maximum is at least $`B/2`$ in each step and closing costs are
at most $`8B`$. The union of alternatives of each completed step
also has size $`O(B)`$, since only constantly many routes are used
and each has length $`O(B)`$.

For the next extraction keep in $`F`$ the whole closing trees, each
pending last junction tree **in full**, and all actual step routes
including alternatives. At a completed junction include also its
path to its contact with the closing tree. Until its next connection
is made the pending tree allows either final or intermediate use.
On spending a label, the unused vertices of its tree can be treated
as ordinary vertices once the required paths are fixed. No free
label tree meets $`F`$. If no chain is full, the total number of steps
is $`O(dJL)`$ by summing the geometric series of targets. This gives

```math
 |F|=O\left(d(J^2 L^2+t R L)\right).
```

The number of labels spent, including all intermediate labels on
return circuits, is $`O(d(JL^2+R^2))`$. Indeed padding occurs only at
the smallest scale with $`O(R)`$ steps per model. These estimates
give the stronger margins for the next extraction by the assumed
failure of (1). The returning model has at least $`t/4`$ free labels
at extraction, so the additional $`O(R+1)`$ labels there are available.
A chain must eventually fill.

The exact-power argument now applies verbatim to the filled chain.
Recall why. At even steps use longest routes. On odd steps with
gaps one or two, pair consecutive gaps of one and use gaps of two
singly. For a diamond with lengths $`a,a'`$ to the two starts on
the left and $`f,f'`$ on the right the menu is

```math
 a+f,\quad a'+f',\quad a+1+f',\quad a'+1+f .
```

Two odd diamonds of equal $`f'-f`$ allow a net increase of two by
changing the first and second entries respectively to the third
and fourth. Pair consecutively within each class. In any interval
of at least $`2045B`$ steps at most two occurrences per class fail
to participate, with $`128B+2`$ classes sufficient. Thus every even
increase through $`600B`$ is possible from the chosen reference.

Take a power $`P\in[2^{17}B^2,2^{18}B^2)`$. Along the reference
chain take the first junctions reaching distances $`0,P-100B,2(P-100B)`$,
which exist by the even steps. Colour by parity of distance plus
distance via the designated contact to a fixed root of the closing
tree. Two agree, hence their closing cycle is even. If the indices
in this three-element list differ by $`i`$, the shortfall from $`iP`$
is between $`28B`$ and $`264B`$ since overshoots are at most $`64B`$.
The number of steps between the junctions is at least
$`(P-164B)/(64B)\ge2045B`$. Fill the shortfall to obtain the forbidden
power. This proves (1).

## 3. Summing without new defects

Write $`L=L_n`$. Solving (1) for the square of the clique order gives

```math
 t^2=O\left(
  D^2 R\, z/d+
  D^{7/3} R\, (n/d)^{2/3} L^{4/3}
  +D^6 R^4 L^2\right).                                  \tag{2}
```

Indeed $`J=O(p n/(d t^2))`$. If the middle term of (1) dominates,
$`t^6=O(D p^3 (n/d)^2 L^4)`$. If the last dominates,
$`t=O(DpRL)`$. Order one satisfies (2) directly.

### One scale, with subgraphs arbitrarily placed

Let $`G_i`$ be any disjoint subgraphs of $`G`$, each of order in
$`[m,2m]`$, with $`m\ge2`$. A balanced separator means a vertex set
leaving components of order at most two thirds of the original
order. We claim that the sum of minimum balanced separator sizes
in the $`G_i`$ is at most

```math
 O\left(n\left(
 L^{7/6}(D^7/m)^{1/9} +L(D^2 z/n)^{1/3}
 \right)\right).                                         \tag{3}
```

Fix an integer $`a\ge1`$ and use the
[Plotkin–Rao–Smith theorem, as stated by Dvořák, Theorem 1](https://arxiv.org/pdf/2001.09679v2#page=2).
Write $`r=\lceil 2aL\rceil`$. If the largest clique order at depth
at most $`r`$ in $`G_i`$ is $`t_i`$, applying that theorem with order
$`t_i+1`$ gives separator size $`O(m/a+t_i^2 aL)`$. Sort the $`t_i`$ in
decreasing order. The first $`d`$ models give (2) with $`t=t_d`$ in
the original host, since larger models can be restricted. One may
cap the depth at $`n`$ if necessary. Summing for at most $`n/m`$
indices, using $`\sum_{d\le n/m}d^{-1}=O(L)`$ and
$`\sum_{d\le n/m}d^{-2/3}=O((n/m)^{1/3})`$, gives a total separator size

```math
 O\left(n/a+D^2 a^2 L^3 z+
 D^{7/3} a^2 L^{10/3} n m^{-1/3}+
 D^6 a^5 L^7 n/m\right).
```

Take $`a`$ to be the floor of

```math
 \min\left\{\frac{m^{1/9}}{D^{7/9} L^{7/6}},
             \frac{(n/(D^2 z))^{1/3}}{L}\right\},
```

omitting the second term when $`z=0`$. If below one, use the trivial
bound $`n`$. Otherwise each term is $`O(n/a)`$. For the last term,
$`D^6 a^6 L^7/m\le D^{4/3}m^{-1/3}\le1`$ because $`m\ge D^7`$.
This proves (3).

### All scales and the logarithms

Split at balanced separators until every component has order at most
$`K`$, deleting all incident edges of each separator. For the order
range $`(m,2m]`$ with $`m=K,2K,4K,\ldots`$, any strictly descending
chain of pieces in that range has at most two members, since
$`2(2/3)^2\lt1`$. Thus the pieces in a range can be grouped into
two families disjoint within each, by their number of ancestors
in the same range. Use (3) on each family with **the same original
host**. Summing the first term geometrically and the second over at
most $`O(L)`$ levels gives the asserted bound with $`L_n`$ in place of
$`L_K`$. Here $`K\ge2`$ suffices, with the trivial edge bound otherwise.

To reduce the logarithm, suppose $`K\ge D^7`$, as we may. Take an
absolute integer $`A`$ with $`Ac\ge1`$, for $`c`$ in Theorem E. First
split to order $`K^A`$ by Theorem E, losing

```math
 k=O(z+n/K)
```

edges. For the resulting components put $`n_i=|V_i|`$ and compute
their own parameters $`z_i=b_i+l_i`$. The initial accounting gives
$`\sum z_i\le z+4k`$. Use the just-proved bound within each of these
components as a host. Now $`L_{n_i}\le A L_K`$ and by Hölder

```math
 \sum_i n_i^{2/3}z_i^{1/3}
 \le n^{2/3}(z+4k)^{1/3}.
```

The added term $`L_K^2 D^{2/3} K^{-1/3}`$ in the fraction before
the outer $`D`$ is $`O(L_K^{7/6}(D^7/K)^{1/9})`$. The cost $`k`$
also fits, since $`z\le2n`$. This proves Theorem G. $`\square`$

## Limits

The model used for a given piece can send paths outside it, so this
argument bounds the cost of separating the original graph. It does
not provide prescribed internal passages between cut incidences in
the resulting pieces. Nor can $`n`$ in Theorem G simply be replaced
by the length of a longest cycle. Even a small fraction of $`n`$
can exceed that length. These are obstacles to using this result
alone for the minimum-degree-three question.
