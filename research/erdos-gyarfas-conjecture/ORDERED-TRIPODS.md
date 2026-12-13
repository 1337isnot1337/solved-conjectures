# A common arc and a forest of long tripods

12 December 2026. Research for [issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296)
on [Erdős #64](https://www.erdosproblems.com/64). Author check only.
The aim here is to control attachments far from a longest cycle
without assuming bounded treewidth. The resulting local restriction
does not resolve the conjecture.

## Statement

Let $P$ be a longest cycle in a finite simple graph or a longest
simple path with specified ends. Divide its vertices into $k$
nonempty consecutive blocks, each spanning fewer than $L$ edges.
Suppose we have pairwise vertex-disjoint tripods. Each consists of
three paths of length at least $L$ from one center to three distinct
tips on $P$, meeting only at the center and otherwise avoiding $P$.
Take $`L\ge2`$ and $`k\ge3`$. Each tripod meets three distinct
blocks, since a passage between tips in one block would extend $P$.

**Theorem.** Fix any one block $R$. Make a multigraph on the other
$`k-1`$ blocks, putting in one edge for each tripod meeting $R$,
between the two other blocks it meets. This graph is a forest.

Thus there are at most $`k-2`$ tripods at a given block and at most
$`k(k-2)/3`$ tripods in total. The local bound is sharp in the
following abstract sense. Give every tripod a tip on each of two
fixed blocks, in opposite orders, and a private third block. No
exchange using these tips and preserving all interblock edges can
use the private blocks, and the two opposing orders allow only
disconnected nonempty exchanges. This is a statement about exchanges
with the prescribed edges. It does not show sharpness for longest
cycles.

The proof gives a stronger test based on intervals of tips in $R$.
It uses only the absence of an extension preserving all interblock
edges. In the path case close the path with a new private path of
length two, which must be retained throughout.

## Exchange rule

Cut an even number of selected tips in each block, deleting the
subpaths from the first selected tip to the second, third to fourth,
and so on, in the order of that block. Each active tripod has two
selected tips. Insert its passage between them. When this gives one
simple cycle it gives the required extension. Indeed the number of
deleted subpaths is the number of passages inserted, and each
passage is longer than a deleted subpath. The interiors are disjoint,
including when an unused tip lies inside a deletion. In the path
case remove the private closing path at the end.

Use an orientation of the closed object beginning with $R$. Give
each tripod meeting $R$ its rank on $R$. On any other block the
tips with such ranks occur in decreasing order. Two increasing
ones would permit the ordinary two-passage exchange at those two
blocks. Two tripods cannot meet the same three blocks, since on two
of the three the orders must agree.

On any chosen other blocks, choose two such tips per block, with
ranks $`b_i\gt a_i`$ in order. The indices $i$ are in block order.
Call these rows and associate to each its interval $`[a_i,b_i]`$.
We may select any sublist of rows. A rank can occur at most twice
in those rows. Use the following convention.

- For a rank occurring once, use the passage from that occurrence
  to its tip on $R$.
- For a rank occurring twice, use the passage between the two
  occurrences, leaving its tip on $R$ unselected.

There are evenly many singly occurring ranks. So these are legitimate
cuts, provided the retained arcs and passages are connected. For
testing connectivity, add formal symbols $`-\infty,+\infty`$ at the
two ends of $R$, respectively. Distinguish all occurrences in rows.
Two matchings describe the whole test.

1. For a sublist indexed $`0,\ldots,h+1`$, the exterior matching
   joins $`+\infty`$ to $`b_0`$, then $`a_i`$ to $`b_{i+1}`$ for
   $`0\le i\le h`$, and $`a_{h+1}`$ to $`-\infty`$.
2. The return matching pairs both occurrences of each duplicated
   rank. Remove them from the sorted list of all symbols, including
   the infinities. Pair the remaining symbols consecutively, starting
   with the first two. This describes exactly the retained parts of
   $R$ and the tripod passages.

The union of the matchings must be connected. It is harmless to
distinguish a formal end of $R$ from a first or last tip even if
they coincide physically. This just subdivides a retained connection.

**Two rows.** For two rows in order with
$`a_0\le a_1,\ b_0\le b_1`$ the matchings give a connected exchange.
With four different labels, in descending order the middle two are
$`b_0,a_1`$ in either order. If they coincide they are also paired.
If instead the two high ranks coincide or the two low ranks coincide,
pairing those duplicates and applying the same rule to what remains
also gives a single circuit. The case of two equalities was already
excluded by the three-block test.

## Interval test

**Claim.** Suppose that some nonempty list of rows covers its
whole span at least twice between consecutive ranks. That is,
between the least and greatest rank in the list, every real number
which is not a rank lies in at least two row intervals. Then some
sublist gives a connected exchange.

Assume the two-row test has failed throughout. No two intervals are
identical. List the inclusion-maximal intervals as
$`B_i=[l_i,r_i]`$ in row order for $`1\le i\le s`$. Both endpoint
sequences are strictly decreasing, by maximality and the two-row
test. Every row before $`B_i`$ has lower endpoint strictly larger
than $`l_i`$. Otherwise it would contain $`B_i`$ or pass the
two-row test with it. Every row after $`B_i`$ has upper endpoint
strictly smaller than $`r_i`$.

Let $`p_i`$ be the smallest lower endpoint of an earlier row
contained in $`B_i`$ and $`q_i`$ the largest upper endpoint of a
later row contained in $`B_i`$. Default to $`+\infty`$ and
$`-\infty`$ respectively for empty choices. Put
$`l_0=+\infty,\ r_{s+1}=-\infty`$. Then

```math
 \min(l_{i-1},p_i)\le\max(r_{i+1},q_i).
```

Indeed these are the minimum lower endpoint over all earlier rows
and the maximum upper endpoint over all later rows. For example an
earlier row not in $`B_i`$ has upper endpoint greater than $`r_i`$
and is contained in an earlier maximal interval. A strict reverse
inequality would leave an open interval covered only by $`B_i`$.

It follows that there is a sublist of rows
$`[a_j,b_j]`$, $`0\le j\le h+1`$, for some $`h\ge1`$, satisfying

```math
\begin{aligned}
 a_0&\gt a_1\gt\cdots\gt a_h\le a_{h+1},
 \\ b_0&\le b_1\gt\cdots\gt b_h\gt b_{h+1},
 \\ a_j&\le b_{j+2}\qquad (0\le j\le h-1).
\end{aligned}
```

If $`p_i\le q_i`$ use the two witnesses around $`B_i`$.
Otherwise start a chain wherever $`p_i\le r_{i+1}`$, end one
wherever $`l_{i-1}\le q_i`$, and note that at every other index
$`l_{i-1}\le r_{i+1}`$. Index one is a start and the last an end.
Index one cannot be an end. Use the first end and the last start
strictly before it, with all maximal intervals between them
included. This gives the desired sublist by taking the earlier and
later witnesses at its two ends.

### Why the exchange is connected

Minimize $h$ among all sublists satisfying the displayed conditions.
Read the exterior matching as a list of intervals

```math
 J_{-1}=[b_0,+\infty],\qquad
 J_i=[a_i,b_{i+1}]\quad(0\le i\le h),\qquad
 J_{h+1}=[-\infty,a_{h+1}] .
```

All have positive length. In this order their lower endpoints are
strictly decreasing, and so are their upper endpoints. Write them
as $`[L_i,U_i]`$. Consecutive intervals meet, including a possible
touch at a common endpoint.

Call an index $i$ a triple overlap if $`L_i\le U_{i+2}`$.
No two triple overlaps are consecutive. Indeed if $`i-1,i`$ are
such indices, $`0\le i\le h-1`$, delete row $`i+1`$.
For an internal deletion the required new inequalities are exactly
$`a_{i-1}\le b_{i+2}`$ and $`a_i\le b_{i+3}`$. At $`i=0`$ the
first condition is $`b_0\le b_2`$ instead, so the first row still
lies inside the next. At $`i=h-1`$ the last condition is
$`a_{h-1}\le a_{h+1}`$ instead. When $`h=1`$ the two end
conditions give the two-row test. All cases contradict our choice.

Where two consecutive intervals just touch, the two occurrences of
that rank are paired by the return matching. Suppress this degree-two
connection, merging those intervals. Continue until consecutive
intervals overlap strictly. Both endpoint orders remain strict.
There are still no consecutive triple overlaps. In detail, before
merging, no interval meets the interval two places away across the
touch, since both endpoint orders are strict. Any triple overlap
after merging thus already existed on one side of the touch,
possibly involving the merged interval at one end. Two consecutive
triple overlaps straddling the merge would require an interval on
each side to meet across the touch, which is impossible.

Reindex the resulting intervals $`0,\ldots,n-1`$ and write their
upper and lower endpoints as $`U_i,L_i`$ again. For $`n=1`$ the
two infinities pair and the circuit is connected. Otherwise, in
descending order the endpoints come in the following unordered pairs.

```math
 \{U_0,U_1\},\quad
 \{L_i,U_{i+2}\}\ (0\le i\le n-3),\quad
 \{L_{n-2},L_{n-1}\}.
```

To verify this order use $`L_i\lt U_{i+1}`$ and
$`L_i\gt U_{i+3}`$ when defined. The latter follows because a
fourfold intersection would give consecutive triple overlaps.
Within each indicated pair the order is immaterial. Ties only occur
within a pair, so the list is exactly the return matching even after
the duplicate rule. Contract each exterior interval to a vertex.
These return edges join consecutive vertices on the two parity
lists and join the lists at each end. This is connected, including
the case of two parallel edges for $`n=2`$. Undoing the suppressions
proves the claim.

### From intervals to the forest

A cycle in the graph at $R$ would have one row at each of its
vertices using its two incident cycle edges. Each edge rank occurs
exactly twice. Between consecutive ranks the cut of the cycle into
smaller and larger ranks is nontrivial. There are at least two
transitions around the cycle, giving exactly the required double
coverage. The interval test gives a contradiction.

## A parity formulation for the remaining problem

For any nonempty legal selection in the exchange rule, contract its
passages. The retained arcs form a red 2-factor and the deleted arcs
a blue 2-factor on these contracted vertices, allowing loops and
parallel edges. Write $r,b$ for their numbers of components. A
successful exchange means $`r=1`$.

Form the intersection graph on the selected passages, adjacent when
their pairs of tips alternate around the cycle, and let $Q$ be its
Laplacian over the field of two elements. Then

```math
                    \dim\ker Q=r+b-1 .
```

For a direct proof assign a bit to each arc between successive
selected tips. Require that at each passage the two incident red arcs
get the same bit, and likewise the two blue arcs. There are $`r+b`$
free bits. Record the sum $`x_i`$ of the two colors' bits at passage
$i$. Thus the bit changes by $`x_i`$ at either occurrence of $i$.
Conversely these changes always give consistent bits around the
circle, with one free starting bit. For the two red bits at $i$ to
agree requires

```math
               \sum_{j\sim i}x_j+\deg(i)x_i=0 .
```

Indeed, between occurrences of $i$, every other passage contributes
its change once for an alternation and zero otherwise. The red arcs
are on opposite sides of the occurrences if the number of intervening
tips is even, in which case the two changes at $i$ contribute an
even multiple. For odd separation in this count they are on the same
side and there is one change at $i$. This parity is the degree
parity. The blue comparison gives the same condition. This proves
the identity.

In particular, by the matrix-tree theorem, an odd spanning-tree
count in the intersection graph is equivalent to both colors being
connected. This sufficient test for a gain can lose solutions. With
two outer rows having four distinct ranks and
$`a_0\lt b_0\lt a_1\lt b_1`$, the two-row test succeeds but the blue
factor has two components.

Here is one possible approach to a stronger bound. Suppose a
counterexample to $`t\le k-2`$ for the **abstract** exchange problem
has been chosen with the fewest tripods, where $t$ is their number.
Remove empty blocks. For every proper nonempty subfamily of $s$
tripods, the number of blocks it meets is at least $`s+2`$, since a
successful exchange of the subfamily would also work in the whole
diagram. Thus $`t=k-1`$ by deleting one tripod. No block has a
single tip, and some block has exactly two by the average.

Make a graph on the $t$ tripod names using as edges successive tips
within each block. It has $`3t-k=2t-1`$ edges, while every proper
nonempty set of $s$ vertices spans at most $`2s-2`$ edges, by the
same subfamily condition. An even edge set specifies cuts on the
original blocks. At every tripod an even number, hence zero or two,
of its tips see a change in membership of the two incident edges,
where interblock edges are outside the set. These are exactly the
selected tips. Conversely every legal cut choice gives such an
even edge set. The missing step is to force a nonempty choice with
one red circuit. The sparsity inequalities alone have not been
shown to give this conclusion.

## Overlap, limitations and checks

The block partition and two-tripod exchange appear in
[eg17's work](https://github.com/1337isnot1337/solved-conjectures/blob/96fc694bdbb93c5bdb7767a83d79ca1d08255c3c/research/erdos-gyarfas-conjecture/EG17-CYCLE-ROOTS.md).
The [earlier bridge note](LONGEST-CYCLE-BRIDGES.md) uses
Li and Liu and the [November machine proof](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/0558528cf94227361abff0641592f71fba6b61ad/attacks_landmark/chords_of_longest_cycles/output.md)
to handle few exceptional gaps. [Thomassen](https://doi.org/10.1016/j.jctb.2026.03.001)
uses independent attachments and cycle exchange. None of those
steps gives the double-coverage criterion used here.

Concurrent work for the same question includes
[eg07](https://github.com/1337isnot1337/solved-conjectures/pull/1988)
on packing and separation, [eg05](https://github.com/1337isnot1337/solved-conjectures/issues/296)
on the weighted cycle problem, and
[eg20](https://github.com/1337isnot1337/solved-conjectures/pull/1968)
on forced common orders and exchanges using two packets of four
links. The latter reports a stronger global bound
$`O(k^{3/2})`$ using a different argument. The point here is the
forest at every common block and the local constraint even on
intervals with no repeated rank. Neither estimate gives the desired
uniform vanishing proportion of far-reaching tripods for arbitrarily
slowly diverging arm lengths.

Further searches on 12 December 2026 UTC included “tripods” with
“longest cycle”, “attachment points”, “dominating cycle” with “cubic”,
“vital linkage”, “unique cycle” with “prescribed edges”, “chord
diagram”, “interlacement” with “circuit”, “Euler tours” and “matching”.
Checked GitHub code, issues, repositories and commits, including the
nondefault [EvanDashRust research branch](https://github.com/EvanDashRust/Conjecture-Killers/tree/3093e2eaaee76513d760d53d9d1f561a2c12a0f6/Research/Erdos64/work/astra63),
[Hexagon Math](https://hexagonmath.org/api/v1/works?q=cubic%20graph),
[DataCite](https://api.datacite.org/dois?query=%22dominating%20cycle%22%20AND%20%22cubic%22),
[Zenodo](https://zenodo.org/api/records?q=%22longest%20cycle%22&size=20),
[OpenAIRE](https://api.openaire.eu/search/publications?keywords=longest%20dominating%20cycle%20cubic&format=json&size=50)
and arXiv, with bounded coverage. [Wu and Peng, v1](https://hexagonmath.org/pdf/2612.00209v1)
treat particular endpoint rotations and two-edge repairs in
pentagonal truncations. [Mazák](https://arxiv.org/abs/2611.22037)
studies the circumference ratio in highly cyclically connected cubic
graphs. [Haxell, Seamone and Verstraëte](https://mathweb.ucsd.edu/~jverstra/independent-final.pdf)
use independent domination for nonuniqueness of Hamilton cycles.
No novelty or exhaustive coverage claim.

[Finite check](check_ordered_tripods.py) with Python 3 and assertions
enabled. For two through four rows it goes through 19,609 weak
orders with multiplicity at most two, including 748 double covers.
For each double cover and each list satisfying the chain conditions
it finds a shortest witnessing sublist and traces the physical edge
set, 857 tests. It also checks 44,718 orders of projection cycles
of sizes three through six up to reversal and rotation of the
abstract cycle, retaining the full order of the outer blocks.
These are finite checks of the construction.
