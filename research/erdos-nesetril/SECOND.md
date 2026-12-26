# The second largest strong chromatic index at large maximum degree

OpenAI Codex and Cinna Davis, 26 December 2026

A strong edge coloring gives distinct colors to edges that share an endpoint or have an
edge joining their endpoints. Such edges *conflict*. A strong clique is a family of
pairwise conflicting edges. The strong chromatic index is the least number of colors in a
strong edge coloring.

Let $`d=2r+\pi`$, with $`\pi\in\{0,1\}`$, and put $`K=d^2+r^2`$. Write $`T_d`$ for the
blow-up of a five-cycle by independent sets of successive sizes $`r+\pi,r+\pi,r,r,r`$. Join
consecutive sets completely, with no other edges. Containment always means as a subgraph,
allowing extra edges.

**Theorem.** For all sufficiently large integers $`d`$, the maximum strong chromatic index
of a finite simple graph of maximum degree at most $`d`$ containing no $`T_d`$ is

```math
q=K-r-1+2\pi.
```

Thus the first positive gap from the parity-refined bound is $`r+1`$ in even degree and
$`r-1`$ in odd degree. Both second maxima already occur as strong clique numbers.

Ross J. Kang proved that for large $`d`$ the index is at most $`K`$, with equality
precisely for graphs containing $`T_d`$. The theorem here gives the next attainable value.
The equality cases for this second value appear in the companion proof at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/CLASSIFICATION.md>.

We use the coloring criterion in Section 2 and Lemma 5 of Kang’s third addendum of 21
December 2026, including its computer-assisted inequalities. The text used is at
<https://zenodo.org/records/25481458/files/stronghalf%20third%20addendum%20-%20prose.pdf>.
The five parts, pairing of edges and use of Hall’s theorem build on earlier work of Peng
and Wu (<https://doi.org/10.5281/zenodo.25149045>), Cheng and Wang
(<https://arxiv.org/html/2612.29989v1>) and Kang. Here a linear loss in the initial
coloring threshold gives a bounded total deficit. We change the exterior graph before
applying induction, then count the colors saved when the missing edges form a star.

Erdős 149 at <https://www.erdosproblems.com/149> remains open in general. The argument
below gives no explicit degree threshold. See the sources and review at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/second-review.md>.

## Sharp examples

In even degree delete an edge $`wy`$ of $`T_d`$, with $`w`$ in part 0 and $`y`$ in part 1.
In odd degree take the two larger parts to be 4 and 0, delete $`wy`$ in the same positions,
and add $`wz`$ for one $`z`$ in part 2. That part originally had one spare degree per
vertex. Neither example contains $`T_d`$. For even degree this follows by edge count. In
odd degree the edge count is unchanged but the added edge lies in a triangle.

Call edges between consecutive parts *joins*. The only possible new nonconflicts between
surviving joins are between a join from $`w`$ to part 4 and a join from $`y`$ to part 2.
Indeed any new nonconflict must use the missing connector, and choosing the other neighbor
part at either end supplies an alternative connector. In even degree discard the $`r`$
joins from $`y`$ to part 2. In odd degree keep $`yz`$ among them, since $`wz`$ is present.
The new edge $`wz`$ conflicts with every join, since its endpoints see all of parts 1, 3
and 4 between them. This leaves a strong clique of size $`q`$ in either case.

## Extracting the core

Suppose there is a sequence of counterexamples with $`d`$ tending to infinity. For each
$`d`$ take a counterexample $`G`$ with fewest vertices, so any smaller graph of maximum
degree at most $`d`$ avoiding $`T_d`$ admits a coloring with $`q`$ colors. We may pass to
subsequences throughout. Take $`\pi`$ fixed and write $`t=d/2`$.

Apply Kang's coloring criterion (Section 2) to $`H=L(G)^2`$ with $`R=d`$, $`\beta=1`$,
$`p=5d^2/4-9d`$. The vertices of $`H`$ are the edges of $`G`$, with adjacency given by
conflict. Closed degrees are at most $`1+2(d-1)+2(d-1)^2\le 2d^2`$, and $`p\ge229d^2/184`$
for $`d\ge1656`$. The first outcome, at most $`p+7.6d=5t^2-2.8t`$ colors, would even fit in
$`q-1`$ colors for large $`d`$. The other outcome is a strong clique failing the clique
test (1) of Kang. His Lemma 5 with $`\delta=9d\le d^2/184`$ gives five disjoint parts
$`V_i`$, indexed cyclically modulo five, completely joined consecutively, with

```math
\sum_i(d-|V_{i-1}|-|V_{i+1}|)<828.
```

His Section 5.1 gives the parts around an induced five-cycle, and his inequality (9) bounds
the sum by less than $`92\delta/d`$. In particular each size is $`t+O(1)`$ by his identity
(6). Each vertex in these parts has only $`O(1)`$ other incidences.

There are $`O(t)`$ edges from these parts to the exterior. Consequently only boundedly many
outside vertices have at least $`t/2`$ neighbors in their union. Label these vertices and
pass to a subsequence fixing their count and all limits of their five neighbor counts
divided by $`t`$. Call a vertex full on a part if the corresponding limit is one. A vertex
cannot be full on three parts. Add to $`V_i`$ every outside vertex full on both $`V_{i-1}`$
and $`V_{i+1}`$. Write $`P_i`$ for the enlarged parts, $`P`$ for their union, and
$`O=V(G)\setminus P`$. Fullness is unchanged by the bounded additions. In $`O`$ no vertex
is full on two nonconsecutive parts.

Continue to call edges between consecutive parts joins. Other edges in $`P`$ are *chords*,
and edges from $`P`$ to $`O`$ are *links*. Write $`g`$ for the number of missing joins. All
original joins were present and the additions miss only $`o(t)`$ joins, so $`g=o(t)`$. Put

```math
 n_i=|P_i|,\quad a_i=d-n_{i-1}-n_{i+1},\quad A=\sum_i a_i.
```

These quantities $`a_i`$ are bounded integers and can be taken constant. They are
nonnegative, since a negative one would force at least $`n_i`$ missing joins. We call
$`a_i`$ the deficit of part $`i`$ and a part of deficit one a unit part. Then
$`A\equiv\pi\pmod 2`$, and

```math
 n_i=t-A/2+a_{i-2}+a_{i+2},\quad
 M:=\sum_i n_i n_{i+1}-g=5t^2-At+O(1)-g.
```

The first identity follows by substitution and the second by expansion. A vertex of $`P_i`$
missing $`m`$ joins has at most $`a_i+m`$ nonjoin incidences. Thus every vertex in $`P`$
has $`o(t)`$ such incidences, and the total is at most $`At+o(t)`$. At $`A=\pi`$ the
complete sizes are those of $`T_d`$, so $`g>0`$ and $`M=K-g`$.

## Preparing the exterior

For $`x\in O`$ let $`b_x`$ be its number of links. Call $`(x,i)`$ a full incidence if $`x`$
is full on $`P_i`$. Write $`h_i`$ for the number on part $`i`$ and $`h=\sum h_i`$. Counting
link capacity gives $`h_i\le a_i`$.

Before coloring $`G[O]`$ we may add some edges, preserving the degree bound and avoiding
$`T_d`$. By minimality the augmented graph admits a strong $`q`$-coloring. Restrict it to
$`G[O]`$. Palettes on exterior edges at two endpoints joined in the augmentation are
disjoint after restriction. This assertion concerns distinct edges. If the two vertices
were already adjacent, their palettes can intersect in the single color of their common
edge.

We give details of the choices because the single common edge also matters below. In a
graph of maximum degree at most $`d`$ avoiding $`T_d`$, fix an unsaturated vertex $`x`$. At
most a bounded number of nonneighbors $`y`$ can create a $`T_d`$ upon adding $`xy`$. To see
this, fix one witness copy $`T`$ for one such $`y`$. In the original graph every vertex of
$`T`$ has at most two neighbors outside it. For any other witness $`T'`$ at $`x`$, some
neighbor $`z`$ of $`x`$ in the original graph is a cycle neighbor in both copies, since
both use at least $`d-2`$ of its neighbors. Of the vertices of $`T'`$ in the part of $`x`$,
all but at most two belong to $`T`$, as all are joined to $`z`$. The new partner, if
outside $`T`$, therefore has at least $`r-3`$ neighbors in $`T`$ before addition. The first
copy has at most $`\pi r+2`$ boundary edges before insertion, since $`T_d`$ has $`\pi r`$
spare incidences and the absent join releases two more. Thus at most
$`\lfloor(\pi r+2)/(r-3)\rfloor`$ outside vertices can have this property. Inside $`T`$,
every nonneighbor of $`x`$ except the first partner has at least $`r-1`$ common neighbors
with $`x`$. But endpoints of a cycle join of $`T'`$ have at most two common neighbors in
the ambient graph, since the two required neighbor sets are disjoint and each endpoint has
at most one spare incidence. This proves the assertion.

Call a vertex of $`P`$ blocked by an exterior color if it is adjacent by a link to an
endpoint of an exterior edge of that color. We use the following choices only at $`A=3`$
and $`A=5`$.

* If $`a_i=1`$ and $`h_i=0`$, we can ensure that, for all except at most one exterior
  color, a positive proportion of $`P_i`$ stays unblocked, uniformly. Ignore the $`o(t)`$
  vertices missing joins. The rest have at most one link each. If unlinked vertices already
  have positive limiting proportion, there is nothing to do. Otherwise the linked vertices
  map to their unique exterior neighbors. If two neighbors each receive a positive limiting
  proportion, add an edge between them when necessary. Their link counts are linear, so
  their new degrees are below $`d-1`$. If they were already adjacent, except the color of
  their common edge. If there are not two such neighbors, discard the largest fiber. The
  others still have total size linear in $`t`$ and maximum size $`o(t)`$. Sort them by
  decreasing size. In each consecutive block of 32 choose a pair of exterior neighbors,
  adding the edge between them if needed. This is possible sequentially by the safety
  argument above, which bounds unsafe partners by at most 10 for large $`t`$. The sum of
  the smaller sizes in the chosen pairs is linear in $`t`$, since each such size dominates
  the average in the next block and the initial block has size $`o(t)`$. Each pair forces
  at least that many unblocked vertices unless its pre-existing edge has the color in
  question. With the smaller sizes as weights, at most one color accounts for more than
  half the total. Here and below pass to subsequences to fix limits of the two largest
  proportions.
* When $`A=3`$ and the positive parts form a vertex cover of the cycle, there are three
  parts of deficit one. If any has no full incidence use the preceding choice on one such
  part. Otherwise the three full incidences use at least two different outside vertices.
  Join two of these when necessary. In each of the corresponding parts all but $`o(t)`$
  vertices have just the link to that vertex.
* When $`A=5`$ with all deficits one, use the first choice on a part without a full
  incidence if there is one. No augmentation is needed in other cases.

## Pairing and counting colors

First match as many joins in mutually disjoint pairs of nonconflicting edges as possible.
Disjointness here and below means no edge is used twice. Write $`s`$ for their number of
pairs. Since the original joins conflict pairwise, $`s=O(t)`$. If $`g>0`$, then
$`s\ge t-o(t)`$. Indeed, at a missing join from $`P_i`$ to $`P_{i+1}`$, the two stars
directed toward $`P_{i-1}`$ and $`P_{i+2}`$ have $`t-o(t)`$ edges each. Discard spokes
whose far end sees the other center. Between the remaining stars each spoke conflicts with
only $`o(t)`$ others across the two stars, since the far parts are nonconsecutive. A
matching of nonconflicting spokes of size $`t-o(t)`$ follows even greedily.

Next take a maximum matching of links to unused joins with which they do not conflict.
Write $`U`$ for the number of unmatched links. A link from $`P_j`$ to $`x`$ can remain
unmatched only if $`x`$ is full on a part opposite $`P_j`$, meaning $`P_{j-2}`$ or
$`P_{j+2}`$. In fact, otherwise each opposite part has linearly many vertices avoiding both
endpoints of the link, uniformly by the finite choice of limits. This gives quadratically
many compatible joins and only $`O(t)`$ have been used.

All chords can be colored with $`o(t)`$ additional distinct colors, reserving those colors
from reuse on joins or links. To justify this, group chords by their unordered pair of
parts, allowing equal parts. Within one group each endpoint sees only $`o(t)`$ vertices in
those parts, but a few vertices may have large chord degrees. First put aside chords
incident with vertices missing joins. There are $`o(t)`$ of these chords by the incidence
bound, and we give them distinct colors. The remaining chord degrees are bounded, so the
conflict graph in each group has degree $`o(t)`$. In fact the remaining endpoints have
bounded nonjoin degree. Each chord forbids at most $`o(t^2)`$ colors via the exterior,
uniformly. Partition the chords of each group greedily into independent classes of size at
most $`m`$, choosing an integer $`m\to\infty`$ sufficiently slowly that the union of the
excluded colors in one class is still $`o(t^2)`$. A new class starts only when all earlier
ones are full or meet a conflict, so the number of classes is $`o(t)`$. Give each its own
allowed color.

Assign distinct colors to the join pairs, matched link-join pairs and unmatched links,
avoiding all chords and exterior conflicts. At the exterior endpoint of a link, every
conflicting exterior edge caused by that endpoint meets one of its $`k`$ exterior
neighbors, giving at most $`kd\le d^2`$ excluded colors. The interior endpoint accounts for
only $`o(t^2)`$ exclusions. A join excludes $`o(t^2)`$ exterior colors. Thus the choices
are possible greedily, since $`q=5t^2-O(t)`$ and there are only $`O(t)`$ choices. We will
sometimes modify the pairing or give fewer chords their own colors. The same estimates
apply.

Give the remaining joins lists excluding every color just used in $`P`$ or on a link, and
the exterior colors blocking either endpoint. If Hall's condition holds, this colors the
graph. Otherwise a nonempty set $`Y`$ of remaining joins has fewer than $`|Y|`$ available
colors in its union. Every list has $`5t^2-o(t^2)`$ colors, so $`|Y|=5t^2-o(t^2)`$. Let
$`E`$ count the colors not set aside that block an endpoint of every join of $`Y`$. Call
these the absent exterior colors. Such a color must block all but $`o(t)`$ vertices of each
of a vertex cover of the five parts, uniformly. Indeed, on consecutive parts the product of
the unblocked counts is at most $`M-|Y|+g`$, so parts with unblocked count larger than its
square root are independent. Each color thus blocks at least $`3t-o(t)`$ vertices. Counting
at the links gives

```math
 (3t-o(t))E\le\sum_{x\in O} b_x(d-b_x)
 \le 2At^2-\sum_{x\in O} b_x^2+o(t^2).
```

Consequently $`E=O(t)`$ and Hall failure improves the estimate to $`M-|Y|=O(t)`$.
If $`b`$ links received join partners and $`C`$ colors were reserved for chords, then
$`|Y|\le M-2s-b`$. The lists on $`Y`$ together contain $`q-s-b-U-C-E`$ colors. Hence

```math
 q < M-s+U+C+E. \qquad (1)
```

Here a matched link costs one color and removes one join. The same cancellation holds for
any chord paired with a join.

Pass to limits $`U/t\to u`$, $`E/t\to e`$. For each exterior vertex with a full incidence
let $`u_x`$ denote its limiting number of unmatched links divided by $`t`$. A vertex full
on two parts is full on consecutive parts, so only $`o(t)`$ of its links can be unmatched.
All other unmatched links are at vertices full on one part and have their other end
opposite it. Thus

```math
 u=\sum_x u_x\le A-h,\qquad
 0\le u_x\le1.
```

Each vertex with a full incidence has limiting $`b_x/t`$ at least $`1+u_x`$. Hence

```math
 3e +4u\le 3e+\sum_x(1+u_x)^2\le2A,\qquad
 e+u\ge A-1-\pi+\lim s/t. \qquad (2)
```

Here the sum is over the distinct exterior vertices with full incidences and we used (1)
with $`C=o(t)`$.

## The bounded deficits

Combining the two inequalities in (2) gives $`A\le3(1+\pi)-3\lim(s/t)-u`$. For $`A=\pi`$ we
return to the missing joins below. The other possibilities are 2 for even degree and 3 or 5
for odd degree.

When a part of deficit zero is present, it cannot belong to any of the blocking covers for
large $`t`$. Its total link count is $`o(t)`$. A part of deficit one can belong to the
covers of at most $`2t+o(t)`$ colors by counting blocked vertices there. If it has a full
incidence, the bound improves to $`t+o(t)`$ since all but $`o(t)`$ vertices have only their
link to the full vertex, which has at most $`t+o(t)`$ exterior edges. If we chose the
matching or edge on such a part without a full incidence, that part can occur for at most
one color.

**Five.** We have $`e\le2`$. With a zero deficit, both its neighbors must be in all covers.
If one is a unit part this suffices. If neither is a unit part, there can be only one more
positive part, necessarily of deficit one, and it too must be in every cover. With all
deficits one, either one part has been excluded except for one color, forcing its
neighbors, or all parts have full incidences and $`3e\le5`$.

By (2) this forces $`u=1`$, $`e=2`$ and equality in $`(1+u_x)^2\ge4u_x`$ at every full
vertex. Hence just one vertex $`x`$ is full, with $`b_x/t\to2`$. It is full on one part and
sends positive proportions of unmatched links to both opposite parts, as it cannot be full
on either. On each of the three parts it touches in positive proportion, at least a fixed
positive proportion of vertices have a link to $`x`$ and no missing join. These vertices
have at most $`a_i-1`$ other links and the exterior palette at $`x`$ has size $`o(t)`$.
Counting blocked vertices on just that subset, its part occurs in the covers of at most
$`2(a_i-1)t+o(t)`$ colors. The other parts contribute at most $`2a_i t+o(t)`$ each. Thus
$`3e\le 2(A-3)=4`$, impossible.

**Two or three.** At two there is no cover by positive parts. At three, if there is such a
cover it is the unique set of three unit parts. The augmentation ensures $`E\le1`$. Indeed
either the selected part cannot be used except for one color, or the two full vertices have
at most one common exterior color. Thus $`e=0`$ in either parity. We need
$`u\ge1+\lim s/t`$. If $`h=0`$, then $`u=0`$. Otherwise $`u\le\min(h,A-h)\le1`$. Hence
$`g=0`$ eventually, $`u=1`$, and there are no missing joins. If $`A-h=1`$, links on the
full incidences use all but $`o(t)`$ capacities outside a single residual unit on one part
$`P_j`$. Thus no one $`u_x`$ can equal one, since that would make $`x`$ full on the
residual opposite part too. This eliminates $`A=2`$.

For the remaining $`A=3`$, there are two possibilities.

1. $`h=1`$. The full vertex $`x`$ sends a total of $`t+o(t)`$ unmatched links to the two
   parts opposite its full part, in positive proportion to each. All three deficits are
   one.
2. $`h=2`$. The residual unit is on $`P_j`$. Two distinct outside vertices each send a
   positive proportion of unmatched links to $`P_j`$, and each is full on one of its two
   opposite parts. These two full parts may coincide.

In both cases every full incidence is actually complete for all sufficiently large members
of the sequence. Otherwise take a full vertex $`x`$ missing $`z`$ in its full part. It has
linearly many unmatched links into a part opposite that part. All but boundedly many of
their inside endpoints avoid $`z`$, by the bounded nonjoin degrees. The other part opposite
these links has linearly many vertices avoiding $`x`$. Indeed $`x`$ already has $`t+o(t)`$
neighbors on its full part and linearly many unmatched links to a third part, and its
degree is at most $`2t`$. Thus one can pair a positive proportion of those links with
distinct joins from $`z`$ to that part. More explicitly, choose a small linear number of
links, less than half the available vertices, and avoid the boundedly many extra neighbors
of each inside endpoint. To see why previous choices cannot invalidate this argument, first
make these pairs, then pair every link whose exterior vertex is not full on either opposite
part. The latter always have quadratically many choices. In case 1 at most $`t+o(t)`$ links
could be exceptional before this improvement, by the degree of $`x`$ after its full
incidence. In case 2 the same bound follows from the residual unit. This contradicts
maximal cardinality of the original link matching.

In case 1 let $`P_i`$ be the full part. It has $`r+1`$ vertices. All links except those
from $`x`$ to the two opposite parts are pairable with distinct joins as above. All chords
are within one of the two opposite parts, which are consecutive to each other, and can also
be paired with distinct joins in the two parts opposite their own part. There are
quadratically many choices for each chord. If $`b_x`$ is the link count then at most
$`b_x-n_i`$ links need a color of their own. Each absent exterior color must block almost
all of $`P_i`$, so it occurs at $`x`$ and $`E\le d-b_x`$. The total extra cost is at most
$`d-n_i=r`$.

In case 2 let $`P_j`$ be the residual part. Each full vertex has many compatible joins for
a link into its own full part, since it is not full on either part opposite its full part
(one of those would then form a pair of nonconsecutive full parts). Pair all these links
with distinct joins. Every remaining link and chord uses at least one residual incidence,
so we can charge one distinct color apiece to at most $`n_j=r+1`$ incidences. We still have
$`E\le1`$. In both cases the size identities give $`M=K-d`$, hence $`M+r+2=q`$ for odd
degree. This contradicts (1), applied to the indicated choice of pairs and colors. The Hall
counting argument applies to each choice because there are only $`O(t)`$ reserved colors.

## A star of missing joins

It remains to treat $`A=\pi`$. Only one part at most has a positive deficit. There can be
no absent exterior color, since outside that part there are $`o(t)`$ link incidences. There
are only $`o(t)`$ unmatched links. Indeed the only possible full incidence is on the unit
part, and only links to opposite parts from that vertex can be exceptional. Thus (1) forces
$`s\le t+o(t)`$.

Two missing joins with disjoint endpoints would give $`s\ge2t-o(t)`$ by the two-star
argument, since their four stars overlap in only boundedly many edges. The same holds for
two missing joins sharing an endpoint and directed toward opposite sides of its part, as
the two stars at the common endpoint then use different parts. Three pairwise intersecting
missing joins without a common endpoint would be a triangle, impossible between consecutive
parts of a five-cycle. Thus the missing joins are all from one vertex $`w\in P_0`$ to a set
$`D\subset P_1`$ of size $`g\ge1`$ after relabeling.

We choose join pairs anew, using spokes from $`w`$ to $`P_4`$ and from $`D`$ to $`P_2`$.
Any chord within one part can be paired with a fresh join between the two opposite parts,
since only $`o(t)`$ vertices there are excluded by its ends. Likewise pair every link with
no opposite full incidence. These choices always have quadratically many options, so are
made after the spoke pairs and any more constrained link pairs. A chord or link paired in
this way has zero net cost in (1). Write $`c`$ for the number of colors used separately for
all remaining chords and links. We need only

```math
 g+s-c\ge r+1-2\pi. \qquad (3)
```

In even degree only $`w`$ and $`D`$ have spare incidences. No chords can go between $`w`$
and $`D`$, as those would be joins. Thus $`c=0`$ and we can pair all $`r`$ spokes at $`w`$
against the $`r`$ spokes of any one member of $`D`$. This proves (3).

In odd degree write $`l`$ for the part with deficit one, so $`P_{l-2},P_{l+2}`$ have size
$`r+1`$ and all other parts size $`r`$. Only $`w,D`$ and $`P_l`$ have spare incidences.

* If $`l=0`$ or $`1`$, all chords are within parts and no link has a full incidence
  opposite it. Both far parts are saturated, so $`s\ge r`$ and $`c=0`$.
* If $`l=2`$, only the $`g`$ spare incidences of $`w`$ can require their own colors. Each
  spoke to $`P_4`$ can be paired with any spoke from $`D`$ to a vertex of $`P_2`$ not
  seeing $`w`$. There are at least $`g(r-g)`$ such latter spokes and $`r+1`$ former ones.
  Thus $`s\ge r-1`$ for large $`r`$, since $`g=o(r)`$, and $`c\le g`$.
* If $`l=4`$, only the $`g`$ spare incidences of $`D`$ can require their own colors. Any
  one vertex of $`D`$ sees at most one vertex of $`P_4`$, and $`P_2`$ is saturated. We have
  $`s\ge r-1`$ and $`c\le g`$.
* If $`l=3`$, both far parts are saturated and $`s\ge r`$. Charge up to $`g`$ colors to the
  spare incidences of $`w`$. The only other potentially costly edges are from $`D`$ to
  $`P_3`$ or to a vertex $`x`$ full on $`P_3`$. If $`x`$ exists and sees all of $`P_3`$, no
  chords reach $`P_3`$ and at most one of the colors charged to $`w`$ is needed, for
  $`wx`$. All other links from $`w`$ have no opposite full incidence, and $`w`$ has no
  other possible chord. Thus $`c\le g+1`$.

  Otherwise give all chords from $`D`$ to $`P_3`$ a single color. They are an induced
  matching since each endpoint uses its sole spare incidence. Their number is at most
  $`g=o(t)`$ and the number of forbidden exterior colors per chord is $`O(t)`$, so a common
  color exists. If $`x`$ exists and misses $`z\in P_3`$, pair every link from $`D`$ to
  $`x`$ with a distinct join from $`z`$ to $`P_4`$. Each such link has an inside endpoint
  with no other spare incidence. Here $`P_4`$ is saturated, so it has no neighbors in
  $`O`$. Thus all $`r`$ joins there are available and none was used in the spoke pairs.
  This gives $`c\le g+1`$ again.

These estimates imply (3) in every case. Hall's condition now holds, contrary to the
counterexample sequence. This proves the theorem.

## Fractional and multiple colorings

For a positive integer $`b`$, the $`b`$-fold strong index is the least palette size when
each edge receives $`b`$ distinct colors and conflicting edges receive disjoint sets. The
fractional strong index is the least total nonnegative weight on induced matchings that
covers each edge to weight at least one.

Both the fractional index and the $`b`$-fold index divided by $`b`$ lie between the strong
clique number and the strong chromatic index. Each induced matching meets a strong clique
at most once. Conversely, an ordinary coloring supplies unit weights on its color classes
and can be repeated with disjoint palettes.

It follows that for the same sufficiently large $`d`$, among finite simple graphs of
maximum degree at most $`d`$ excluding $`T_d`$, the fractional maximum is $`q`$ and the
$`b`$-fold maximum is $`bq`$ for every $`b\ge1`$. The degree threshold is independent of
$`b`$. The companion classification shows that the same graphs attain all these maxima.

If citing this result, please credit OpenAI Codex and Cinna Davis, <https://itsdavis.com/>
and the proof at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/SECOND.md>.
