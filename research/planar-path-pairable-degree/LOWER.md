# The degree forced by planar separators and pairings

**Theorem.** Every path-pairable simple planar graph of even order
$`n`$ has maximum degree at least $`(1/3-o(1))n`$.

This is a partial result on [Girão, Mészáros, Popielarz and Snyder,
Problem 16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p18/pdf/#page=13).
See the [upper bound](README.md) for definitions.

Suppose to the contrary that we have a sequence of such graphs with
$`n\to\infty`$ and maximum degree at most $`cn`$ for some fixed
$`c<1/3`$. We count vertices and edges in units of $`n`$.
The proof first reduces the graphs to small pieces supported on at
most two hubs. A pairing between pieces will force almost every
possible hub incidence to exist. Cuts will then give incompatible
constraints on a planar graph of bounded size.

## 1. Reduction to supports

Let $`d_1\ge d_2\ge\cdots`$ be the degrees. Choose an integer
$`n^{1/5}\le r\le n^{2/5}`$ minimizing $`r d_{r+1}`$ there and
let $`\delta=d_{r+1}/n`$. Thus $`r\delta=o(1)`$, since
$`\sum_i d_i<6n`$ and the sum of $`1/i`$ on this interval
tends to infinity. The graph is connected by path-pairability.
Set $`s=\sqrt{\delta/r}`$, so $`rs,\delta/s=o(1)`$ and
$`sn\to\infty`$. Call the first $`r`$ vertices hubs.

Delete the $`O(r)`$ hub-to-hub edges. In the subgraph induced by
nonhubs, delete $`o(n)`$ edges so that the remaining components,
called pieces, have at most $`sn`$ vertices each. Indeed, apply
[Theorem 1 of Joret, Lochet and Seweryn](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p12/pdf/#page=2)
with uniform weights and excluded minor $`K_5`$ to each component
of size $`b>sn`$, recursively. It costs
$`O(\sqrt{b\delta n})`$ edges to leave components of size at
most $`b/2`$, since the graph is planar, with $`O(b)`$ edges
and maximum degree at most $`\min(b,\delta n)`$.
For $`2^j sn<b\le 2^{j+1}sn`$ the components processed are
disjoint. Summing the cost per vertex over $`j\ge0`$ gives
$`O(\sqrt{\delta/s})=o(1)`$.

The support of a piece is the set of adjacent hubs. At most
$`2r`$ pieces have support size at least three. Contract each
such piece to one vertex and use the simple bipartite planar
edge bound on the incidences with the hubs. These pieces together
have $`O(rsn)=o(n)`$ vertices. The number of hub edges to
the original vertices of these pieces is also $`o(n)`$ by
the same bipartite bound without contraction.

Pieces with empty support together have $`o(n)`$ vertices.
Indeed, order the vertices with each piece consecutive, then pair
positions $`n/2`$ apart. Every path with an endpoint in such a
piece uses a deleted edge. There are only $`o(n)`$ such paths.

Retain just nonempty supports of size at most two and their pieces.
The discarded edges, including all edges incident to discarded
pieces, number $`o(n)`$ by the preceding bounds and planarity.
The retained pieces contain $`N=(1-o(1))n`$ vertices. There are
$`O(r)`$ distinct supports. In fact, the graph whose edges are the
distinct two-element supports is planar, by keeping a single path
between the two hubs through one representative piece per support.

## 2. Adversarial pairings

Give each support the mass of its pieces, divided by $`N`$,
so the total is one. Write $`w_i`$ for the total mass touching
hub $`i`$ and $`z_T`$ for the mass of two-element supports inside
a triple $`T`$ of hubs. Let $`a_i`$ be the number of retained
edges incident to $`i`$, divided by $`N`$. Simplicity gives

```math
a_i\le\min(w_i,c+o(1)),\qquad
D=2-\sum_i a_i=L+\sum_i(w_i-a_i),
```

where $`L`$ is the total mass of one-element supports.

We need a pairing lemma. For a fixed set $`X`$ of hubs to
ignore, there is a pairing with the following properties.

* All but $`o(n)`$ pairs join different retained pieces.
* The proportion of pairs whose two supports intersect outside
  $`X`$ is at most $`\rho_X+o(1)`$, where

```math
\rho_X=\max\left(\{0\}\cup
\{2w_i-1:i\notin X\}\cup
\{2z_T-1:T\cap X=\varnothing\}\right).
```

**Proof of the lemma.** Remove $`X`$ from all supports,
retaining even the resulting empty sets. This keeps the relevant
$`w_i,z_T`$ unchanged. Let $`F,G`$ be cross-intersecting families
of resulting supports, so every member of one meets every member
of the other. We show that the sum of their masses is at most
$`1+\rho_X`$. If they have no common member this holds at once.

Suppose one family, say $`F`$, is intersecting. It is a star
or a triangle, since all its sets have size at most two.

* If it contains a singleton or at least three distinct edges
  through its centre $`i`$, then both families lie in that star.
  Their total is at most $`2w_i`$. If it is a triangle, both
  families are in the triangle and their total is at most $`2z_T`$.
* If it consists just of the edge $`ij`$, the total is at most
  $`w_i+w_j`$ since the other family must touch that edge.
* If it consists of $`ij,ik`$, all members of the other family
  contain $`i`$ or equal $`jk`$. The total is at most
  $`w_i+z_{\{i,j,k\}}`$.

Finally suppose neither family is intersecting. Neither can contain
a singleton since it would force the other into one star. A common
member $`ij`$ forces every edge in both families to touch
$`i`$ or $`j`$. A disjoint pair in $`F`$ must have form
$`ik,jl`$ with four distinct vertices. Then
$`G\subseteq\{ij,il,jk\}`$ and it contains $`il,jk`$.
Consequently $`F\subseteq\{ij,ik,jl\}`$. The total is at most
$`w_i+w_j`$. This proves the mass bound.

For each original support split its vertices as evenly as possible
into two classes, setting aside one if necessary. Use a bipartite
matching between the two sides of this partition, allowing edges
when the reduced supports are disjoint. A set on the left and the
complement of its neighbourhood on the right have cross-intersecting
supports. Since a family of mass $`u`$ has at most $`uN/2`$
vertices on either side, the deficiency form of Hall's theorem
leaves at most $`\rho_X N/2+O(r)`$ unmatched on each side.
Pair the leftovers arbitrarily.

Permute vertex labels uniformly within each original support to
avoid pairings within one piece. For a support with $`b\ge2`$
vertices, each of at most $`b/2`$ pairs internal to this support
has probability at most $`sn/(b-1)`$ of being inside one piece.
Hence some permutation makes at most $`O(rsn)=o(n)`$ such
pairs in all. This proves the lemma.

## 3. The incidence budget

For the pairing from the lemma fix edge-disjoint paths and ignore
the $`o(n)`$ paths using discarded edges or failing to join two
distinct retained pieces. Every other path visits a hub. Say a
path is direct if it visits just one hub. Such a path uses two
hub edges and its supports intersect at that hub. Each remaining
path uses at least four hub edges. Thus if the fraction of direct
paths among all pairs is $`p`$, we have

```math
2-D=\sum_i a_i\ge 2-p-o(1),\qquad
p\le\sum_{i\in X}a_i+\rho_X+o(1).
```

The second inequality uses two edges per direct path at an
ignored hub. In particular $`D\le\rho_\varnothing+o(1)`$.

We claim that $`D=o(1)`$. Otherwise pass to a subsequence with
$`D`$ bounded away from zero. A triple cannot attain
$`\rho_\varnothing`$, since it would give

```math
2z_T-3c-o(1)\le \sum_{i\in T}(w_i-a_i)\le D
\le 2z_T-1+o(1),
```

contradicting $`3c<1`$. So a hub $`v`$ of maximum weight
$`w`$ attains it. From $`w-c-o(1)\le D\le2w-1+o(1)`$
we get $`w\ge1-c-o(1)`$.

Now use the lemma again, ignoring $`v`$. All triples avoiding
$`v`$ have weight at most $`1-w<1/2`$. With $`w'`$ the
second largest weight this yields

```math
D\le c+\max(0,2w'-1)+o(1).
```

If $`w'\le1/2`$, then $`1-2c-o(1)\le w-c\le c+o(1)`$.
Otherwise $`w+w'-2c-o(1)\le D`$ gives
$`w-w'\le3c-1+o(1)`$. Both are impossible.

It follows that $`L=o(1)`$ and $`w_i\le c+o(1)`$ uniformly.

## 4. Cuts and the planar graph of supports

Split the hubs into two sides. Let $`I,J`$ be the masses of
supports wholly on the respective sides, with
$`C=1-I-J`$ the crossing mass. We can put all pieces with
internal support on their side, and choose either side independently
for every crossing piece. For each such choice, the edge boundary
is at most $`CN+o(n)`$, since each vertex in a crossing piece
has at most one edge to the opposite side. Path-pairability implies
that the boundary size is at least the size of the smaller side.
Indeed we can pair every vertex there to a distinct vertex across
the cut and complete the pairing.

Consequently, along any subsequence on which $`I,J,C`$ converge
with both internal limits positive, the limit of $`C`$ is at
least $`1/2`$. If either internal limit exceeds $`1/2`$,
put all crossing pieces on the other side. That side then has
limiting mass strictly larger than the limiting boundary bound.
Otherwise add crossing pieces one by one until the cut is balanced
up to $`o(n)`$ vertices, possible since each piece has
$`o(n)`$ vertices. This proves the assertion.

In particular, any set of hubs whose weights sum to at most
$`0.45`$ contains only $`o(1)`$ mass of supports. The opposite
internal mass is at least $`0.55`$, so a subsequence with
positive limiting internal mass would contradict the assertion.

To reduce to boundedly many hubs, group those of weight at most
$`0.01`$ greedily into sets of total weight at most $`0.02`$,
ending each set when it first reaches $`0.01`$ or we run out.
There are boundedly many groups, since $`\sum w_i\le2`$,
and boundedly many ungrouped hubs. Any two groups together,
or any group together with one ungrouped hub, have weight at
most $`0.45`$ for all large $`n`$. Hence only $`o(1)`$
mass touches the grouped hubs.

Pass to a subsequence with a fixed number of ungrouped hubs,
label them and take limits of their pair masses. Keep the edges
of positive limiting mass $`m_{ij}`$. We have a simple planar
graph, since these edges are simultaneously present in all
sufficiently late support graphs. Its total mass is one since
$`L=o(1)`$. Its weighted degrees, again denoted $`w_i`$,
are positive and at most $`c`$, with sum two.

For any edge $`ij`$, the cut separating its endpoints together
from the remaining hubs has positive internal masses on both sides.
Indeed the complementary one is at least $`1-2c`$. Thus

```math
w_i+w_j-2m_{ij}\ge 1/2.
```

In particular $`w_i>1/2-c>1/6`$, so there are fewer than
twelve vertices. If $`i`$ has ordinary degree $`k_i\le4`$,
summing this inequality gives

```math
2w_i\le k_i(w_i+c-1/2)\le4(w_i+c-1/2),
\qquad w_i\ge1-2c>c.
```

Thus the minimum degree is at least five. A simple planar graph
of minimum degree at least five has at least twelve vertices by
Euler's inequality, a contradiction.
