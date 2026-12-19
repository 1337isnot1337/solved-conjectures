# The degree forced by planar separators and pairings

**Theorem.** Every path-pairable simple planar graph of even order
$`n`$ has maximum degree at least $`2n/5-O(1)`$.

This is a partial result on [Girão, Mészáros, Popielarz and Snyder,
Problem 16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p18/pdf/#page=13).
See the [upper bound](README.md) for definitions.

Suppose we have a sequence of such graphs with
$`n\to\infty`$ and maximum degree at most $`cn`$ for some fixed
$`c<1/2`$. We will show that $`c\ge2/5`$.
The proof first reduces the graphs to small pieces supported on at
most two hubs. Cuts will force almost every possible hub
incidence to exist and restrict the limiting graph of supports to five
vertices or the octahedron. A specific pairing will rule out the
octahedron. A second application of the separator argument in
Section 6 will give the constant error term.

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

## 2. Forcing nearly complete incidence

Path-pairability implies that every edge cut has size at least
the number of vertices on its smaller side. Indeed we can pair
every vertex there to a different vertex across the cut and then
complete the pairing.

Divide vertex and edge counts by $`N`$ from now on. For a hub
$`i`$, consider all retained pieces with $`i`$ in their support.
Let $`w_i`$ be their total vertex mass, $`a_i`$ their edge
mass to $`i`$ and $`b_i`$ their edge mass to other hubs.
Simplicity and the support size bound give

```math
a_i,b_i\le w_i,\qquad a_i\le c+o(1),\qquad
\sum_i b_i\le\sum_i a_i.
```

The last inequality holds because an edge counted at its own hub
in the right sum appears at most once in the left sum, at the
other hub of its piece, if any.

For $`w_i\le1/2`$, cut off $`i`$ together with all these
pieces. Both sides have at least $`w_iN`$ vertices, and the
retained boundary has mass $`b_i`$. Thus
$`w_i-b_i\le\epsilon_i`$, where $`\epsilon_i`$ is the mass
of discarded edges crossing this cut. Importantly,

```math
\sum_{i:\, w_i\le1/2}\epsilon_i=o(1).
```

Each vertex belongs to at most two of the sets cut off, so
each discarded edge contributes at most four times.

For $`w_i>1/2`$, cut off $`i`$ and include each of these
pieces independently with probability $`t=1/(2w_i)`$.
The expected number of vertices included is $`1+N/2`$ and
the variance is at most $`snN=o(n^2)`$ by the piece size
bound. The expected smaller side has mass $`1/2-o(1)`$.
The cut inequality in expectation gives

```math
(1-t)a_i+t b_i\ge 1/2-o(1),\qquad
b_i-a_i\ge w_i(1-2c)-o(1).
```

There are at most three such hubs since $`\sum_i w_i\le2`$.
Even one would give $`\sum_i(b_i-a_i)>0`$ for large $`n`$,
as the other cuts have total negative contribution at most
$`o(1)`$ in absolute value. Hence all hubs have $`w_i\le1/2`$
eventually. We conclude that

```math
0\le\sum_i(w_i-a_i)\le\sum_i(w_i-b_i)=o(1),
\qquad w_i\le c+o(1)
```

uniformly. Moreover, one-hub pieces have mass $`o(1)`$, since
they contribute their entire mass to $`\sum_i(w_i-b_i)`$.

## 3. A finite weighted planar graph

Split the hubs into two sides. Let $`I,J`$ be the masses of
supports wholly on the respective sides, with
$`C=1-I-J`$ the crossing mass. We can put all pieces with
internal support on their side, and choose either side independently
for every crossing piece. For each such choice, the edge boundary
is at most $`CN+o(n)`$, since each vertex in a crossing piece
has at most one edge to the opposite side.

Consequently, along any subsequence on which $`I,J,C`$ converge
with both internal limits positive, the limit of $`C`$ is at
least $`1/2`$. If either internal limit exceeds $`1/2`$,
put all crossing pieces on the other side. That side then has
limiting mass strictly larger than the limiting boundary bound.
Otherwise add crossing pieces one by one until the cut is balanced
up to $`o(n)`$ vertices, possible since each piece has
$`o(n)`$ vertices. This proves the assertion.

Put $`\eta=(1/2-c)/8`$. In particular, any set of hubs whose
weights sum to at most $`1/2-\eta`$ contains only $`o(1)`$ mass of supports. The opposite
internal mass is at least $`1/2+\eta`$, so a subsequence with
positive limiting internal mass would contradict the assertion.

To reduce to boundedly many hubs, group those of weight at most
$`\eta`$ greedily into sets of total weight at most $`2\eta`$,
ending each set when it first reaches $`\eta`$ or we run out.
There are boundedly many groups, since $`\sum w_i\le2`$,
and boundedly many ungrouped hubs. Any two groups together,
or any group together with one ungrouped hub, have weight at
most $`1/2-\eta`$ for all large $`n`$. Hence only $`o(1)`$
mass touches the grouped hubs.

Pass to a subsequence with a fixed number of ungrouped hubs,
label them and take limits of their pair masses. Keep the edges
of positive limiting mass $`m_{ij}`$. We have a simple planar
graph, since these edges are simultaneously present in all
sufficiently late support graphs. Its total mass is one since
one-hub pieces have negligible mass. Its weighted degrees, again denoted $`w_i`$,
are at least $`\eta`$ and at most $`c`$, with sum two.

For any edge $`ij`$, the cut separating its endpoints together
from the remaining hubs has positive internal masses on both sides.
Indeed the complementary one is at least $`1-2c`$. Thus

```math
w_i+w_j-2m_{ij}\ge 1/2.
```

## 4. Restricting the number of hubs

Write $`k`$ for the number of vertices of this weighted graph.
Since the degrees sum to two and each is less than $`1/2`$,
we have $`k\ge5`$. The case $`k=5`$ already implies
$`c\ge2/5`$, as required. Suppose $`k\ge6`$.

Summing the edge inequality at a vertex $`i`$ of ordinary
degree $`d`$ gives

```math
2w_i\le d(w_i-1/2)+\sum_{j\sim i}w_j < d w_i.
```

Thus the minimum degree is at least three. At a vertex of
degree three this inequality gives total weight at least
$`3/2`$ on it and its three neighbours. Its remaining
nonneighbours have total weight at most $`1/2`$, so they
are independent by the edge inequality. Each must then be
adjacent to all three neighbours of $`i`$. There are at least
two such nonneighbours, giving a forbidden $`K_{3,3}`$.
Thus the minimum degree is at least four.

Take a vertex of minimum weight $`w`$ and ordinary degree $`d`$.
Counting it, its neighbours and its $`k-1-d`$ nonneighbours gives

```math
2\ge (k+2)w+d(1/2-2w).
```

If $`k\ge7`$ and $`w\le1/4`$, the right side is at least
$`2+(k-6)w>2`$. If $`k\ge7`$ and $`w>1/4`$, then
$`k=7`$ and $`w\le2/7`$. Since $`d\le6`$ the right side
is at least $`3-3w>2`$. Thus $`k=6`$.

Planarity allows at most twelve edges, so every vertex has
degree four. The graph is the octahedron with three missing
pairs $`01,23,45`$. For vertex $`i`$ with nonneighbour $`j`$
the summed inequality reads
$`2w_i\le4(w_i-1/2)+2-w_i-w_j`$, or $`w_i\ge w_j`$.
By symmetry we have equality. Each individual edge inequality
must therefore be tight. Hence all four edges between any two
missing pairs have the same mass. Write $`p,q,r`$ for the masses
per edge between $`23,45`$, between $`01,45`$ and between
$`01,23`$, respectively. Relabel so that $`p\le q,r`$.
In particular $`4(p+q+r)=1`$ and $`p>0`$.

## 5. A pairing the octahedron cannot serve

A type $`ij`$ consists of the vertices in pieces with support
$`\{i,j\}`$. Prescribe the following pairs of types. The
amounts are numbers of pairs in units of $`N`$.

| Amount per entry | Pairs of types |
| --- | --- |
| $`p`$ | `02-14`, `03-25`, `04-13`, `05-24`, `12-35`, `15-34` |
| $`q-p`$ | `04-15`, `05-14` |
| $`r-p`$ | `02-13`, `03-12` |

Every type occurs with exactly its limiting mass. We can realize
all entries up to $`o(n)`$ errors by scaling all amounts down by
a common factor tending to one so that each type fits, rounding
down, and pairing remaining vertices arbitrarily.

In an edge-disjoint routing ignore those remaining pairs and
paths using discarded edges or vertices of pieces outside the
twelve types. This loses $`o(n)`$ paths, since the other pieces
contain $`o(n)`$ vertices and have $`o(n)`$ incident edges by
planarity and the support size bound. Each prescribed pair has
disjoint supports, so each surviving path visits at least two
hubs and uses at least four hub edges. There are $`N/2-o(n)`$
such paths and at most $`2N`$ hub edges. Thus only $`o(n)`$
of the paths can visit more than two hubs. Ignore these too.

Every remaining path starts by reaching a hub in its first
support, makes a transfer between two hubs through one piece,
then reaches its partner from a hub in the second support.
Each type $`ij`$ of mass $`m`$ contributes $`mN+o(n)`$
terminal segments, each using one hub edge. At most
$`2mN+o(n)`$ hub edges are available there. Hence at most
$`mN/2+o(n)`$ transfers can use the type. The sum of these
bounds equals $`N/2+o(n)`$, so every type reaches its bound
up to $`o(n)`$. A transfer uses one edge to each hub of its
type. Since at most $`mN+o(n)`$ edges lead to each of the
two hubs, at most $`mN/2+o(n)`$ terminal segments of this
type can attach to either specified hub.

Now count just these resources.

* Transfers on `02`, `13`, `04`, `05`, `14`, `15`, `25`, `35`.
* Terminal segments of type `02` attaching to hub 2, and of
  type `13` attaching to hub 3.

Every surviving path uses at least one counted resource. For
`02-14` and `04-13`, avoiding the counted terminal segment
forces transfer `04` and `14` respectively. For `02-13` the
only possible transfers are `03` and `12`, each requiring a
counted terminal segment. For the other entries every possible
transfer is counted, as recorded below.

| Pair | Possible transfers |
| --- | --- |
| `03-25` | `02`, `05`, `35` |
| `05-24` | `02`, `04`, `25` |
| `12-35` | `13`, `15`, `25` |
| `15-34` | `13`, `14`, `35` |
| `04-15` | `05`, `14` |
| `05-14` | `04`, `15` |
| `03-12` | `02`, `13` |

Their total availability in units of $`N`$ is at most

```math
(r+2q+p)+r+o(1)=1/2-p+o(1).
```

This is strictly below the required $`1/2-o(1)`$, a
contradiction. Thus only five hubs are possible, proving the
asymptotic lower bound.

## 6. A bounded number of exceptional vertices

We strengthen the error term. For every fixed $`c<1/2`$ and all
sufficiently large orders, any graph under consideration with
$`\Delta\le cn`$ has five vertices such that all but $`O_c(1)`$
of the other vertices have exactly two neighbours among the five.

Otherwise take a sequence where the minimum number of exceptions
over all choices of five tends to infinity. Apply Sections 1–5 and
pass to the subsequence there. Call the five surviving hubs the
core. A noncore vertex is good if it has exactly two neighbours in
the core, and bad otherwise. Let $`b`$ count the bad vertices, so
$`b\to\infty`$. We have $`b=o(n)`$. Indeed almost all vertices
belong to pieces supported on two of the five, by Section 3,
and Section 2 gives only $`o(n)`$ missing incidences on these
pieces. In particular each edge of the limiting support graph
occurs as the core neighbourhood of linearly many good vertices.

**Isolating the part to separate a second time.** In a plane
embedding, retain for the moment just the five core vertices,
the good vertices and the edges between them. This plane graph
$`F`$ is connected and has minimum degree at least two. In fact
the limiting support graph on five vertices has minimum degree
at least three by the summed edge inequality of Section 4,
which holds also for five vertices. It is connected.

If there are $`g`$ good vertices then $`F`$ has $`g+5`$
vertices and $`2g`$ edges. Every face has length at least four,
and every face of length four is a cycle with two core vertices
and two good vertices sharing that pair of neighbours. This uses
simplicity, bipartiteness and the absence of leaves. The sum
over faces of length minus four is twelve by Euler's formula.
Thus the faces of length greater than four have bounded total
boundary length.

Link the two good vertices of each four-sided face. The graph of
links has maximum degree two, as a good vertex has degree two
in $`F`$. Each component is a chain of vertices with a common
core neighbourhood. A cycle of links, including a possible double
edge, would exhaust the cyclic order at both core neighbours,
since consecutive links there use consecutive edges. This would
give a component of $`F`$ containing just two core vertices,
which is impossible. There are only boundedly many chains,
including isolated vertices, since every end touches a face
of length greater than four.

Call a link clean if the corresponding face contains no bad
vertex in its interior. At most $`b`$ links are unclean.
For each chain with at least two clean links, take the block
of good vertices strictly between the first and last clean
links, including the vertices immediately on the inner side
of these links. Include in this block all bad vertices in the
faces between consecutive vertices of the block. Leave chains
with fewer than two clean links out of the blocks. Let $`U`$
consist of all noncore vertices outside the blocks.
Then $`|U|=O(b+1)`$. Indeed, the discarded parts at the ends
of each chain have at most a constant plus the number of unclean
links there in good vertices. The same bound holds for a whole
chain with fewer than two clean links.

Each block has core neighbours only in its defining pair.
To separate all blocks from the other noncore vertices costs
only $`O(1)`$ edges. Any such edge must pass through one of
the clean end faces. There is at most one edge between its two
good vertices, and no other noncore vertex in its interior.
This accounts also for any edge between two blocks. These
statements follow because edges outside $`F`$ must stay in
faces of $`F`$ except for their endpoints.

**Working on the scale of the exceptions.** We will keep the
blocks intact and reduce just $`U`$ to small pieces. If
$`|U|=o(b)`$, discard it and its incident edges, which are
$`o(b)`$ in number by planarity on the core together with
$`U`$ and the preceding separation. Otherwise take a subsequence
where $`|U|`$ is comparable to $`b`$.

In this latter case repeat the degree choice and separator
procedure of Section 1 on the graph induced by $`U`$, with
$`|U|`$ in place of $`n`$, taking the maximum of the new
$`\delta`$ and $`1/|U|`$ so isolated vertices cause no
difficulty. Add its selected hubs to the five core vertices.
There are $`o(b)`$ additional hubs. Delete all hub-to-hub edges
and the separator edges, a total of $`o(b)`$. In applying the
support count to pieces of $`U`$ use **all** hubs, including
the core. The same bipartite planar estimate gives $`O(r+5)`$
pieces touching at least three hubs, where $`r`$ is the new
number of selected hubs in $`U`$. These pieces have $`o(b)`$
vertices and incident edges in total, so discard them.
We retain pieces with zero, one or two neighbours among the hubs.

Thus in both cases, after at most $`o(b)`$ edge deletions we
have blocks and pieces with supports of size at most two, besides
the hubs and $`o(b)`$ discarded vertices. In the first case
delete any edges within the core as well. Include the bounded
cost of separating the blocks in the edge deletions.

**Five cuts.** For each core vertex $`i`$, put it and all
additional hubs on one side. Add to that side every block or
piece touching any of these hubs, and every piece of empty
support. All other vertices go on the other side. This is the
smaller side for all large $`n`$. The good vertices of its
blocks are neighbours of $`i`$, so its size is at most
$`cn+O(b+1)=cn+o(n)`$.

In the retained graph each included nonhub vertex contributes
at most one crossing edge. A block or piece meeting the chosen
hubs has at most one hub outside the chosen set, and no excluded
block or piece has a neighbour in the chosen set. Moreover, an
included vertex with no edge to the opposite side contributes
zero. There can be only $`o(b)`$ such vertices per cut, since
restoring the deleted edges must bring the cut size up to at
least the number of vertices on the smaller side.

Every bad vertex in a block or retained piece contributes zero
to at least one of these five cuts while on its smaller side.
If its support meets an additional hub, choose the possible
other core neighbour of the piece as $`i`$, or any $`i`$ if
there is none. The same conclusion holds for empty support.
If the support lies in the core and is nonempty, the bad vertex
has at most one core neighbour. Choose that neighbour, if
present, and otherwise any member of the support.
Thus the five cuts account for all but $`o(b)`$ bad vertices,
including the allowance for discarded vertices and additional
hubs. This gives $`b=o(b)`$, a contradiction.

Finally take $`c=9/20`$. If $`\Delta\le cn`$, the five
core degrees sum to at least $`2(n-5-O(1))`$. If
$`\Delta>cn`$, it already exceeds $`2n/5`$. This proves
the stated additive bound in all cases.
