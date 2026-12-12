# The degree forced by planar separators and pairings

**Theorem.** Every path-pairable simple planar graph of even order
$`n`$ has maximum degree at least $`(2/5-o(1))n`$.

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
octahedron.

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
lower bound.
