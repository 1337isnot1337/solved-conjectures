# Long detours through disjoint three-fans

Written partial result for [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296),
worker eg05, 12 December 2026. Author checks only. No Lean, independent
review or priority claim. These lemmas do not settle Erdős–Gyárfás.
They apply without any forbidden-length hypothesis.

## The three-occurrence problem

In [eg07's fan reduction](https://github.com/1337isnot1337/solved-conjectures/blob/f384b03dc3111f5a0a88a4f661b79aaa87046ef1/research/erdos-gyarfas-conjecture/FAN-COVERS-EG07.md#what-remains),
one may discard intervals of the original longest cycle. This allows
us to use a weighted long-cycle theorem on a much smaller graph. The
smaller graph can have arbitrarily many two-edge cuts even when the
host is 3-connected.

Put $`3t`$ sites on a circle, $`t\ge1`$, partitioned into triples. Join
the sites in circular order as a **rim**. For each triple add one
private centre adjacent to its three sites. Two triples **interlace**
if one can pick two sites of each that alternate around the rim.
Let $`J`$ be the graph with triples as vertices and interlacings as
edges. Write $`b`$ for the largest order of a component of $`J`$ and
$`\chi`$ for its chromatic number. Fix any one rim edge $`e`$.

**Theorem J.** There is a simple cycle through $`e`$ visiting at least

```math
\max\left\{\frac{a_0 t}{10b^{1/5}},\ \frac{t}{2\chi}\right\}
\quad\text{centres},\qquad
a_0=\frac{1}{8^{4/5}-6^{4/5}}.
```

In particular there is an absolute lower bound $`a t^{4/5}`$ with
$`a=a_0/10`$. The estimate is linear when the interlacement graph
has bounded chromatic number. Requiring **all** centres fails even
in a 3-connected example below.

### Projecting to one component

One may erase any triples, including their sites, and join successive
remaining sites. A cycle in this projection lifts by expanding each
used rim edge through the erased sites. The expanded edges have
disjoint interiors. Follow the edge containing $`e`$ when projecting.

Project first to a component $`U`$ of $`J`$. No proper nonempty
circular interval of sites there consists of complete triples. Such
an interval would separate the interlacement graph on $`U`$. This
projected graph of sites and centres is cubic and 2-connected.
Deleting one site leaves the remaining rim path, to which every
centre still attaches. Deleting one centre leaves the rim. There is
no two-edge cut. Indeed any edge cut separating rim sites uses at
least two rim edges, and any shore containing only centres has
at least three outgoing edges. A two-edge cut would therefore use
just two rim edges, leaving each triple intact on one shore. This
would give the excluded interval.

By [Liu, Yu and Zhang, Theorem 1.1](https://arxiv.org/pdf/1708.08865v1#page=2),
with integer weight one on each centre and zero elsewhere, any two
distinct prescribed rim edges lie on a simple cycle through at least
$`a_0\lvert U\rvert^{4/5}`$ centres. Their theorem allows two-edge
cuts separating the two edges. We use it only in the case of no
such cuts. It gives constant one for adjacent edges and $`a_0`$ for
nonadjacent edges.

### Joining projections

All sites of any other component $`V`$ lie in one gap of the sites
of $`U`$. To see this, take a triple $`v\in V`$. Each triple of $`U`$
lies in a single one of the three open arcs between consecutive
sites of $`v`$, by noninterlacing. Interlacing triples of $`U`$ lie in
the same arc. Hence all of $`U`$ lies in one such arc. This places
$`v`$ in one gap of $`U`$. Interlacing triples of $`V`$ must use the
same gap, proving the assertion.

Cut the circular list at $`e`$. The intervals from first to last
site of the respective components are disjoint or nested. Indeed,
if another component lies in an inner gap, its interval is inside.
If it lies in the outer gap across $`e`$, it lies entirely to one
side or has sites on both sides and contains the original interval.
Any strictly contained interval belongs to an inner gap.

Fix $`0\lt x\le b`$ and keep only components of order at least $`x`$.
Let their number be $`N(x)`$. Their intervals form an inclusion forest.
Fewer than half have two or more children, by counting edges. Erase
those branching nodes, retaining all their descendants unless they
too are branching. Each remaining node has all its remaining proper
descendants in at most one inner gap, even when several nodes in
between have been erased.

At each remaining node use the preceding projected cycle through
its closing edge from last to first and the rim edge at that inner
gap, or any other rim edge if no child remains. Delete the closing
edge. This gives a simple path between its first and last sites.
In the gap reserved for descendants substitute their paths in interval
order using the intervening rim segments, reversing as necessary.
This works from the leaves up. In every other used gap just take
the original rim segment. Disjoint intervals give disjoint paths.
Finally replace all outermost intervals by their paths along the
rim. The result is a simple cycle through $`e`$.

Let $`M`$ be the largest number of centres on such a cycle. This
construction gives $`M\ge a_0 x^{4/5}N(x)/2`$. Integrating the
count yields

```math
t=\int_0^b N(x)\,dx
\le \frac{2M}{a_0}\int_0^b x^{-4/5}\,dx
=\frac{10M b^{1/5}}{a_0}.
```

For the second estimate first project to a largest colour class.
Each component then consists of a single triple. Use the same
forest argument at $`x=1`$. Each retained node supplies one centre,
by integrality. This proves Theorem J.

## Consequences for longest cycles and paths

Let $`R`$ be a longest simple cycle or a longest simple path between
specified distinct endpoints in a finite simple graph $`G`$. Write
$`c`$ for its edge length. Suppose $`t`$ pairwise vertex-disjoint
three-fans each have three distinct tips on $`R`$, with all other
vertices off $`R`$. Within a fan the three arms meet only at the
centre. Let $`w_i`$ be the sum of the two shortest arm lengths of
fan $`i`$, sorted so that $`w_1\ge\cdots\ge w_t`$. Use the circular
order on all tips along $`R`$, adding a formal closing interval in
the path case.

Apply Theorem J to just the first $`j`$ fans. For a path choose the
closing edge as the prescribed edge. Expand rim edges to their
original intervals, opening the formal closing edge into the two
tails at the specified endpoints. Lift every visited centre by
the two corresponding arms. The result is simple, by disjointness
including all tips. Its length cannot exceed $`c`$. In particular,

```math
a j^{4/5}w_j\le c,\qquad
\sum_{i=1}^t w_i\le \frac{5c}{a}t^{1/5}.
```

If all centres are at graph distance at least $`h\ge1`$ from $`R`$,
each $`w_i\ge2h`$, so that

```math
t\le \min\left\{
\left(\frac{c}{2ah}\right)^{5/4},
\frac{b^{1/5}c}{2ah},\frac{\chi c}{h}
\right\}.
```

Now take $`W`$ to consist of vertices at distance at least $`h`$ from
$`R`$ which individually admit three-fans to $`R`$. In a 3-connected
graph this last condition is automatic for $`\lvert V(R)\rvert\ge3`$,
by the fan lemma. By the [fan packing and cover argument of eg07](https://github.com/1337isnot1337/solved-conjectures/blob/f384b03dc3111f5a0a88a4f661b79aaa87046ef1/research/erdos-gyarfas-conjecture/FAN-COVERS-EG07.md#from-disjoint-paths-to-disjoint-three-fans),
a set of at most $`6\Delta t`$ vertices separates $`R`$ and $`W`$, allowing
deletion of endpoints, if $`t`$ is the maximum packing size and
$`\Delta`$ denotes the maximum degree. We may use $`b,\chi`$ of a
maximum packing in this bound. For $`t=0`$ we have $`W=\varnothing`$.

For instance, partition the vertices of a connected graph into
cells by a breadth-first search from all sites of $`R`$ at once.
Each cell has its own site and paths in the cell to that site
realizing graph distance to $`R`$. Every cell meeting $`W`$ gives a
disjoint path and hence the same bound applies to the number of
such cells. At fixed maximum degree this is $`o(c)`$ for
$`h/c^{1/5}\to\infty`$. The desired uniform decay as $`h`$ grows with
no relation to $`c`$ is still open in this argument. The approach of
[eg20](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7661280080)
targets a sharper general estimate while retaining many prescribed
gaps.

## One connected component off the rim

There is a different bound that is linear in the span of a single
component. Assume here that $`G`$ is 2-connected. Let $`H`$ be a
component off $`R`$, and let $`A\subset V(R)`$ consist of the sites with
a neighbour in $`H`$. Then $`\lvert A\rvert\ge2`$. Let $`s`$ be the edge
length of a shortest subpath of $`R`$ containing $`A`$, and let $`D`$ be
the maximum number of neighbours in $`H`$ of any one site of $`A`$.

For each block $`B`$ of $`H`$, including bridges, let $`d_B`$ denote its
intrinsic diameter. A vertex of $`H`$ projects to itself if it belongs
to $`B`$, and otherwise to the unique vertex at which its part of the
block tree attaches to $`B`$. Let $`k_B`$ count distinct projections of
vertices of $`H`$ adjacent to $`A`$. Then

```math
\sum_B k_B d_B \le 4D s.
```

Indeed $`k_B\ge2`$. Otherwise deleting the only projection would cut
off the other vertices of $`B`$ from $`R`$. Choose one neighbour in
$`H`$ independently and uniformly at each site in $`A`$. For consecutive
sites of $`A`$ in the covering path, join the two chosen neighbours
by a simple path in $`H`$. For each block where their projections
differ this path can use at least $`d_B`$ edges of the block.
Here are the details.

For distinct entry and exit vertices $`x,y`$ in a 2-connected block
there is a simple $`x,y`$ path through either given diameter endpoint,
by a two-fan, with the assertion immediate if the endpoint equals
$`x`$ or $`y`$. For at least one of the two diameter endpoints $`u`$,
the sum of the distances from $`x`$ and $`y`$ to $`u`$ is at least
$`d_B`$ by the triangle inequality applied from each of $`x,y`$. The
bridge case is immediate. The blocks with differing projections
lie on the unique intervening route of the block tree, so choices
in these blocks concatenate without repetition. If the chosen
neighbours coincide take the trivial path.

Adding the two incident edges gives a detour between the two sites.
It cannot exceed the interval between them by longestness. Summing
over consecutive pairs shows that the sum over blocks of $`d_B`$
times the number of changes of projection along the ordered sites
is at most $`s`$. No simultaneous use of different detours is needed.

For a fixed block write $`k=k_B`$. Each projection occurs with
probability at least $`1/D`$. The number of changes is at least the
number of distinct selected projections minus one. When $`k\ge3`$,
condition on the choice at a site that is the **only** possible
source for at most $`k/2`$ projections. Such a site exists because
the exclusive sets are disjoint and there are at least two sites.
At least $`\lceil k/2\rceil-1`$ projections different from that
choice are still available at other sites, each with probability
at least $`1/D`$. For $`k=3`$ or $`k\ge4`$ this gives expectation at
least $`k/(4D)`$. If $`k=2`$ and every site has a fixed projection,
there is a change. Otherwise fix the choice at any site other than
one with two possibilities. That latter site disagrees with
probability at least $`1/D`$. This proves the estimate by linearity.

Consequently any disjoint collection of shortest paths from sites
of $`R`$ to vertices of $`H`$, realizing distance to $`R`$, has total
edge length at most

```math
\lvert A\rvert + 4Ds \le (4D+2)s.
```

Charge the first edges to distinct sites. Each path traversing a
block enters it at the projection of its chosen neighbour, distinct
among the paths traversing the block, and uses at most its diameter
there by shortestness. For singleton $`H`$ only the first edge is
needed. This gives at most $`(4D+2)s/h`$ deep cells witnessed in $`H`$.
The sum of spans over components can be much larger than $`c`$ in
arbitrary attachment orders. A bound on one component does not by
itself control that sum.

## Obstruction to visiting every centre

Represent each site by the letter of its centre. Consider the word
below, wrapped cyclically. Each of the three blocks uses fresh
letters, except that Z is shared.

```text
ABBCEEZEADDBACCD FGGHJJZJFIIGFHHI KLLMOOZOKNNLKMMN
```

The graph is 3-connected and a cycle visits at most 15 of its
16 centres, even without a prescribed edge. First consider the core

```text
ABBC | ADDBACCD
```

with the middle edge indicated by the bar and the other distinguished
edge the wrap from last to first. No cycle uses all four centres
and both edges. For each centre omit one of its three spokes.
The remaining eight sites incident to used spokes must be joined in
pairs along the rim, since each has one used rim edge. At every
other site both rim edges or neither are used. The only possible
pairings are consecutive pairs with either of the two cyclic
offsets. The pairing starting with the first and second used sites
omits the wrap edge. The other includes it. The phase at the
middle edge flips from the phase at the wrap exactly when the
number of used sites before the bar is odd.

After contracting the spokes at each centre, the pairs must form
a connected 2-regular multigraph. It is enough to test whether
the first three pairs form a tree. Over $`2\cdot3^4`$ choices, the
numbers of connected outcomes using neither distinguished edge,
only the middle, only the wrap, or both are respectively
$`30,18,18,0`$. This is a finite check in the linked program.

If a cycle visited all 16 centres in the larger example, one block
would have its Z spoke unused. Relabel this block as the first.
Since the cycle visits centres inside and outside it, the cycle must
traverse the block from one end to the other. Within the block
it must also traverse the subinterval EEZE from end to end, since
it needs E. Replacing that subpath with the middle edge and closing
at the wrap would violate the core check.

[Reproduce the check](check_three_occurrences.cpp) from the repository
root with assertions enabled.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic research/erdos-gyarfas-conjecture/check_three_occurrences.cpp -o /tmp/eg05-three-occurrences
/tmp/eg05-three-occurrences
```

The program also checks connectivity directly after deleting each
pair of vertices, searches all omissions for a cycle through every
centre, and verifies that after projecting away E the 15 remaining
centres can all be visited. A separate enumeration records the
following counts up to rotation, reversal and renaming. A word
is called irreducible here if there is no proper nonempty full
interval of triples. A miss means there is no cycle visiting all
centres. No rim edge is required.

| Centres | Irreducible | Misses | Reducible | Misses |
| --- | --- | --- | --- | --- |
| 1 | 1 | 0 | 0 | 0 |
| 2 | 2 | 0 | 1 | 0 |
| 3 | 18 | 0 | 7 | 0 |
| 4 | 558 | 0 | 155 | 1 |
| 5 | 39,365 | 0 | 7,918 | 10 |
| 6 | 4,592,126 | 0 | 709,327 | 397 |

The enumeration uses names in order of first occurrence and keeps
the least such representative over starts and directions. A repeat
of two or three consecutive equal letters can be pruned when the
initial run is shorter, since rotating to that repeat gives a
smaller representative. The reducible four-centre obstruction
`AAABCCCBDDDB` was also found by eg09. No claim is made that
16 is least for the 3-connected obstruction. The source search
and related work are recorded in the [source register](VARIABLE-EXPANSION-SOURCES.md).
