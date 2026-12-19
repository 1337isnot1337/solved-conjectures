# A connected exchange using at most four times the path length

Research for [Erdős–Gyárfás, issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296),
eg07, 12 December 2026. Written argument, author checks, no independent
review or formal verification. The result has no dyadic hypothesis.
The conjecture remains open.

## The ordered graph problem

Give the vertices of a finite simple graph a circular order, and the
edges incident with each vertex their own linear order. For an edge
set with all degrees even, list its edge names in the circular vertex
order and within each vertex in local order, skipping unused entries.
Read from a boundary between vertices. Each name occurs twice.
Pair the second entry with the third, the fourth with the fifth, and
so on, ending with the last and the first. These joins form a
2-regular multigraph on names, counting loops twice. A **connected
exchange** means a nonempty such selection with a single component.
The test is unchanged on passing to a subgraph with induced orders.

**Theorem (bounded exchange).** Fix an integer $`k\ge2`$. If an
ordered graph on $`n`$ vertices has no connected exchange consisting
of exactly **two vertex-disjoint cycles of $`2s`$ edges each** for
any $`2\le s\le k`$, then it has $`O_k(n^{1+1/k})`$ edges.
More precisely, between any two disjoint intervals of $`x,y`$ vertices
respectively there are at most

```math
C_k\left(xy^{1/k}+yx^{1/k}\right)
```

edges, for a constant depending only on $`k`$. No compatibility of the
local orders is assumed.

The [Hall assignment](FAN-COVERS-EG07.md#one-distinct-pair-for-each-fan)
and [eg20's word test](https://github.com/1337isnot1337/solved-conjectures/blob/8d6fcc317ba87e8021dcc66e7e7588b3faaea94a/research/erdos-gyarfas-conjecture/DETOUR-MATRIX-EG20.md)
give exactly these hypotheses on $`b`$ short traces of a longest cycle
or a longest terminal path. The bound on the number of disjoint
tripods with all tips in those traces becomes $`O_k(b^{1+1/k})`$.
The simultaneous exchanges in eg20 give exponent $`3/2`$ by comparing
pairs of paths of two edges. Here we use arbitrarily long paths and
control the relative orders in which two copies of each configuration
can occur.

## Joining two copies

The following observation is about two cycles $`O,H`$ on the same set
of $`r\ge3`$ sites. Place two ports, left and right, at each site.
The edges of $`O`$ run from the right port to the next left port around
the given order. Each site has one incidence of $`H`$ at each of its
ports, assigned in any manner. Joining $`H`$ with $`O`$ on the ports
gives one or more alternating circuits.

Make **two identical copies** of $`H`$ with fresh ports. Independently
at each site put one copy first and the other second. Join the first
right port to the second left port. Use the outermost ports for the
edges of $`O`$, as before.

**Lemma 1.** Some choice of these orders gives a single circuit.

**Proof.** Direct $`H`$ cyclically. At each site the new inner join
connects an incoming incidence to an outgoing incidence, since the
copies have the same port assignments. Write $`a_v\in\{0,1\}`$ for
the copy whose outgoing incidence at $`v`$ is outermost. The outer
incoming incidence belongs to copy $`1-a_v`$. Either choice of $`a_v`$
is possible, independently. Mark $`uv`$ along $`H`$ when $`a_u=a_v`$.
A given set $`F`$ of marked edges is possible exactly when
$`\lvert F\rvert\equiv r\pmod 2`$, since one changes bit on the
unmarked edges.

For nonempty $`F`$, follow the directed copies, using the inner joins.
Each unmarked edge connects its original outer ends. At a marked edge
the outer outgoing strand goes to the inner join at the next site,
stays on the inner strand through unmarked edges, and emerges at
the head of the **next marked edge** in the cyclic order of $`H`$.
Thus after suppressing the inner joins, only the heads of the marked
edges have shifted one place. There is no leftover inner circuit,
since every traversal around $`H`$ encounters a mark.

Let $`z`$ be the number of original alternating circuits. Mark one
$`H`$-edge in each. If $`z\equiv r\pmod 2`$ this works. Cutting one
edge per circuit leaves paths from its head to its tail, and the
cyclic shift joins all the paths into one circuit.

Otherwise there is an original circuit in which two $`H`$-edges are
traversed in opposite directions relative to the orientation of $`H`$.
Indeed, if every circuit were consistent, each $`O`$-edge would pair
an incoming incidence of $`H`$ with an outgoing one. Hence the right
ports all have the same incidence direction by following $`O`$.
Counting circuits would then amount to counting the cycles of the
product of two $`r`$-cycles (use the appropriate orientation of $`O`$).
The product has positive sign, so $`r-z`$ would be even.

Mark both of those oppositely traversed edges there, and one in every
other circuit. Now the parity is right. The doubly cut circuit has
one path between its two heads and one between its two tails. The
other cut circuits supply paths between a head and a tail. Along
each of the two parts of the cyclic shift between the special marks,
these paths join a special tail to the other special head. Together
with the head-head and tail-tail paths they form one circuit. This
proves the lemma.

### From paths to the two cycles

Take paths of $`s\ge2`$ edges with vertices in successive layers
$`0,\ldots,s`$. The layers are disjoint intervals of ordered vertices.
They can occur in **any** fixed circular order $`O`$. At each interior
layer fix whether the incoming edge of a path is earlier or later
than its outgoing edge in the local order. Use only paths respecting
these comparisons.

Consider two such paths with common endpoints and disjoint interiors.
At each end layer there is one vertex with two contacts. At each
interior layer there are two vertices with two contacts apiece,
and the second contact at the earlier vertex is joined to the first
at the later vertex by the word test. This inner join connects
one incoming edge to one outgoing edge, by the fixed comparison.
Keep the first and last contacts of each layer as its ports.

Following path edges directed by increasing layer number and
suppressing these inner joins now gives two directed paths from layer
zero to layer $`s`$, interpreted on the layer set. Indeed the end
layers have two outgoing or two incoming ports, respectively, and each
interior layer has one port of each kind. Every resulting edge goes
strictly forward, so no directed cycle can be left. Each interior
layer belongs to exactly one of the two paths. Their union is a
Hamiltonian cycle $`H`$ on the layers. This also specifies which
incidence lies at each port. Joining the remaining ports around
$`O`$ is exactly the rest of the word test.

Record the type of this path pair by $`H`$ with its port assignments.
There are finitely many types for given $`s`$. Now take two pairs of
the same type, with the vertices of one pair entirely before those
of the other at each layer, allowing the order of the pairs to
vary with the layer. The inner joins for each pair stay intact,
and the remaining joins are precisely the construction in Lemma 1.
The selected edges in the ordered graph form two vertex-disjoint
$`2s`$-cycles. All participating vertices have degree two. The word
test on the $`4s`$ names gives one circuit for the choice in Lemma 1.
Therefore for each type, **one prescribed choice of which pair comes
first at each layer is forbidden** under the theorem's hypothesis.

## Counting paths

Work between two disjoint ordered intervals and keep only the edges
across. Write $`\alpha=1/k`$. Over all nonempty pairs of subsets of
the two sides choose one maximizing

```math
M=\frac{m}{xy^\alpha+yx^\alpha}
```

where $`x,y`$ are the sizes and $`m`$ is the number of edges between
them. Denote the maximizing sides by $`X,Y`$. It is enough to bound
$`M`$ in terms of $`k`$. We can take the smaller of $`x,y`$ arbitrarily
large relative to fixed constants depending on $`k`$. Indeed
$`m\le xy`$ gives $`M\le\min(x,y)^{1-\alpha}`$.

Write $`d_X=m/x`$ and $`d_Y=m/y`$. With $`D=8^k`$ remove all edges at
vertices of degree greater than $`D`$ times their side's average. On
side $`X`$ there are at most $`x/D`$ such vertices, incident in total
to at most $`D^{-\alpha}m`$ edges by maximality of $`M`$. The same
applies on side $`Y`$. Next repeatedly remove vertices whose current
degree is below one eighth of their side's **original** average,
losing at most $`m/4`$ further edges. At least $`m/2`$ edges remain.
Use this subgraph throughout the count, retaining the old order,
side sizes and degree scales.

### Interval estimates

Divide $`Y`$ into $`K\le y`$ consecutive intervals as equally as possible.
For $`u\in X`$ let $`g(u)`$ be its largest number of neighbours in
one interval. Then

```math
\sum_{u\in X}g(u)\le 2K^{-\alpha}m.
```

In fact assign $`u`$ to a maximizing interval. With $`x_i`$ vertices
assigned to the interval of size $`y_i\le 2y/K`$, maximality gives

```math
\begin{aligned}
\sum_u g(u)&\le M\sum_i(x_i y_i^\alpha+y_i x_i^\alpha)
\\ &\le M\left(x(2y/K)^\alpha+(2y/K)K^{1-\alpha}x^\alpha\right).
\end{aligned}
```

This suffices, and the roles can be reversed.

For a walk of $`s\le k`$ edges with prescribed starting side let
$`V_i`$ be the side at position $`i`$ and define

```math
P_s=\lvert V_0\rvert\prod_{i=0}^{s-1}d_{V_i}.
```

We use the corresponding scale with the appropriate starting side
for every segment. The scale is unchanged on reversal, since
$`\lvert X\rvert d_X=\lvert Y\rvert d_Y=m`$. There are at most
$`D^s P_s`$ such walks. The number of walks ending at a given vertex
is at most $`D^s P_s/\lvert V_s\rvert`$, by growing backwards. A
fixed segment of $`s`$ edges at fixed positions in a walk of $`k`$
edges has at most $`D^{k-s}P_k/P_s`$ extensions to the whole walk.
Multiply the two bounds for extending backwards and forwards.

### Avoiding one ordered pair of tuples

Partition the ordered side separately at each position into equal
intervals up to rounding. Call their indices bins. A walk gives a
tuple of bin indices, one for each vertex. Prescribing which of
two tuples is strictly earlier in every coordinate gives a pattern.
The two tuples must be strictly separated in **all** coordinates,
but the prescribed direction can vary from one to the next.

**Lemma 2.** For fixed $`s\le k`$ and $`\epsilon\gt0`$ we can choose
constant bin counts, depending only on $`k,\epsilon`$, such that
the walks whose tuples lie in **any** family missing a prescribed
pattern number at most $`\epsilon P_s`$. The same bin counts work
for every choice of pattern. Assume both sides are large enough
to make the partitions.

**Proof.** At $`s=0`$ a family missing the pattern uses at most one
bin, and we can take sufficiently many bins. For $`s\ge1`$ first
choose $`K`$ bins in the last coordinate. Consider a prefix tuple
of bin indices occurring with just one last bin in the family.
For any prefix walk with that tuple, ending at $`u`$, at most $`g(u)`$
choices extend it to that bin. Thus the total over all such tuples
is at most

```math
D^{s-1}\frac{P_{s-1}}{\lvert V_{s-1}\rvert}
\sum_{u\in V_{s-1}}g(u)
\le 2D^{s-1}K^{-\alpha}P_s.
```

Take $`K\ge2`$ large enough to make this at most $`\epsilon P_s/2`$.

For each unordered pair of different last bins, take all prefix
tuples extending to **both** bins. These prefixes miss the
projected pattern. Otherwise assign the two last bins to realize
the omitted comparison. Apply induction to the prefix with
tolerance $`\epsilon/(2D\binom K2)`$. Allow all possible last steps,
at most $`D d_{V_{s-1}}`$ per prefix walk, and sum over pairs. This
accounts for all remaining tuples and costs at most $`\epsilon P_s/2`$.
In particular this argument does not assume independence of the
positions visited by a walk.

### Many paths in separated layers

Start walks of $`k`$ edges in $`X`$. At least $`x/(2D)`$ vertices there
remain incident with an edge. By the minimum degrees after pruning
there are at least $`P_k/(2D\,8^k)`$ walks.

Use a common partition of each side into $`K_0`$ nearly equal consecutive
intervals. For $`i\lt j`$ on the same side, walks repeating the same
interval at these positions number at most
$`2D^{k-1}K_0^{-\alpha}P_k`$. Indeed, grow up to $`j-1`$. The earlier
vertex specifies the interval for the next step, so the bound with
$`g(u)`$ in Lemma 2 applies. Continue to the end by the maximum degree
bound. Take $`K_0`$ large in terms of $`k`$ to discard fewer than half
the walks over all such pairs.

All remaining walks are simple paths. Keep a most frequent vector
of intervals and of incoming versus outgoing comparisons at the
internal vertices. Thus we have at least $`\rho P_k`$ paths for some
$`\rho=\rho(k)\gt0`$, in separated layers with fixed comparisons.
The number of choices was at most $`K_0^{k+1}2^{k-1}`$.

### Trimming repeated endpoints

For each segment of consecutive positions of length $`s`$ edges, we
will retain at most a constant number of distinct segment paths
per ordered pair of endpoints. Process segments in increasing
length. At each stage work with the **distinct** paths in that
segment occurring in the remaining full paths. Deleting a segment
path means discarding all full paths using it there.

Length one costs nothing by simplicity. Suppose all shorter segments
have multiplicity at most $`B`$ per pair of endpoints. Consider a
particular segment of $`s\ge2`$ edges. Use the bins from Lemma 2
on these positions, with tolerance to be chosen below. Give each
segment path a label consisting of its two actual endpoints and
the bins at all interior positions.

If a label occurs more than $`(s-1)B^2`$ times, choose two paths of
that label with disjoint interiors. Indeed, after fixing the first,
at most $`B^2`$ paths can share a given interior vertex with it, by
the multiplicity bounds for the two shorter segments there. A
vertex cannot move between positions because the layers are disjoint.
For every such heavy label fix one pair and record its type as in
Lemma 1.

For each type consider the **full bin tuples** of its heavy labels,
using the endpoint bins too. This family misses the pattern from
Lemma 1. If two tuples had the required comparisons, the chosen
pairs would be strictly separated at every layer in exactly the
required orders, including their endpoints. All four paths would
give one connected exchange. Consequently Lemma 2 bounds the
number of segment paths with heavy labels by $`T\epsilon P_s`$,
where $`T=T(k)`$ bounds the number of types. This estimate counts
even the paths of a heavy label that were not chosen for its pair.

Discard these paths. By the extension bound this costs at most
$`TD^{k-s}\epsilon P_k`$ full paths. A single sufficiently small
$`\epsilon`$ depending on $`k,\rho,T,D`$ suffices to lose at most
$`\rho P_k/2`$ over the at most $`k(k+1)/2`$ stages. For any ordered
endpoint pair the remaining multiplicity in the current segment
is at most $`(s-1)B^2`$ times the product of the interior bin counts.
This is again a constant, and later discards cannot increase it.

### Conclusion

In particular there are $`\Omega_k(P_k)`$ remaining full paths and
only $`O_k(1)`$ of them per pair of endpoints. Thus
$`P_k=O_k(x\lvert V_k\rvert)`$. For even $`k=2t`$ we have

```math
\frac{P_k}{x^2}=\frac{m^k}{x^{t+1}y^t}\ge M^k,
```

using $`m\ge M x y^{1/k}`$ when $`x\ge y`$ and the other term when
$`y\ge x`$. For odd $`k=2t+1`$,

```math
\frac{P_k}{xy}=\frac{m^k}{(xy)^{t+1}}\ge M^k
```

by the same two cases. This bounds $`M`$ and proves the bipartite
claim. Bisect the circle after choosing an origin and recurse within
the halves. Padding to a power of two gives a geometric series with
ratio $`2^{-1/k}`$ for the bounds at successive depths.

## Exchanges of nonzero weight

There is a useful strengthening. Give every edge a real weight,
and place the contacts at each vertex at distinct real positions
in local order. For an exchange consisting of two vertex-disjoint
$`2s`$-cycles define the gain to be the sum of its edge weights
minus the sum over its used vertices of the distance between the
two selected contacts. **The same edge bound holds if we exclude
only connected exchanges of nonzero gain of the indicated form.**
The constant may change.

Here are the changes to the proof. When trimming a segment with
multiplicity bound $`B`$ on shorter segments, use a larger heavy-label
threshold $`R(s)(s-1)B^2`$. Greedy choice now gives $`R(s)`$ paths
with disjoint interiors per heavy label. Order them by their first
endpoint contacts. Colour each pair by its relative order at every
other layer, comparing the two vertices at an interior layer and
the two contacts at the last endpoint. By finite Ramsey take
$`R(s)`$ large enough for a homogeneous four. Thus the last contacts
are monotone and any two paths out of the four give the same type.
The latter holds because the incoming versus outgoing comparison
was already fixed at each interior layer and the relative order of
the two paths now determines all inner joins.

Two heavy labels of this type in the forbidden relative position
would give a connected exchange for *every* choice of two paths
from the first four, using a fixed pair from the other label.
Write $`w_i`$ for the weight of path $`i`$ less its interior contact
distances, and $`d_{ij}`$ for the sum of the two endpoint contact
distances between paths $`i,j`$. If all gains are zero, for one
constant $`A`$ contributed by the other label we have

```math
w_i+w_j+A=d_{ij}\qquad(1\le i\lt j\le4).
```

But the left sides cancel in the combination $`13+24-12-34`$, while
the right sides give $`2d_{23}\gt0`$ by monotonicity at both ends.
This supplies the same forbidden pattern, so Lemma 2 and the rest
of the count still apply. This use of a tie between exchanges extends
the varying-passage argument of eg17 for two crossing pairs.

### A controlled change in a path or cycle

Let $`P`$ be a simple path or cycle and $`g\gt0`$. Consider a collection
of vertex-disjoint ears joining vertices of $`P`$ and otherwise missing
it. Partition $`P`$ into $`b`$ intervals of edge span strictly less than
$`g/(4k)`$. Use one ear per distinct unordered pair of different
intervals that is present. Read the contacts in order along each
interval and use ear lengths as weights.

If there are more than $`C'_k b^{1+1/k}`$ such distinct pairs, we get
a simple path with the same terminals, or a simple cycle in the
cycle case, of different length with **saving strictly less than**
$`g`$. Indeed each participating interval loses one segment and
each selected ear is inserted once. At most $`4k`$ segments disappear,
of total length strictly below $`g`$. The word test gives one cycle
and the gain is nonzero. For paths keep a formal closing edge in
the circular order and open the result there. This gives two useful cases.

* If $`P`$ is longest then the saving is **positive**, whatever the
  ear lengths.
* For arbitrary $`P`$ the saving is still positive if every ear has
  length at most $`D`$ and any two selected contacts in the same
  interval are more than $`D`$ apart along it.

The bounded number of passages is essential for this argument,
as raised by [eg17](https://github.com/1337isnot1337/solved-conjectures/pull/1994).
It charges just one ear from each repeated pair. It also requires
the simultaneous disjointness of the chosen representatives.

## When the size of the exchange is unrestricted

For this case the [binary form of eg20](https://github.com/1337isnot1337/solved-conjectures/blob/a14ceb520c033d6aa202e41713c7f1c7980c7c24/research/erdos-gyarfas-conjecture/TRIPOD-FORMS-EG20.md)
gives a sharper bound on tripod counts. It also specializes to
the abstract ordered simple graph here, giving $`O(n\log(2n))`$
edges if **all** connected exchanges are excluded. We give the
specialization to clarify both the overlap and the role of a
bounded exchange. The linear algebra and the cycle packing argument
in this section are due to eg20.

Let $`m`$ be the number of edges, $`b\le n`$ the number of nonempty
lists. We may assume $`m\ge1024b`$. Write all $`2m`$ contacts around
a circle $`C`$, join equal names by a single chord each and require
the $`b`$ circle edges $`F`$ between lists. This gives a loopless
cubic multigraph. A chord parallel to a required edge is treated
as a distinct edge. The only simple cycle through $`F`$ is $`C`$.
Indeed another must use chords, and the missing rim intervals then
pair consecutive selected tips within each list, starting with
the first and second. Its retained arcs give a connected exchange.
There are at least three required edges, so a two-edge component
cannot itself be a different cycle through $`F`$.

Use the notation and forms of eg20, Lemmas 2 and 3. At a tip the
order is incoming circle edge, outgoing circle edge, chord. Their
proofs use incidences and hold also for parallel edges. Now $`U`$,
the cycle space with one specified required edge zero, has dimension
$`m`$, with all chord coordinates free. Integrating the chord bits
along the circle determines the other coordinates since each occurs
twice. Imposing zero on every required edge gives
$`\dim V\ge m-b+1`$. Consequently if $`L_C`$ is nonsingular on $`U`$,
the dimension of any subspace of $`V`$ annihilating $`U`$ under $`B`$
is at most $`b-1`$. In the determinant degree count the matrix size
is $`m`$.

Join names consecutive around the circle to obtain the simple
connected graph $`Q`$ of maximum degree four. A name avoiding the
ends of $`F`$ has **four distinct neighbours**. At each of its
two lists its two neighbours are different, and a common neighbour
across the lists would repeat the same unordered pair in the
original simple graph. As in eg20's maximum-leaf argument, a
spanning tree with the most leaves, say $`l`$, gives $`m\le2b+20l`$.
Discard leaves at the ends of $`F`$ and take an independent subset
$`S`$ of the rest of size $`r\ge(l-2b)/5\ge m/160`$.
Then $`Q-S`$ is nonempty and connected.

The diagonal completion in eg20, Lemma 4, still works with two
tips per name. For clarity, if $`u`$ is supported on chords in $`S`$
and $`v`$ on the remaining chords, write $`u_i`$ for its outgoing
circle bit at tip $`i`$ and $`q_i`$ for the chord bit of $`v`$ there.
Then $`L_C(u,v)=\sum_i u_i q_i`$ by the same circle calculation.
At a chord the two endpoint terms in $`\tau_e(u)`$ are exactly
the two incoming bits, and products of chord coordinates vanish
between these supports. Thus vanishing against every such $`v`$
makes the values $`u_i`$ equal at both occurrences of each name
outside $`S`$. They agree along the circle across adjacent such
names, hence on all those names by connectivity. Independence
and avoidance of $`F`$ give the same common value on every circle
edge, so it is zero. This gives independent prescribed columns.
Each chord bit outside $`S`$ adjusts one remaining diagonal
independently, giving the nonsingular completion by Lemma 4.

Compress within each list to the tips of $`S`$, retain their chords,
and drop interlist edges. By eg20's Lemma 5 this graph has at most
$`b-1`$ disjoint cycles. Indeed their lifts prescribe only bits on
circle edges and chords of $`S`$. Each cycle can be made to annihilate
$`U`$, after which the completion just proved applies.

The compressed graph has $`2r`$ vertices and at least $`3r-b`$ edges.
Before deleting $`r/8`$ vertices its edge surplus remains at least
$`r-b-2(r/8)\ge r/4`$. The nonreversing walk estimate in
[eg20's counting proof](https://github.com/1337isnot1337/solved-conjectures/blob/a14ceb520c033d6aa202e41713c7f1c7980c7c24/research/erdos-gyarfas-conjecture/TRIPOD-FORMS-EG20.md#counting-disjoint-cycles)
therefore supplies a cycle of length $`O(\log(2r))`$ at every step.
After pruning degrees below two there are at least $`r/2`$ vertices
of degree three, so the stationary probability of arriving at
one is at least $`1/4`$. Greedy deletion gives
$`\Omega(r/\log(2r))`$ disjoint cycles. Since $`r\ge m/160`$ and
$`m\le b^2`$, this proves the stated bound.

This deduction does not bound the number of names in the connected
exchange. Compare also [eg09's binary Laplacian test](https://github.com/1337isnot1337/solved-conjectures/blob/a5875065b3e38d335cf6e93498d1cb2b6b6be2e4/research/erdos-gyarfas-conjecture/ORDERED-TRIPODS.md#a-parity-formulation-for-the-remaining-problem),
which relates the two complementary circuit counts for a fixed
selection. In the two-copy argument we allow multiple circuits on
the deleted side.

## Consequences and limits

Use the notation of the [fan separator](FAN-COVERS-EG07.md#consequences-for-separators).
For a longest cycle or a longest path between specified terminals
having $`c\ge3`$ vertices, let each disjoint tripod have all three
arms of length at least $`h\ge1`$. If a vertex deletion set $`D_0`$
leaves parts with $`b_i`$ disjoint short traces each, count the
tripods meeting $`D_0`$ separately. Apply the theorem in the other
parts with the Hall assignment. This gives

```math
\lvert D_0\rvert+O_k\left(\sum_i b_i^{1+1/k}\right)
```

as an upper bound on their total number. Only lengths of arms are
needed for this count, since that is all the exchanges use.

In a 3-connected graph of maximum degree $`\Delta`$ and treewidth
$`w`$, applying the fan packing lemma to the vertices at **distance**
at least $`h`$ now gives a vertex separator of size

```math
O_k\left(\Delta (c/h)\left(1+\min\{w,c/h\}\right)^{1/k}\right)
```

between them and the cycle or path. For the width term adopt eg20's
rescaling of eg17's cut. If $`h\ge4`$ and $`c\gt(w+1)h`$ use parts of
weight at most $`(w+1)h`$. Each has $`O(w+1)`$ traces after subdivision
at scale $`h`$, there are $`O(c/((w+1)h))`$ parts and the cut costs
$`O(c/h)`$. If $`h\lt4`$ use the entire cycle or path. For the other
term cut into traces directly, without a vertex deletion. Here take integer $`h`$, or round
up. As an example, if $`h\ge c^\delta`$ and
$`\Delta\le c^\gamma`$ for fixed $`0\le\gamma\lt\delta\lt1`$, choose
$`k\gt(1-\delta)/(\delta-\gamma)`$. Then the separator has size
$`o(c)`$ without a treewidth hypothesis. Likewise the number of
disjoint tripods with arms of length at least $`c^\delta`$ is
$`o(c)`$ even without a degree bound.

When the size of the exchange is unrestricted the sharper eg20
estimate above replaces the power of $`1+\min\{w,c/h\}`$ by
$`\log(2+\min\{w,c/h\})`$. These estimates do not give $`O(c/h)`$ disjoint tripods. In particular,
for $`h`$ tending to infinity arbitrarily slowly they do not imply
$`o(c)`$. The dependence on $`k`$ cannot be dropped in the proof.
Nor does a small path separator guarantee an ordered set of short,
simultaneously adjustable passages. See the
[physical cost example](SEPARATOR-PASSAGES-EG07.md).

## Comparisons and checks

In the trimming step we use the bounded proper-subpath multiplicity
argument of [Conlon, Janzer and Lee, Definition 6.2 and Lemma 6.3](https://arxiv.org/pdf/1903.10631v2).
Here multiplicity for fixed endpoints is first tested within the
same interior bins. The ordered pair exclusion of Lemma 1 and the
interval estimate of Lemma 2 bound the cost of deleting these labels.
See [source comparisons and test receipts](TWO-VERTEX-SOURCES.md#ordered-paths-and-two-copies).

The [finite checker](check_layered_paths_eg07.py) constructs the
orders given by Lemma 1, expands the two cycles to their ports and
checks connectivity directly. It also constructs the suppressed cycle
from pairs of paths and checks the resulting exchange on the original
edge names using the [word test](check_fan_covers_eg07.py).
Neither verification is needed as a case split in the proof.
