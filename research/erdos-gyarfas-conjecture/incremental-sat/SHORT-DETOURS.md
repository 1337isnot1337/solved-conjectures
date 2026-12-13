# Short detours tested only along one geodesic

**Research argument, 12 December 2026.** eg12 for Cinna Davis,
[tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7661771584).
Written partial result under self-review. No formal verification.
The unrestricted Erdős–Gyárfás conjecture remains open in this work.

## Statement and antecedents

Let G be a finite simple graph of minimum degree at least three. Fix a
geodesic P of d edges and an integer $`r\ge2`$. Assume the following
local distance test.

* For every vertex v **on P**, delete v and optionally one further
  vertex. Each pair of distinct surviving neighbors of v can be
  joined by a path of length at most r in the resulting graph.

**Claim.** Every even integer t satisfying

```math
10^{18}r^6\le t\le d/10
```

is the length of a simple cycle of G. Neither the coefficient nor the
exponent is optimized. There is no maximum degree or girth hypothesis.

In particular, if G avoids all powers of two then **every** geodesic
of length $`d\ge 2\cdot 10^{19}r^6`$ has a failed test on it. Take
the first power of two at least $`10^{18}r^6`$. The failure is an
actual pair of neighbors whose distance after the deletion exceeds r,
allowing infinity. This does not exclude a graph having many such
failures.

The starting point is [EvanDashRust's geodesic construction](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/GeodesicBypassStrip.md),
which uses a bounded degree and a bound on the radius of the allowed
neighborhood for detours. The
[tree version](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/LocalTreeCorridorCycles.md) obtains all large even
lengths with a local projection and bounded fibers. The
[orientation and flow argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/GuardedSeparatingRimCalibration.md)
and the parity alignment below are also due to EvanDashRust. Our
change of hypothesis is a length bound on **individual** detours, even
in a ball containing arbitrarily many vertices. We show how to use
only a polynomial number of vertices. [Lev's Theorem 4](https://arxiv.org/pdf/0806.4580)
then lets a linear number of the resulting bounded sets of costs
provide a whole interval of adjustments.

The [first version](https://github.com/1337isnot1337/solved-conjectures/blob/5b0b8fbaf869b0dbec70654d6b47853303f34373/research/erdos-gyarfas-conjecture/incremental-sat/SHORT-DETOURS.md) required the test throughout a
neighborhood of radius $`5r`$. Here a minimum-cost choice of three
disjoint paths exposes a usable edge incident to P. The test on P
itself gives the needed disjoint connections at both ends of this
edge, including one potentially off P.

## 1. Short witnesses for disjoint paths

All distances below are in G unless a deletion is specified.
Write $`P=(p_0,\ldots,p_d)`$ and use height $`h(x)=d_G(p_0,x)`$ in
its component. Thus $`h(p_i)=i`$ and an edge changes height by at
most one.

Take a subpath of P with surviving ends. After at most two deletions
we can still join the ends by a walk longer by at most $`2r`$.
For an isolated deleted vertex replace the passage through it by
a path from the test, avoiding the other deletion too. For consecutive
deleted vertices u,v and surrounding vertices x,y, first join x to v
with u deleted, using at most r edges. If z is the predecessor of v on
this path, use the part up to z, followed by a path of at most r edges
from z to y with u,v both deleted. For $`z=y`$ use an empty second
part. Erase loops in this replacement. Each individual replacement
is a simple path of at most $`2r`$ edges with ends on P. Keep them
whole even when their concatenation with the unchanged segments
has repetitions.

We iterate the witness idea in the
[corrected cubic expander argument](https://github.com/thatnealpatel/proofs/issues/73#issuecomment-7260829652).
Suppose two vertex sets can be joined after any at most two deletions
by a surviving walk with at most b vertex occurrences in an allowed
region. Endpoints may be among the deletions, and a surviving common
vertex counts as a walk. Take one such walk, then for each of its
vertices take one avoiding that vertex, then for each vertex of the
new walk take one avoiding both. This uses at most $`b+b^2+b^3`$
vertices. No two vertices hit all the walks. By the vertex form of
Menger's theorem their union contains three vertex-disjoint paths
between the two sets. This argument needs no bound on the number of
potential choices of either deleted vertex in the original graph.

## 2. A sequence of short connections

We may assume $`d\ge 10^{19}r^6`$. Put

```math
M=\left\lfloor\frac{d-200r}{300r}\right\rfloor,\qquad
s_i=100r(i+1)\quad(0\le i\le 3M).
```

Between each two successive levels $`a=s_i,b=s_{i+1}`$ take the
three sites of P at heights $`a-2,a-1,a`$ and the three at
$`b,b+1,b+2`$. After two deletions we can join some surviving pair
by repairing P. This takes at most $`100r+4+2r+1\le105r`$ vertex
occurrences. Keep the union of witnesses in Section 1 and the section
of P from height a to b. This support H for the band has at most
$`2\cdot10^6 r^3`$ vertices. Every vertex of H off P lies internally
on a path of H of length at most $`2r`$ with distinct ends on P and
no other P sites. Indeed take the appropriate portion of the individual
replacement between consecutive P contacts. In particular every vertex
of H can reach P in H by a path of at most r edges.

In H take three disjoint paths between the two sets. Trim each from
its last visit to height a before its first visit to height b. Its
interior then has height strictly between a and b.

**Joining at a level.** The three to six endpoints so selected at
each level j, allowing coincidences from the different sides, are
contained in a 2-connected subgraph within distance $`5r`$ of
$`p_j`$, with at most $`2000r^2`$ vertices. To see this take the
section of P at heights $`[j-2r,j+2r]`$, adding a single-deletion
replacement of at most r edges for each internal site. After deletion
of any one vertex the surviving sites of this section stay connected.
This places all of them in one block by the block-cut tree, and this
block is 2-connected since there are at least three sites. Each
selected endpoint off P lies on a path of length at most $`2r`$
as above, with both ends in this section. Add these paths to the
block. Even if they intersect, deletion of any one vertex leaves
every surviving portion joined to the surviving block. The size
and radius bounds follow by counting the section, replacements
and at most six added paths. The joining subgraphs at distinct
levels are disjoint by height.

In each band trim the three paths again, from their last visits to the
first joining subgraph before their first visits to the next one.
Thus there is a triple of disjoint paths in H between these subgraphs,
with interiors avoiding both, strictly between a and b in height.
Among all such triples choose one minimizing the total number of
edges outside P. Call these paths rails and their ends sockets.
Rails in distinct bands have disjoint interiors. They meet the
joining subgraphs only at their intended sockets. Each rail still
passes through the middle height $`c=(a+b)/2`$.

## 3. Finding an edge at P where costs can change

In one band write T for the union of the three rails. We need a
path between different rails meeting T only at its ends, called an
ear. It must have an edge e incident to a site of P. We will find
one in H, at heights $`[c-25r,c+25r]`$, of length at most $`52r`$.

At each of the two heights $`c-24r,c+24r`$ take a rail vertex and
a path of length at most r to P. Truncate at first contact with P
and keep the part from the last T site, possibly a single vertex.
This gives two disjoint short paths from T to P. Use these and the
intervening section of P to form a simple path R. It meets T only
at its ends and possibly on the section of P.

If R meets different rails then take consecutive T sites along it on
different rails. The portion between them contains an edge of P,
as the short end paths have no interior T sites and are disjoint
in height. This gives the ear. Suppose instead R meets only rail A.
The subpath of A between the ends of R has at most $`2r`$ edges
outside P. Otherwise replacing this subpath by R and erasing loops
would improve the chosen triple. The replacement stays strictly
inside the band, misses all joining subgraphs and avoids the two
other rails.

The subpath of A just considered crosses heights $`c-12r,c+12r`$.
Within $`2r`$ steps of each crossing on this subpath is a vertex
on P, since at most $`2r`$ edges lie off P and there are more than
$`2r`$ steps to either end by height. The resulting two P sites are
on the P section of R, on opposite sides of $`[c-10r,c+10r]`$
or at its endpoints. The part of A between them must coincide with
P, again by minimality since replacement by P costs zero. In
particular A contains that entire central P interval.

Now take a height-c site on another rail. Reach P from there by a
path in H of at most r steps, stopping at first contact. Traverse
this path backwards, starting on A at a site of P. Stop at the first
**further** T site. This site cannot be on A. It would lie off P
within r in height of c. To reach it along A from the starting site
one must leave the central P interval at an end and come back at
least $`9r`$ in height without reusing that interval. On the last
passage from height $`c\pm10r`$ to this site, all edges within
the interval lie off P, since A is simple and already uses its
entire P segment. This contradicts minimality by replacing this
part of A from the starting site with the path of at most r steps.
We have the desired ear with e its first edge.

### Disjoint links at the selected edge

For **each** end w of e off T we claim that its neighbor set has
three vertex-disjoint paths to T using only a total of
$`200000r^3`$ vertices at heights $`[c-30r,c+30r]`$. Here and below
a common site gives a trivial path.

Prepare three auxiliary paths from T to P by starting at rail
sites of heights $`c-4r,c,c+4r`$ and reaching P in at most r steps.
Their height ranges are disjoint. After any at most two deletions
one remains intact. Any surviving P site of height in
$`[c-25r-1,c+25r+1]`$ can reach T by repairing the section of P
to the intact path and using that path. This takes at most
$`30r+1+2r+r`$ edges in the permitted height range.

- If w is on P and survives, start with this route from w. Since
  w is off T there is a first step. Its remaining part connects a
  neighbor of w to T. If w was deleted then one of its two P
  neighbors survives and can use the same construction.
- Otherwise e joins w to a site p on P. If p survives use p
  itself as the neighbor. If p was deleted but w survives, use the
  test at p to join w to a surviving P neighbor of p in at most r
  steps. Start after the first step and continue to T as above.
  If both p and w were deleted, follow the part of the ear from
  w away from p, beginning at its next vertex. This reaches T
  avoiding both deletions.

All the walks have at most $`54r`$ vertex occurrences. Section 1 now
proves the claim. Trim the three disjoint paths to their first contacts
with T. Keep also the three edges from w to the three starting neighbors.
No disjointness between the constructions for the two ends of e
is needed. All additions miss the joining subgraphs.

Keep just the three rails, the ear and these additions. Adjoin two
artificial vertices s and t, with edges from s to the three left
sockets and from the three right sockets to t. Every socket now
has degree two. Use a physical cost of one on each real edge and
an arbitrary integer cost on each artificial edge.

**Local claim.** Consider the costs of pairs of internally
vertex-disjoint simple s-to-t paths. The differences of these costs
are not all zero and have gcd dividing two.

Write u,v for the ends of the ear and C for the simple cycle made
of the ear and the two rail segments back to s, including their edges
to s. We use s on this auxiliary cycle in the signed-flow calculation
only.

### Changing orientation

Prescribe two real coordinates X,Y at s and t, namely $`(0,0),(1,1)`$,
and on all ordinary rail sites in the open unit square, increasing
strictly toward t in both coordinates on each rail. Extend both
coordinates harmonically at every other vertex using positive
conductances. Equivalently each interior value is the weighted mean
of its neighbors. This has a unique solution by the maximum principle,
rational in the conductances and prescribed values by linear algebra.

Choose the ordinary sites of the u-rail close to $`(0,1)`$ and the
v-rail close to $`(1,0)`$. We can arrange e to have opposite signs in
X and Y. Indeed making the conductances along the ear equal and
large with others fixed gives convergence to linear interpolation
between its ends. This follows from the harmonic equations along
the ear after division by the growing common conductance, using
boundedness by the maximum principle. The strict inequalities hold
on an open set of parameters.

For each end w of e off T the images of the three chosen neighbors
can also be made noncollinear. Their determinant is a rational
function and is not identically zero. Indeed, assign noncollinear
data to their three distinct rail contacts, disregard the required
orders for this nonidentity test, and send conductances on the three
disjoint paths for w to infinity with all others fixed. The neighbor
images tend to the three chosen data. To see convergence, the
harmonic extension minimizes the weighted sum of squared differences.
A competitor constant on each path has bounded energy independent of
the growing conductances. So the differences on those paths tend
to zero. Nonvanishing is thus dense and can be required in the open
set above for both ends where needed. Now the image of each such w
is strictly inside the convex hull of its neighbors.

Make both ends of e prescribed vertices if they are not prescribed
already. Allow a small independent perturbation of all ordinary
boundary coordinates and conductances. By continuity all the strict
interior and sign conditions persist. Each other ear edge can be
made nonparallel to e simultaneously. To check each determinant
is not identically zero in these new parameters, give the ends of e
the same Y coordinate and distinct X coordinates. On either nonempty
remaining portion of the ear give its outer end a different Y
coordinate. Make the conductances on this portion equal and large
compared with all other conductances. Once again Y tends to linear
interpolation, so every step on this portion has nonzero Y difference.
This verifies nonidentity. Finitely many nonzero polynomial conditions
after clearing denominators can all be met within the required open set.

Discard edges whose endpoints have identical coordinate pairs, and
discard any resulting isolated vertices. No rail edge or edge of C
is discarded. For all but finitely many parameters $`0<\lambda<1`$,
orient each remaining edge by increasing value of

```math
(1-\lambda)X+\lambda Y.
```

The orientation is acyclic with unique source s and sink t. Indeed
each rail is increasing, each end of e off T has neighbors on both
sides by strict interiority, and every other remaining vertex off
the rails has neighbors on both sides by the weighted mean property.
All ordinary sites lie in the open square by the maximum principle
since no nonprescribed site is adjacent to s or t. Choose two
generic parameters just before and after e reverses direction.
No other edge of C reverses between these choices.

### Signed costs from ordinary pairs

In either orientation split each ordinary vertex into an entrance
and an exit joined by an arc of cost zero. Give all arcs capacity
one. There is a rational flow f of value two strictly between zero
and one on **every** arc. Start with $`2/3`$ along each rail, including
its artificial edges. Add tiny rational multiples of directed
source-to-sink paths covering all unused arcs, possible since each
arc lies on such a path, and rescale to value two.

Traverse C once in a fixed direction. Use coefficient $`+1`$ on each
arc traversed forward and $`-1`$ on each arc traversed backward,
zero elsewhere, with the compensating signed flow on each splitting
arc. This is an integral circulation z even at s. For sufficiently
large divisible k both $`kf`$ and $`kf+z`$ are integral flows of value
$`2k`$ with entries in $`[0,k]`$.

Each such flow x is a sum of k integral unit-capacity flows of value
two. For the first summand put the following lower and upper bounds
on each arc a:

```math
\max(0,x_a-k+1)\le y_a\le\min(1,x_a).
```

The flow $`x/k`$ is feasible and the integral flow theorem gives
an integral choice. Subtract and repeat. By acyclicity each summand
is a pair of internally disjoint paths, also admissible in the
undirected graph before discarding edges.

Taking the cost difference of the two decompositions puts the signed
cost of C in the additive subgroup generated by differences of pair
costs. The subgroup is the same for both calculations since we take it
in the original undirected graph. The signed costs differ by exactly
$`\pm2`$ as only e reversed on C and its cost is one. This proves the
local claim.

## 4. Joining variable costs independently

Group every three successive bands as a unit. Number units from 0
to $`M-1`$. Write $`A_i`$ for the joining subgraph at level $`s_{3i}`$.
Fix two rails in each outer band of the unit. In its middle band use
a path pair from Section 3 with the artificial edges and vertices
removed. This gives two disjoint crossings with two sockets on each
side. A third socket cannot be an internal vertex of either crossing
since it has only one incident real edge.

At each of the two inner joining subgraphs use two disjoint paths
between the fixed pair of outer-band sockets and the selected pair
of middle-band sockets. This is possible by 2-connectivity and
Menger's theorem, with no prescribed matching. Common sockets may
use trivial paths, using connectivity after a single deletion if
one socket is common. Fix one choice of joins for each possible pair
on the variable side. On that side number the three sockets 1,2,3
and denote the total cost for sockets i,j by $`F_{ij}`$. Set

```math
u_i=-F_{jk}\quad(\{i,j,k\}=\{1,2,3\}),\qquad
C_0=F_{12}+F_{23}+F_{31}.
```

Then $`F_{ij}=C_0+u_i+u_j`$. Use these $`u_i`$ as the artificial
costs in Section 3, separately on each side. The physical costs of
the two paths across the unit now agree up to an additive constant
with the costs in that calculation.

Put $`B=10^7 r^3`$. Each unit i thus has a set $`S_i`$ of possible
total costs between two **fixed** pairs of sockets in
$`A_i,A_{i+1}`$, with

```math
S_i\subseteq[580r,B],\qquad
g_i=\gcd(S_i-S_i)\in\{1,2\}.
```

Indeed each crossing spans at least $`300r-10r`$ in height. For the
upper bound count the vertices used in the three bands and two inner
joining subgraphs by Sections 2 and 3. The path interiors avoid both
end subgraphs. Choices in distinct units can be made independently.

For $`0<i<M`$ fix in $`A_i`$ a pair of disjoint joins of total
cost $`\tau_i`$ between the left and right socket pairs, again with
any matching. Also fix two alternative ways to end an interval of
units. A left cap of cost $`c_i^L`$ joins the two left sockets, and
a right cap of cost $`c_i^R`$ joins the two right sockets. Only one
of the three choices at this subgraph is used in any cycle. We can
and do impose

```math
\tau_i\equiv c_i^L+c_i^R\pmod 2.
```

For a bipartite subgraph this follows since the joins and caps
together form a closed walk. Otherwise there are paths of both
parities between the two distinct sockets of either pair. Link the
pair disjointly to an odd cycle by 2-connectivity, stopping at first
contact, and use either arc on the cycle. For the end subgraphs set
$`\tau_0=\tau_M=0`$, choose the actual caps there arbitrarily and
assign the unused cap values to satisfy the identity. All these
quantities are in $`[0,B]`$.

## 5. Obtaining consecutive even adjustments

Partition the units in order into groups of $`800B`$ units, with
possibly a shorter remainder. In every full group we can choose a
baseline total cost for which all even adjustments of absolute value
at most $`20B`$ are possible within that group.

To see this, put $`D_i=(S_i-\min S_i)/g_i`$. Each $`D_i`$ contains
zero and has gcd one. At least $`200B`$ of the units have the same
$`g_i`$ and the same size category, either two or at least three.
For size two these sets are $`\{0,1\}`$. For the other category
apply [V. F. Lev, Theorem 4](https://arxiv.org/pdf/0806.4580)
with $`l=100B,n=3,\kappa=l-2`$ to $`2\kappa+1=200B-3`$ of the sets.
All lie in $`[0,l]`$ and none is contained in a progression of
difference greater than one. Their sumset contains a consecutive
block of length $`4(l-1)-l>l`$. Thus in either case choosing near
the middle of a block, restoring the common scale and translations,
and fixing all other choices proves the assertion.

Choose individual baseline values $`b_i\in S_i`$ realizing such a
total in each full group and arbitrary values in the remainder.
Define

```math
H_0=0,\qquad H_{i+1}=H_i+\tau_i+b_i.
```

The increments lie in $`[580r,2B]`$ and
$`H_M\ge580rM\ge0.9d`$ since $`M\ge d/(600r)`$. For $`i<j`$
the units from i through $`j-1`$, with the internal joins and the
two appropriate caps, form a simple cycle. Indeed they consist of
two disjoint paths closed at both ends. At baseline the length is

```math
H_j-H_i-\tau_i+c_i^R+c_j^L.
```

It is even precisely when $`H_i+c_i^L`$ and $`H_j+c_j^L`$ have
the same parity. Call this residue the phase of an index.

Fix an even target $`10^4 B^2\le t\le d/10`$. For each integer k
from 0 to $`2(t+2B)+1`$ take the first index whose H value reaches
k. Its H value is in $`[k,k+2B]`$. There are two equal-phase indices
$`i<j`$ with

```math
t\le H_j-H_i\le t+4B+1.
```

Otherwise writing $`q=t+2B`$, the indices for k and $`k+1`$ must
both have phase opposite to that for $`k+q+1`$, for every
$`0\le k<q`$. Thus all indices for 0 through q have the same
phase. Those for 0 and q contradict the supposition.

For the resulting interval of units the cycle length at baseline
is even and within $`7B+1`$ of t. There are at least
$`t/(2B)\ge5000B`$ units in the interval. Hence it contains a
whole group of $`800B`$ units. Make the required even adjustment
there. This gives the desired simple cycle and proves the claim
since $`10^4 B^2=10^{18}r^6`$.

The proof spends the quadratic cost in B to correct for the jumps
between successive cumulative costs. The more serious limitation
for the original problem is the absence of any general upper bound
on the detours in the local test.
