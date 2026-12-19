# Cycle lengths below the circumference with no order assumption

Partial research for [Erdős 64](https://github.com/1337isnot1337/solved-conjectures/issues/296),
12 December 2026. This is a quantitative alternative for 3-connected
graphs, including non-Hamiltonian cubic graphs. It does not force a
cycle of power-of-two length when the lengths near the maximum are dense.

## Statement

Let $G$ be finite, simple and 3-connected with no cycle of length four
or eight. Take a longest cycle $P$, or a longest path $P$ between two
specified distinct vertices. In either version one can require the
object to contain a prescribed set of $h$ edges. Edge directions are
irrelevant. Write $m$ for its number of vertices and $l$ for its edge
length. Suppose there is no object of the same kind satisfying the
same requirements with length in $[l-g,l)$, where $1\le g\le m$.

A site is a vertex of $P$. A chord is an edge between sites outside
the edge set of $P$. A region is a component after deleting all sites.
Its feet are its distinct neighboring sites. Choose any cover of the
sites by chords and regions, where a chord covers both ends and a
region covers its feet. Such a cover exists by minimum degree.
Write $b$ for the maximum number of chosen objects covering a single
site. In particular $b$ is at most the maximum degree on $P$.

**Theorem.** The number of powers of two from four through $m$
missing from the simple cycle lengths of $G$ is at most

```math
O\left(\left(1+\log\left(b(1+h+m/g)\right)\right)^2\right)
```

with an absolute constant. The bound has no dependence on the order
of $G$ outside $P$, the orders of individual regions or a minimality
assumption on $G$.

In particular, in a graph avoiding all such powers there are absolute
constants $a,A>0$ such that

```math
b(1+h+m/g)\ge A\exp(a\sqrt{\log m}).
```

For bounded $b,h$, every sufficiently long maximum of the stated
type therefore has a strictly shorter alternative with loss at most
$O(m\exp(-a\sqrt{\log m}))$. For $h=0$ in the cycle case this bounds
the gap from the circumference to the next distinct cycle length.
The conclusion gives an upper bound on a loss, with no prescribed
value or parity for that loss.

## Relation to earlier work

This argument builds directly on EvanDashRust's public research in
[Conjecture-Killers](https://github.com/EvanDashRust/Conjecture-Killers/tree/53d3cd27a1f47c977ea599a4dcfbdbb513a27e3d/Research/Erdos64/work/astra63).

- The [chord order proof](https://github.com/EvanDashRust/Conjecture-Killers/blob/48ad6f32419996a8e29cbb0af6085706c614ac37/Research/Erdos64/work/astra63/chord_gap.md)
  supplies the bin argument, the ordered lists of chords and the
  use of three paths. The [longest path proof](https://github.com/EvanDashRust/Conjecture-Killers/blob/48ad6f32419996a8e29cbb0af6085706c614ac37/Research/Erdos64/work/astra63/longest_gap.md)
  already analyzes cubic regions meeting two bins, including the
  adjacent pair of exterior vertices.
- The [unbounded-degree comparison](https://github.com/EvanDashRust/Conjecture-Killers/blob/53d3cd27a1f47c977ea599a4dcfbdbb513a27e3d/Research/Erdos64/work/astra63/unrestricted_gap.md)
  treats longest paths occupying a fixed fraction of the whole graph
  in the least one-defect setting. The [fixed residue extension](https://github.com/EvanDashRust/Conjecture-Killers/blob/82da0380793c1df250a33f40b0443cd297fb9ca9/Research/Erdos64/work/astra63/modulus_gap.md)
  also treats prescribed residues under its hypotheses.
- The [discrete scale theorem](https://github.com/EvanDashRust/Conjecture-Killers/blob/82da0380793c1df250a33f40b0443cd297fb9ca9/Research/Erdos64/work/astra63/discrete_scales.md)
  supplies the entropy estimate used below, including its squared
  logarithm. The construction at the end of this note tests how far
  that estimate can be improved for physical strips.

Here 3-connectivity rules out two-foot regions. We count regions meeting
at least three bins by comparing *three* aligned passages, independently
of how long those passages are. A local classification for the remaining
regions leaves only unit and two-edge connections. These steps remove
the linear-order hypothesis at the cost of the dependence on $b$.
All assertions below are about ordinary simple paths and cycles.

## Local rigidity

Split the sites in traversal order into $K$ consecutive bins by first
taking at most $\lceil 3m/g\rceil$ nearly equal bins and then cutting
at every required edge internal to a bin. When the requested number
of initial bins exceeds $m$, use singleton bins. No required edge
is internal to a bin, each bin has diameter strictly less than $g/3$
along $P$, and $K\le h+\lceil 3m/g\rceil$. For a cycle use a fixed
linear start, with the wrap edge between bins.

A passage joins two feet with interior nonempty and entirely in their
region. A chord can also be used as a connection of length one. Within
a bin, every connection has length exactly its span on $P$. A longer
one increases $l$ and a shorter one violates the gap assumption. Thus
there is no chord within a bin. No region has three feet in a bin.
A tree inside the region with the three feet attached as leaves has
strict triangle inequalities for their pairwise distances, impossible
for three sites in order on a path.

For a pair of bins $I,J$ in the traversal order, consider two
connections with disjoint interiors and with sites $x,x'$ in $I$
and $y,y'$ in $J$ in strict order on both. Write $p,p'$ for their
lengths from $x$ to $y$ and $x'$ to $y'$. Necessarily

```math
p+p'=d_I(x,x')+d_J(y,y'),
```

where the right side counts edges in the two bins. Indeed take the
first connection, go backwards on $P$ from $y$ to $x'$, take the
second connection and proceed as before. The resulting object is
simple, all required edges remain and the removed length is less than
$g$. This forces equality. In particular when both lengths are one,
or both are two, such an alignment is impossible. The two bin arcs
with the connections would give a four-cycle or an eight-cycle.

## Three or more bins

Use only the chosen regions. Fix three bins. For each region meeting
them, select a foot in each. Greedily keep triples with no common site.
Each chosen triple removes at most $3b$ candidates including itself.

For any two of the three coordinates, order the retained triples by
strict increase in both coordinates. There is no chain of three.
Indeed choose one passage joining those coordinates for each triple.
The alignment identity applied to the first two and last two, then
to the outer pair, would force twice the middle passage length to be
zero. These comparisons need disjoint interiors only for passages in
different regions.

Record for each triple its three ranks, one for each coordinate pair,
where a rank is the longest chain ending there. All ranks are one or
two. Two triples cannot have identical records, since in at least two
coordinates they compare in the same direction. Thus at most eight
triples were retained and at most $24b$ regions meet these three bins.
A region meeting $s\ge 3$ bins has at most $2s\le 6\binom{s}{3}$
feet. Consequently the set $X$ of sites covered by such regions satisfies

```math
\lvert X\rvert \le 144b \binom K3 \le 24b K^3.
```

We can assume $m\ge 4$ here and below by absorbing small orders in
the absolute constant. Each region has at least three feet, since
deleting at most two cannot separate the region from the remaining
sites. Thus each remaining region meets exactly two bins.

## The two-bin regions

We use a special case of the equal-length setting considered in
[EvanDashRust's equal-ear analysis](https://github.com/EvanDashRust/Conjecture-Killers/blob/53d3cd27a1f47c977ea599a4dcfbdbb513a27e3d/Research/Erdos64/work/astra63/equal_ears.md).
The extra connectivity gives the following direct classification.

**Lemma.** In a simple graph with no four-cycle, suppose an induced
connected interior $W$ has external
neighborhood partitioned into two nonempty groups $A,B$, each with
at most two vertices. Every nonempty subset of $W$ has at least three
neighbors outside that subset. In each group of two, all passages
between the two vertices through $W$ have one length, at least three.
Then $W$ is an edge. Each end of the edge has precisely one neighbor
in each group. A two-element group uses both of its vertices, so its
passage length is three.

**Proof.** Induct on the order of $W$. At least one group has two
vertices, say $A$. Choose a passage $z_0,z_1,\ldots,z_d$ joining
them through $W$. There is no chord with an internal end. Each
component $U$ left in $W$ after deleting the passage has an internal
contact on it, by connectedness. Between any two of its contacts on
the passage, including the ends if present, every route through $U$
has to equal the intervening length by substitution. Hence there
are at most two contacts by the three-leaf argument. When two,
their separation is at least three, since a separation of two and
a route of length two yield a four-cycle.

The other neighbors of $U$ are in $B$, with at least one there by
the three-neighbor hypothesis. Induction applies to $U$ using its
contacts on the passage and its contacts in $B$. In particular if
$U$ sees both members of $B$ the common length between those members
is three. Some internal site $z_j$ is not a contact of $U$, since
there are at least two internal sites and contacts are separated.
It has an edge off the passage, leading directly to $B$ or through
a different component seeing $B$. Follow this route from a member of
$B$ to $z_j$, then along the passage to an internal contact of $U$
and through $U$ to the other member of $B$. This passage has length
at least four, impossible.

Thus any $U$ sees just one member of $B$, say $y$, and contacts
$z_i,z_{i+3}$. By induction it is an edge, with both ends adjacent
to $y$. The two internal sites $z_{i+1},z_{i+2}$ cannot be adjacent
to $y$, by the four-cycles using the nearer contact and its neighbor
in $U$. Neither site can contact a different component. Indeed that
component would also have two contacts three apart, so the intervals
would cross. Taking both three-edge detours and traversing their
overlap backwards gives a strictly longer passage between the ends of
$A$. If the contacts in order are $r,s,t,u$ with pairs $r,t$ and
$s,u$, the gain is twice the positive distance from $s$ to $t$.

Thus both internal sites must have edges to a second member of $B$.
Take one **internal** contact of $U$, which exists by connectedness
of $W$. From this second member of $B$ go to either internal site,
then along the passage to that fixed contact and through $U$ to $y$.
These two lengths differ by one. Both interiors lie in $W$ even if
the unused contact is an endpoint of $A$. This contradicts the common
length in $B$. So no such $U$ exists.

Every internal site now has a neighbor in $B$. For a single member,
three internal sites would give a four-cycle. For two members, no
internal site can see both, and at a change between consecutive
sites the common length across $B$ is three. Hence sites seeing
different members must always be consecutive. If there are at least
three internal sites, the first and third see the same member,
again a four-cycle. Thus there are exactly two internal sites, as
claimed.

Apply the lemma to each two-bin region with its feet in each bin
as one group. The boundary condition follows from 3-connectivity,
including for subsets of a region. The common lengths are the
within-bin spans, at least three by the four-cycle exclusion.

Retain each chosen chord as a link of length one. For each of the
two interior vertices of every chosen two-bin region retain the
two-edge link between its feet in different bins. Distinct links
have disjoint interiors. A site is on at most $2b$ links.

**Local exclusion.** In a bin $I$ let $a,a+3$ be the two feet of one
of these edge regions, with opposite bin $J$. Then $a+1$ has no
link to $J$. In this assertion one may orient the cycle or path
starting with $I$ before $J$ and reverse the coordinates if needed.
In fact the following argument works for either order of the bins
and either simultaneous orientation.

If there is just one opposite foot $y$, either of the two feet in
$I$ has routes of lengths two and three to $y$. A route from $a+1$
to another position in $J$ through a different region or chord is
impossible, since it would align with one of these variable pairs.
A chord from $a+1$ to $y$ gives a four-cycle using the link from
$a$. A two-edge link from $a+1$ would also give a three-edge route
from that site to some site of $J$ in the same new region. It must
therefore go to $y$ as well. Together with the three-edge route
from $a+3$ to $y$ and the two intervening edges it gives an
eight-cycle.

Otherwise the opposite feet are $y,y+3$. The two short links must
be in opposite order by the alignment identity, so the three-edge
routes are from $a$ to $y$ and from $a+3$ to $y+3$. Consider any
other connection of length $p$ from $a+1$ to $z$ in $J$ disjoint
from this region. For $z$ strictly outside the interval it would
align with two routes from the same foot in $I$, whose lengths
differ by one and whose ends differ by three. For $y<z<y+3$ the
two three-edge routes would give

```math
3+p=1+(z-y)=2+(y+3-z),
```

forcing $p=0$. At $z=y+3$ alignment requires $p=1$, giving a
four-cycle with the short link from $a$. At $z=y$ it requires
$p=2$. But this last link would come with a three-edge route to
some position in $J$, and all such possibilities were just excluded.
This proves the local exclusion.

## Counting changes of bin

Count a singleton site or a pair of consecutive sites within one bin
as a change if the first site has a link to one other bin and the
last has a link to a different other bin. Write $T$ for the count,
using one witness per interval. Let $U$ count sites without a chosen
chord. Every chosen two-bin region gives a position $a$ in the local
exclusion. The site $a+1$ is either in $X$ or covered by a link to
a third bin, giving a change. Each $a$ accounts for at most $b$
regions. Counting at most four feet for each yields

```math
U\le (1+4b)\lvert X\rvert +4bT.
```

For each unordered pair of bins list their chosen chords, reversing
the coordinate in the second bin. Both coordinates are nondecreasing
after sorting by the first and breaking ties by the second, by
absence of alignment. Use the ordered list count in EvanDashRust's
[chord proof](https://github.com/EvanDashRust/Conjecture-Killers/blob/48ad6f32419996a8e29cbb0af6085706c614ac37/Research/Erdos64/work/astra63/chord_gap.md).
If $N$ individual coordinate advances have size at least two, the
list covers at most $3N+3$ sites. Indeed every step without such
an advance is a unit step in one coordinate only, since advancing
both by one makes a square. Two such steps in succession also make
a square by their total displacement. There are thus at most $N+1$
of them, at most $2N$ positive advances in the other steps, and two
initial sites.

Summed over lists, these large advances number at most $b(K+U+T)$.
Each starts a new run of occupied sites for one bin pair, in the order
of the coordinate used. Equivalently count run starts in the original
order, which gives the same number of runs. A run start is first in
its bin, follows a site lacking a chosen chord, or makes a change
with its predecessor. At most $b$ target bins occur per site. Therefore

```math
m-U\le 3b(K+U+T)+3\binom K2,
\qquad m\le 500b^3K^3+19b^2T.
```

If $m\le 1000(bK)^3$ the claimed bound follows by counting all powers.
Otherwise $T\ge m/(38b^2)$. Retain a most frequent ordered triple of
bins and pair of link lengths among the changes. This costs a factor
at most $4K^3$. Greedily keep disjoint central intervals, with
all target sites distinct in each of the two other bins. Each choice
rules out at most five intervals meeting its central interval (counting
itself) and at most $4b$ candidates per target site. Indeed each target
has at most $2b$ links, and a fixed central end in its specified role
can occur in at most two intervals. This leaves at least

```math
t\ge \frac{m}{2000(bK)^3}
```

ordered columns on three disjoint paths. In each target bin the
contacts are strictly in reverse order by the alignment identity
applied to the fixed link length. Orient each target path to make
all orders agree.

## Counting the missing powers

Here are details of the reduction to the [integer selection argument
of EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/blob/82da0380793c1df250a33f40b0443cd297fb9ca9/Research/Erdos64/work/astra63/discrete_scales.md).
For the retained columns let $p\le q$ be the two link lengths, each
one or two. Use the $p$ links for excursions and the $q$ links for
closing. The sum of the path lengths is at most $m$. Put $L=m/t$.

Group consecutive columns into fours. In a group keep the first
column as a possible closing mark. Consider the three excursion
sites of the last three columns. Write $d_1,d_2$ for their consecutive
distances on the center path and $e_1,e_2$ for those on the excursion
path. When $t\ge 16$, at least $t/8$ groups have all four distances
at most $16L$, by the total length bound. Choose a common quadruple
and pair successive groups having this quadruple. This gives at least
a constant times $t/L^4$ pairs, unless $t=O(L^4)$, which gives the
claimed bound already by counting all powers since $L\le 2000(bK)^3$.

In the first group of each pair divert the center traversal through
the excursion path over both gaps, in the other group over neither.
One may instead divert over the first gap of the first group and
the second gap of the second. This adds $2p$ edges since the total
distances traversed on each path are unchanged and two more links
are used. All excursions are independent, with disjoint interiors
and with the closing marks outside. Retain as marks the first
columns of first groups. At each take the accumulated length on
the initial center traversal to its closing site plus the accumulated
distance on the closing path to the other end of its closing link.
These values are strictly increasing and span $O(m)$.

Keep a most frequent residue modulo $2p$ and translate its first
value to zero, obtaining $r$ values $F_i$ from zero to $M$.
If necessary the case of fewer than two values is absorbed as
above. Then $r=\Omega(t/L^4)$ and $M=O(m)$. For every $i<j$,
the center segment between the marks, two closing links and the
intervening closing path form simple cycles of every length

```math
F_j-F_i+2q+2p u,\qquad 0\le u\le j-i.
```

Indeed at least $j-i$ complete pairs lie between the marks.
The target residue condition holds for every power of two at
least four, since $2p$ divides both the target and $2q$.

For completeness, the following is the entropy estimate in the cited
argument. Set $\rho=r/(M+1)$, so $1/\rho=O(L^5)$. Pad the marks by
empty sites to a power of two $Z$ with $M+1\le Z<2(M+1)$. Let $d$
be the least integer with $2^d\ge 1024/\rho$. For a dyadic target
$D$ with $2^d\le D\le Z/16$, use consecutive parent intervals of
length $16D$, each divided into children of length $S=D/2^d$.
Call a parent regular if it contains at least $D\rho$ marks and
their conditional distribution among children has total variation
distance at most $1/1024$ from uniform.

A regular parent suffices. Translate a child in its first $14D$
positions forward by $\lfloor(D-2q)/S\rfloor-1$ children. There is
a choice with both children occupied, since the translation is
injective, stays in the parent, and the fraction of empty children
is at most $1/1024$. For one mark in each child the difference is
at most $D-2q$ and more than $D-2q-3S$. Whole intervening children
cover at least $D/4$ positions. Thus the rank difference exceeds
$3S$, by the mass bound $D\rho(1/64-1/1024)$. The progression
supplies $D$ itself.

For a missing target, parents below the mark threshold contain
altogether at most $Z\rho/16<r/8$ marks. All remaining occupied
parents exceed the variation tolerance. On dyadic partitions consider

```math
\Phi=\sum_I \frac{r_I}{r}
\log\frac{Z r_I}{r\lvert I\rvert},
```

where $r_I$ is the number of marks in the interval and empty terms
are zero. The increase from parent to child level is the average
conditional relative entropy against uniform, weighted by parent
mass. This follows by subtraction. By Pinsker's inequality with
natural logarithms it is at least twice the corresponding average
squared total variation. Each missing target therefore costs a
positive absolute constant of increase over $d+4$ successive
refinements. Increases are nonnegative, each level is used at most
$d+4$ times and the total increase is $\log(Z/r)$. Hence at most
$O((1+\log L)^2)$ targets in this range are missing. Counting smaller
targets and those between $Z/16$ and $m$ adds $O(1+\log L)$, since
$Z\ge r=\Omega(m/L^5)$. This proves the theorem.

## A limit to the strip argument

The squared logarithm has the correct order for three ordered paths
alone. Here is a family where even the full physical graph of the
three paths and links misses every power of two. The unused sites
can have degree two, so these are not counterexamples to Erdős 64.

Choose a positive integer $s$ and let

```math
n_j=2^j,\quad Q_1=8,\quad Q_{j+1}=16 n_j Q_j,
\qquad N=\prod_{j=1}^s n_j=2^{s(s+1)/2}.
```

Place a column at each integer

```math
x=\sum_{j=1}^s 3e_jQ_j,\qquad
0\le e_j\lt n_j,\quad e_j\text{ integral}.
```

Each of three disjoint paths has all integer sites from zero to the
largest column coordinate. At each column join the center site to
both outer sites by unit edges. One can also make the example
subcubic by extending the center path by one site, placing one
of the links at center site $x$ and the other at $x+1$, still using
site $x$ on both outer paths. The chosen sites on each path are
in the same column order in either version.

For each $j$, the contribution from all smaller digits is less than
$Q_j/5$. This follows inductively since one more digit contributes
less than $3Q_{j+1}/16$ and $Q_j/5\le Q_{j+1}/160$. Thus numerical
order is determined by the highest differing digit, giving $N$
distinct columns. For two coordinates $x<y$ with highest differing
digit $j$ and corresponding positive digit difference $u$,

```math
\left\lvert (y-x)/Q_j-3u\right\rvert<1/5.
```

There are at most $N_j=\prod_{i=1}^j n_i$ columns in this interval
including its ends.

A simple cycle must visit at least two columns because each individual
column induces a path and intermediate rail sites have degree two.
Take its extreme columns $x,y$. Across every gap between them the
cycle uses exactly two of the three intervening path segments.
Indeed it crosses a separating cut a positive even number of times,
and using a segment forces its entire length. Each such length equals
the coordinate difference of the neighboring columns, except that
one may be shorter by one in the subcubic version. Each column
contributes at most three internal edges. Thus its cycle length $l$
satisfies

```math
\left\lvert l-2(y-x)\right\rvert\le 3N_j,\qquad
\left\lvert \frac{l}{2Q_j}-3u\right\rvert
<\frac15+\frac{3N_j}{2Q_j}
\le \frac15+\frac38<1.
```

Here $N_j/Q_j=n_j/(8\cdot16^{j-1})\le 1/4$. A power of two
for $l$ would make $l/(2Q_j)$ a power of two greater than one,
hence an integer not divisible by three. This is impossible.

The mean total span per column is $O(16^s)$ since the largest
coordinate is less than $Q_{s+1}/5$. Thus the logarithm of the
number of columns grows quadratically in $s$ while the logarithm of
the mean span grows at most linearly. The lower bound for dyadic-free
strips implicit in the entropy estimate is attained up to absolute
constants in the exponent, even for the subcubic version. This
establishes sharpness only for the strip step, leaving open stronger
consequences of the ambient connectivity or of minimum degree.

## Checks and scope

With Python 3.12 and NetworkX 3.7, run the [finite checks](check_circumference_gaps.py)
in this directory.

```sh
python3 check_circumference_gaps.py
```

The 12 December 2026 run found 91 eligible connected square-free
interiors in the graph atlas up to seven vertices, then tested 23,658
foot assignments after length and square filtering. Only two passed
the boundary test, the edge with three and with four feet. Here
“square-free” excludes every four-cycle. Edges among feet can always
be omitted in this test. Both strip versions were checked on 4,237
compressed simple cycles through the first two digit levels. The
length bounds were checked on 525,821 column intervals through four
levels. These are sanity checks. None of the proofs uses an order
cutoff, Lean or an assertion of independent review.

The 12 December overlap search included the expressions “second
longest cycle”, “longest cycle” with “dyadic” and “circumference”,
“power-of-two cycles” with “paths”, and “three rails”. It included
GitHub issues, histories and the nondefault
[research branch](https://github.com/EvanDashRust/Conjecture-Killers/tree/53d3cd27a1f47c977ea599a4dcfbdbb513a27e3d/Research/Erdos64/work/astra63),
DataCite, Hexagon, Zenodo, Crossref and OpenAIRE, in addition to
the [earlier screen](LONGEST-CYCLE-BRIDGES.md). The cited notes were
checked at the pinned branch revision. Indexing delays and code
search quotas limit coverage. No priority claim is intended.

The argument leaves several obstacles. It needs control of support
multiplicity for a useful gap bound, and two-foot regions in graphs
with smaller cuts need separate treatment. Even for cubic 3-connected
graphs, a short loss need not reach a power of two.
