# Short cycles inside a large block after deleting high vertices

**Partial research for [Erdős problem 64](https://www.erdosproblems.com/64), 12 December 2026.**
This is a written argument for [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
There is no independent review or formal verification.

All graphs are finite and simple. A *free* graph has no simple cycle of
length $2^k$ with $k\ge 2$. The Erdős–Gyárfás question asks if a
nonempty free graph of minimum degree at least three exists.

## Result

Fix $0<\alpha\le 1$. There are constants $c>0$ and an integer $K$ with
the following property. Suppose $G$ is a minimum-order counterexample
on $n>2K+1$ vertices. Let $J,X$ be disjoint sets of vertices such that

- $|J|\ge\alpha n$ and $|X|\le cn$,
- each component outside $J\cup X$ has neighbors at **at most one
  vertex** of $J$. Multiple edges from one vertex of $J$ to different
  vertices of the component are allowed.

Then $G[J]$ contains at least $cn$ vertex-disjoint induced cycles of
length at most $K$. Their vertices have degree at most $K$ in $G$, and
there are no edges between different cycles of the family.

In particular one can take $J$ to be any sufficiently large block of
$G-X$, since a path outside a block joining two different vertices of
the block would enlarge it. The set $X$ can contain vertices of
arbitrarily large degree. We make no minimum-degree assumption on
$G[J]$ and impose no bound on the number or orders of the components
outside $J\cup X$.

This locates the short cycles. Packing them in $G$ alone could put them
in discarded components. The proof also gives an alternative for any
counterexample of order $n>2K+1$ if the asserted packing fails. A
comparison on at most $K$ retained vertices, defined below, gives a
counterexample of order at most $2K+1$.

## Inputs

1. Every free graph on $m$ vertices has at most $dm$ edges for an
   absolute $d$. Indeed [Liu and Montgomery, Theorem 1.1](https://arxiv.org/pdf/2010.15802)
   force every even length from $(\log \ell)^8$ to $\ell$, with
   $\ell$ tending to infinity with the average degree. For large
   $\ell$ this includes a power of two.
2. A nonempty free graph with a sufficiently small fraction of vertices
   of degree below three has bounded girth. We use the
   [small-defect argument of eg14](https://github.com/1337isnot1337/solved-conjectures/blob/7937f878d0560241ec6e7959526bce3cee156609/research/erdos-gyarfas-conjecture/FRONTIER-RETURNS.md#allowing-a-small-set-of-defects),
   which adapts [Nostos, Proposition 2.1 and Appendix B](https://zenodo.org/records/24635956).
   This is a written input. In the incidence estimate start with the
   defective vertices already in the deleted set. All sites still to be
   counted outside the deletions had degree at least three. In the
   average-degree calculation the initial deficit costs at most three
   per defective site. The cited argument gives the constants and a
   stronger packing conclusion.

The counting step below combines the stationary walk in Nostos,
Appendix B, with the endpoint injections in
[Dyadic arms on a physical path](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/DyadicArmPacking.md).
See also [Missing even path lengths have an entropy cost](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/TerminalPathEntropy.md).
Here two visits can have **different** arm lengths. The random event
records when a path would reach a deleted vertex.

## A comparison and a link count

For a nonempty set $U$ of at most $K$ vertices retain the edges on $U$
and all edges from $U$ to a chosen external set $T$. Identify $T$
to one vertex, omitted if $T$ is empty. Only use this comparison when
no vertex in $U$ sees two members of $T$. It gives a smaller
counterexample if the resulting graph is free, and all degrees are at
least three with at most one exception of degree one or two. To see
this, remove a sole leaf if present. Its neighbor retains degree at
least two. With a sole degree-two vertex, identify this vertex in two
disjoint copies of the graph. Every cycle is confined to one copy. The
result has order at most $2K+1$ and minimum degree at least three.

Thus we may assume no such comparison succeeds. When the degree
condition holds, either two labels in $T$ have a common neighbor in $U$
or the identified vertex lies on a forced cycle. Undoing the
identification gives a path between distinct members of $T$, with
interior in $U$, of length a power of two from 2 to $|U|+1$. Its ends
must differ since $G$ is free. With $T$ empty the degree condition
alone is impossible.

Call a path between different vertices of a set $Z$ with interior
outside $Z$ a link. For each fixed power $P\ge 2$, any family of
internally vertex-disjoint links of length $P$ has at most $d|Z|$
members. Two with the same ends would give a cycle of length $2P$.
The simple graph on $Z$ represented by these paths is free, since
each cycle lifts to a simple one of $P$ times its length. This is the
uniform subdivision argument of [Ducoffe and Dumitru, Section 3](https://arxiv.org/abs/2609.28594),
using input 1 in place of order minimality.

## Reduction to a graph of large girth

Suppose the claimed constants do not exist, allowing the comparison
alternative. For integer $i$ tending to infinity take failures with
$c=1/i$, $K=i$ and $n>2i+1$. In particular no comparison as above
succeeds on any bounded number of retained vertices for all sufficiently
large $i$. Suppress sequence indices. All little-oh estimates are along
this sequence and also hold on subsequences.

Set $k=\lfloor i^{1/4}\rfloor$. Take a maximal family of disjoint
induced cycles in $G[J]$ of length at most $k$ using vertices of
degree at most $k$ in $G$, with no edges between the cycles.
There are fewer than $n/i$ cycles. Put their vertices and all their
neighbors in $J$ into $Y$, so $|Y|\le k(k+1)n/i$.

Choose a degree threshold $B\le k$ tending to infinity such that,
for the set $Z$ consisting of $X$, $Y$ and all vertices of $G$ of
degree greater than $B$, one has $B|Z|=o(n)$. Indeed
$k(|X|+|Y|)=o(n)$, and

```math
\sum_{j\ge0}2^j\left|\{v:d_G(v)>2^j\}\right|
   \le 2\sum_v d_G(v) \le 4dn .
```

Choose a power of two between $\sqrt k$ and $k$ by averaging.
Let $F_0$ be the graph induced by the vertices of $J$ outside $Z$.
It has maximum degree at most $B$ and girth greater than $k$.
Otherwise a short cycle contains an induced subcycle contradicting
maximality.

For use throughout, if $Z'$ is any set of size $o(n)$, the number of
components of $G-Z'$ is $o(n)$. For each fixed $s$ there are only
$o(n)$ of order at most $s$. Retain that component and identify its
external neighbors. Only the identified vertex can be deficient, so
the comparison supplies a link of power length at most $s+1$ through
it. The interiors from different components are disjoint. Apply the
link count at each of the finitely many lengths. The remaining
components number at most $n/s$, and we can then let $s$ increase.

## Three rounds of deleting leaves

For $j=0,1,2$ form $F_{j+1}$ by simultaneously deleting all vertices
of degree at most one in $F_j$. For each of the four graphs, every
component of $G$ outside its vertex set and $Z$ has at most one
neighbor in the graph. This holds initially by the hypothesis and
persists because a component deleted in a single round is an isolated
vertex or edge, or a leaf meeting one survivor. Previously discarded
components cannot join two different vertices of the current graph.

Each $F_j$ has order bounded below by a positive fraction of $n$.
This holds for $F_0$. If the next graph had order $o(n)$ on a
subsequence, put all its vertices together with $Z$ into $Z'$. Every
component of $G-Z'$ meeting the newly deleted vertices would contain
at most two of them. This contradicts the component count above.

Write $H=F_3$. We claim that only $o(n)$ vertices have degree at most
one in $H$. For such a vertex $v$, restore to it all trees of deleted
vertices of $F_0$ attached to it. Denote the resulting tree, including
$v$, by $T_v$. Deleting leaves cannot remove a cycle or a path
between survivors, so these are indeed disjoint trees. There are at
least four vertices in $T_v$. The vertex $v$ survived the third round
but has degree at most one after it. It lost a neighbor in that round,
which in turn lost a neighbor in the second round, which lost one in
the first.

For $m=|T_v|$ the sum of its vertices' degrees in $F_0$ is at most
$2m-1$, since there is at most one edge to the rest of $F_0$.
Every degree in this sum is at least one. Thus at least
$\lceil(m+1)/2\rceil\ge 3$ vertices of $T_v$ have degree at most two
in $F_0$.

Enlarge each $T_v$ to $U_v$ by including all components outside
$V(F_0)\cup Z$ attached to it. These enlargements are disjoint.
Consider those with $|U_v|\le s$ for fixed $s$. Each of the three
low-degree vertices just found has an edge to $Z$ or contacts an
added component. Each such component must have a neighbor in $Z$.
Otherwise retaining it with its sole attachment vertex gives a
successful small comparison. Different low-degree vertices cannot
use the same component. So there are at least three edges from
$U_v$ to $Z$.

Identify the neighbors in $Z$ in the comparison on $U_v$. The merged
vertex has degree at least three unless there is already a two-edge
link. Only $v$ may lose an incidence, and retains degree at least two.
The comparison gives a link through $U_v$, so only $o(n)$ of these
bounded enlargements occur. There are at most $n/s$ larger ones.
This proves the claim by taking $s$ arbitrarily large.

## Obtaining paths to the deleted vertices

Fix an integer $L\ge 2$. At each degree-two vertex $v$ of $H$ seek a
path of power-of-two length at most $L$, including length 1, from $v$
to $Z$. Call this an arm. We require the interiors to avoid $V(H)\cup Z$
and to be pairwise disjoint.

Use a direct edge if possible. Otherwise $v$ has an edge to a component
$C$ outside $V(H)\cup Z$ attaching only at $v$, since $d_G(v)\ge 3$.
Choose one such component. These choices are disjoint, so at most
$n/L$ have size at least $L$. On a smaller $C$ identify its external
neighbors, including $v$. All original degrees in $C$ are retained
unless there is already a two-edge path between labels. Thus either
there is an arm of the desired kind or there is a link between two
members of $Z$ through $C$. The latter alternative costs $o(n)$
vertices $v$ for fixed $L$, by the link count. Mark the sites with
chosen arms and let $r(v)$ be the arm length. At most $n/L+o(n)$
degree-two vertices are unmarked.

Fix also a positive integer $q$, and choose $q$ distinct powers $D>L$.
Write $R$ for the largest. For all sufficiently large $i$ the girth
of $H$ exceeds $4R$. We will exclude a small set $W$ of vertices in
the walk argument.

At each power length from 4 to $2R$, take a maximal internally
vertex-disjoint collection of links consisting of two chosen arms
and a simple path in $H$ between different marked sites. Put all their
vertices in $H$ into $W$. By the link count this takes $O_R(|Z|)$
vertices. Opposite arms going to the same member of $Z$ could not
give such a length at all, since they would close a forbidden cycle.
Every simple path in $H-W$ between different marked sites therefore
satisfies

```math
r(u)+|E(P)|+r(v)
\notin\{4,8,\ldots,2R\}.
```

Here $u,v$ are the ends of $P$. Indeed, an intersection inside the
arms of two links entails a common marked site as well, by the
privacy of the interiors. So maximality works even though $W$ includes
only vertices in $H$. Add to $W$ every vertex of degree at most one
in $H$. In total its degree sum in $H$ is at most
$O_R(B|Z|)+o(n)=o(n)$.

## Counting different arm lengths in one walk

Let $e=|E(H)|$. We have $e=\Omega(n)$ by the three-round claim and
$e\le dn$. Start a walk with a uniform directed edge in $H$. At every
step choose uniformly among all continuations except immediate
reversal, reversing only at a leaf. Each directed edge has total
incoming transition probability one, so the walk is stationary.
It is also reversible as a vertex sequence. The probability of a
specified allowed segment is $1/(2e)$ times the product, over its
internal vertices of degree at least two, of the reciprocals of
their degrees minus one. Use a segment long enough to cover all
times below and write $V_t$ for its vertex at time $t$.

At time $t$ let $E_t^+$ be the event that the times from $t-R$ to
$t+R$ avoid $W$ and that some marked site at time $t-r$ has arm
length $r$. Let $E_t^-$ use time $t+r$ instead. Denote their common
probability by $p$. A clean segment in this window is a simple path
by the girth bound.

There is at most one such $r$ per sign in a clean window. If $r>s$
both work, the intervening path has length $r-s$ and the two arms
bring its length to $2r$, forbidden above. The probability of a
window meeting $W$ is $o(1)$ for fixed $R$. Each marked site has
degree two, so summing over the finitely many radii gives

```math
p=\frac{\#\{\text{marked sites}\}}{e}+o(1).
```

For each chosen $D$, conditional on a prefix through time $-D$, at
most one next edge can lead to $E_0^+$. Otherwise the two continuations
reach marks with arm lengths $r,s$ after $D-r,D-s$ steps. Reversing
one continuation and then taking the other gives a nonbacktracking
path of length $2D-r-s$ avoiding $W$. Since its length is below the
girth it is simple. The two arms make the total $2D$, impossible.

Let $N$ count chosen $D$ for which $d_H(V_{-D})\ge 3$. Then

```math
\mathbb E\big[\mathbf 1_{E_0^+}2^N\big]\le 1 .
```

Indeed, expose the walk one step at a time. For a fixed prefix
bound the conditional expectation using only factors still to be
applied. Induct backwards from the end. At a selected time with
degree at least three, the only possible successful continuation
has probability at most one half, which pays for the factor two.
At every other time averaging preserves the bound one. Thus for
$p>0$, conditional Jensen gives

```math
\sum_D \Pr\big(E_0^+\ \text{and}\ d_H(V_{-D})\ge3\big)
\le p\log_2(1/p).
```

For the lower bound, $E_D^+$ and $E_{-D}^-$ are disjoint. Their
two marked positions would lie on opposite sides of time zero,
with an intervening clean path of length $2D-r-s$ and again a
forbidden total $2D$. With $u=\Pr(d_H(V_0)\le2)$, stationarity
and reversal therefore give

```math
2\Pr\big(E_0^+\ \text{and}\ d_H(V_{-D})\ge3\big)
=\Pr\big((E_D^+\cup E_{-D}^-)\ \text{and}\ d_H(V_0)\ge3\big)
\ge 2p-u .
```

Consequently $q(2p-u)\le 2p\log_2(1/p)\le 2$, also valid at zero
by continuity. If $b$ is the number of degree-two vertices, then
$u=b/e+o(1)$, and $p\ge (b-n/L)/e-o(1)$. It follows that

```math
\frac{b}{n}\le \frac{2}{L}+\frac{2d}{q}+o(1).
```

First take the upper limit in $i$ for each fixed $L,q$, then let
both constants grow. The graph $H$ has linearly many vertices,
only $o(n)$ of degree below three and girth tending to infinity.
This contradicts input 2 and proves the result.

## Limits of the conclusion

The argument allows the arms to meet different deleted vertices.
It uses large girth only in a residual graph produced by assuming
the desired packing fails. In particular it gives no unqualified
upper bound on the degree of a single deleted vertex. The packing
does not by itself supply a simple route through the cycles or a
power of two among the resulting lengths. No full resolution of
problem 64 follows.
