# Linear transversals for graphs with no small maximal independent set

## Statement

Write $i(G)$ for the least size of an inclusion-maximal independent set
of a finite simple graph $G$. Let $\tau(G)$ be the minimum size of a
set of vertices meeting **all** its maximal independent sets.

**Theorem.** For every $0<c<1$ there are a constant $\delta>0$ and
an integer $s$ such that, for every sufficiently large integer $n$,
some $s$-partite graph $G$ on $n$ vertices satisfies

```math
i(G)\ge cn,\qquad \tau(G)\ge\delta n .
```

Here $s$-partite just means that the vertices can be partitioned into
$s$ independent sets. Both $s$ and $\delta$ may depend on $c$.

Consequently the answer to the first question of
[Erdős #611](https://www.erdosproblems.com/611) is negative at every
fixed density strictly between zero and one. In the complement every
maximal clique has size at least $cn$, yet no set of fewer than $\delta n$
vertices hits all of them. This disproves the Bollobás–Erdős–Tuza
conjecture and also its stronger version about hitting all sufficiently
large maximal sets in arbitrary graphs
([Cooper–Hollars, Conjectures 1.1 and 7.2](https://arxiv.org/abs/2607.15486v1)).
We make no claim for hitting only the **maximum** independent sets.

The bounded number of parts allows a further amplification. The
[threshold argument](THRESHOLD.md) deduces the order
$k_c(n)=\Theta_c(n)$ in the second question of #611.

### Why two scales?

A set of *pins* is a proposed transversal. To defeat it we need one
maximal independent set containing no pin.

* First, the [forest input](PHASE-SEED.md) gives a graph in which
  independent pins of a fixed small positive density hit all maximal
  sets with probability at most $\exp(-\Omega(m/(\log m)^{12}))$,
  where $m$ is proportional to its order.
* The [probability lemma](PIN-PROBABILITY.md) embeds many copies of
  this graph on the same vertices. In its output of order proportional
  to $X$ the analogous probability is at most
  $\exp(-\Omega(X/(\log\log X)^{36}))$. The graph is still multipartite
  with a bounded number of parts. This is the crucial saving of one
  logarithm.
* We use the embedding again, now with more than $(\log\log X)^{36}$
  placements, enough to take a union bound over **all** pin sets.
  Since the number of blocks in one placement is $o(\log X)$, we can
  afford an exponential list of words for discarding the spoiled blocks.
  Coloring these choices keeps the graph multipartite.

Both embeddings use the grid described next. The probability lemma
uses the grid alone, so it can be read immediately after the next
section. See the [source comparisons and review](LINEAR-REVIEW.md)
for the relation to previous work.

## A grid for reusing the same vertices

Fix a sufficiently large integer $b$, and let $z$ tend to infinity.
All implicit constants below may depend on $b$. We state the grid for
graphs on $b+1$ independent parts. One is called the leaf part and the
other $b$ are called guard parts, colored $1,\ldots,b$. Each leaf may
also have a color. The term leaf imposes no restriction on degrees.

Put

```math
L=b^2,\qquad f=\lceil b^4 z^2\rceil,\qquad d=L^2 f,\qquad
Q=Lf,\qquad M=Q^d,\qquad t=\lceil\exp(z^2)\rceil .
```

In particular $\log M=O_b(z^2\log z)$. There is a family of $t$
subsets of $[d]$, each of size $f$, with pairwise intersections smaller
than $f/(4L)$. Indeed, for independent uniform subsets the probability
of intersection of size at least $j=\lceil f/(4L)\rceil$ is at most

```math
\binom fj (f/d)^j\le(4e/L)^j .
```

Here $j\ge b^2 z^2/4$, so summing over the pairs costs less than one.

Take a copy of the leaf part at each point of the grid
$\mathcal X=(\mathbb Z/Q\mathbb Z)^d$. Take a copy of guard part $i$ at
each address $(i,y,k)$ with $y\in\mathcal X$ and $0\le k<L$.
These are disjoint sets of physical vertices. Thus a leaf part of size
$A$ and guard parts of sizes $B_i$ use a total of
$M(A+L\sum_i B_i)$ vertices.

Each member $S$ of the family specifies a **placement**. Write $k_S(x)$
for the bin of the sum of the coordinates of $x$ belonging to $S$,
taken modulo $Q$. The bins are the consecutive intervals of $f$ residues
numbered $0,\ldots,L-1$ starting at zero. For every $x$ with

```math
k=k_S(x)\in\mathcal K=\{2b+2,\ldots,L-2\},
```

make one block consisting of the leaf part at $x$ and the guard parts
at the addresses

```math
(i,y_i,k),\qquad y_i=x-(k-2i)\mathbf 1_S,\qquad 1\le i\le b .
```

Here $\mathbf 1_S$ is the coordinate indicator vector. The sum for $S$
at $y_i$ is in bin $2i$. Within a placement the blocks are disjoint,
since translation is injective for each fixed $k$ and the address records
$k$. There are exactly

```math
a=M|\mathcal K|/L\ge (1-4/b)M
```

blocks in each placement since the sums are uniform on the grid.

Put a copy of the given multipartite graph in each block, using arbitrary
bijections within the parts. Take the union of all these edge sets. We
will use two properties of the grid, adapted from the sum construction
of [Fischer et al., Theorem 16](https://people.csail.mit.edu/ronitt/papers/genmon.pdf#page=6).

**First separation.** The graph induced by a placement consists of
exactly its disjoint blocks. In fact each edge put in for $S$ joins two
parts whose positions differ by a multiple of $\mathbf 1_S$ with
coefficient at most $L$ in absolute value. For any other placement $T$,
their $T$-sums have circular distance at most $L|S\cap T|<f/4$.
To occur together in $T$ they would have to be in distinct guard bins
$2i,2i'$ or in a guard bin and a leaf bin from $\mathcal K$.
There is at least one intervening bin in either direction in both cases.

**Second separation.** Optionally, for any two placements $S,S'$ having
a block at the same leaf position $x$, join every guard part at this block
for $S$ to every guard part of a **different** color there for $S'$,
where $S\ne S'$. Even after all such additions, the first separation holds.

Indeed a guard position for $S'$ has $S$-sum within $f/4$ of the
$S$-sum at $x$, in a leaf bin. It cannot be used as a guard of its
required color in $S$. Interchange the placements for the other case.
In a third placement both guard positions have sums within $f/4$ of the
sum at $x$, so they cannot be in two distinct guard bins. Thus no added
edge can have both ends in a single placement.

**Leaf coverage.** Use both separations. Suppose each block has $A$
leaves, equally divided into $b$ colors, a guard sees only leaves of
its own color, and each independent set of guards in one block
dominates at most $\gamma A$ leaves. Here a leaf is dominated if it
has a selected neighbor. Keep the same leaf color classes at a position
across all placements, permuting within colors. For every independent set
of grid guards at most $\max(1/b,\gamma)A$ leaves are dominated at
**each** position $x$.

In fact, record every occurrence of a selected guard in a block at $x$
by placement and color. If only one color occurs, at most $A/b$ leaves
there can be dominated. If two colors occur, their placements must be
the same by the extra conflicts. Any further occurrence differs in color
from at least one of those two, hence is in the same placement as well.
Apply the bound inside its block. The argument counts occurrences even
when a physical guard is used in multiple placements.

## From random pins to arbitrary pins

Fix $b$ large depending on $c$, and put $\ell=\lfloor\sqrt b\rfloor$.
Take the grid with

```math
z=\log\log\log n,\qquad X=\frac{(1-1/b)n}{bM},\qquad v=\log\log X .
```

This order of choice lets us reach every sufficiently large $n$. We have

```math
\log M=O_b(z^2\log z)=o(\log\log n),\qquad
M=o(\log X),\qquad
v\sim\log\log n,\qquad
t/v^{36}\longrightarrow\infty .
\tag{1}
```

Indeed $\log X\sim\log n$ and $\log t\sim z^2$.
Take the graph $F_X$ of the [probability lemma](PIN-PROBABILITY.md).
Use the grid with this graph in each block, including the extra
conflicts of the second separation. The leaf part of each block has
size $A$ between $(1-b^{-10})bX$ and $bX$. Each of the $b$ guard
parts has size at most $66b^{-4}X$. Thus the grid has at most

```math
M(bX+Lb\cdot66b^{-4}X)=(1+66/b^2)bMX
```

vertices. At each position fix a partition of the leaves into $b$
equal colors. Use independent uniform permutations within each leaf
color and each guard part, independently in every block of every
placement. The leaf coverage bound applies with $\gamma=16/b$.

Call a block hit if the pins inside it meet every maximal independent
set of that block. We claim that for a sufficiently small fixed $\xi>0$,
the permutations can be chosen so that **every** set of at most $\xi MX$
grid pins has at least half the placements with at most
$a/(4\ell^3)$ hit blocks each.

To see this, fix one physical pin set. Use constants $p_0,k_0,\eta$
from the probability lemma. Mark a block if more than a fraction $p_0/4$
of any of its $2b$ permutation classes are pins. Each class has at least
$k_0 X$ vertices. Within a placement all blocks are disjoint, so the
number marked is at most $4\xi M/(p_0 k_0)\le a/(8\ell^3)$ on taking
$\xi$ small.

For each unmarked block the pins pull back to independent uniform
subsets of the classes of fixed sizes. To bound the probability of a hit,
start with independent $p_0$-pins on $F_X$. With probability at least $1/2$
these contain enough pins in each class to give the required sizes,
by the binomial lower tail and fixed $b$. Condition on that event and
trim uniformly and independently in each class. This gives exactly the
desired law. Since hitting all maximal sets is increasing, the hit
probability in an unmarked block is at most $2\exp(-\eta X/v^{36})$.

For the fixed physical pin set these events are independent across
placement-block pairs. The only randomness is in their separate
permutations. The induced graph on a placement is unchanged by the other
choices, by separation. If more than half the placements fail, at least
$ta/(16\ell^3)$ unmarked blocks are hit. A union bound over all pin
sets and choices of those blocks gives at most

```math
2^{(1+66/b^2)b MX+ta}
\exp\left(-\frac{\eta Xta}{32\ell^3 v^{36}}\right)=o(1)
```

by (1) and $a\ge M/2$. Fix successful permutations.

## Words for the final selection

Use the many-label construction of
[21ybv, Theorem 9.3(b), pp. 32–33](https://zenodo.org/records/24820859/files/erdos611_progress.pdf#page=32),
with the full coordinate mask. See also the pairs in Theorem 9.1.
We change the distance and multiplicity, use one system for each
placement and color the names to keep the number of parts bounded.
For every placement set $r=\lfloor a/\ell\rfloor$. Put its first
$\ell r$ blocks in groups of $\ell$ indexed by $1,\ldots,r$, labeling
each group by $\mathbb Z/\ell\mathbb Z$. Call the group indices
coordinates. The fewer than $\ell$ leftover blocks in a placement are
never retained by a word of that placement.

In each placement take $\ell$ sides, numbered $0,\ldots,\ell-1$.
On each side take

```math
q=\left\lfloor\frac{MX}{b^2\ell t\ell^r}\right\rfloor
```

distinct names for each length-$`r`$ word over these labels. By (1),
$\log(t\ell^r)=o(\log X)$ for fixed $b$. Thus $q$ tends to infinity.
The following rules describe conflicts before coloring.

* Distinct names conflict except on different sides of the same
  placement with words at Hamming distance at most
  $d_0=\lfloor r/\ell^2\rfloor$.
* A word retains the $\ell-1$ blocks at each coordinate whose labels
  differ from its letter there. The name conflicts with all grid
  vertices **outside** this union of retained blocks, and none inside it.

Replace each name by $b$ independent copies of colors $1,\ldots,b$.
Realize conflicts with leaves exactly in **equal** colors and conflicts
with guards or between distinct names exactly in **different** colors.
Thus all leaves form an independent part and the nonleaves of each
color form another. The new vertices number
$b\ell t\ell^r q\le MX/b$.

## The minimum size for arbitrary choices of words

Consider any maximal independent set. The selected grid guards alone
dominate at most $16A/b$ leaves per position. We bound the additional
effect of the selected word copies.

If all selected copies use at most one color they can dominate at most
$A/b$ leaves per position. Otherwise two selected copies of different
colors must belong to the same placement, since names in different
placements conflict. Every further copy belongs to that same placement
since it differs in color from at least one of those two.

Within this placement, the sides using at most one color each can
together dominate at most $\ell A/b$ leaves per position.
On **each** side using at least two colors, all selected copies have
one and the same name. Indeed two copies of different colors on that
side must be copies of the same name, and any further copy differs in
color from at least one of them. Between any two such sides we can pick
selected copies of different colors. Hence their words are within
distance $d_0$.

Suppose there is at least one such side. Comparing with one fixed word
among them, there are at most $(\ell-1)d_0\le r/\ell$ coordinates
where they do not all agree. Each remaining coordinate gives $\ell-1$
whole retained blocks of this placement. At their leaf positions these
multicolored sides dominate no leaves at all. If there is no such side
we can use all $M$ positions. In every case the number of selected
leaves is at least

```math
(r-r/\ell)(\ell-1)\left(1-\frac{16+\ell}{b}\right) A .
\tag{2}
```

Indeed, leaves have no edges between them, so maximality forces every
leaf without a selected neighbor into the set.

## Avoiding every small set of pins

Decrease $\xi$ if necessary so $\xi<1/(4b^2\ell)$. Given at most
$\xi MX$ pins on the entire graph, use the property of the grid pins.
For each of at least $t/2$ good placements let $B$ be the coordinates
where at least one block is hit. Then

```math
|B|\le a/(4\ell^3)\le d_0
```

for large $a$. For every word $y$ and every copy number among its $q$
names on side zero, take the tuple with the same copy number and words

```math
y+j\mathbf 1_B\pmod{\ell},\qquad 0\le j<\ell,
```

on the respective sides. The names in the tuple are compatible and
together retain no block at any coordinate in $B$. Elsewhere they
retain exactly $\ell-1$ blocks per coordinate. These tuples are
disjoint in names, since the shift on each side is a bijection.
Over all good placements there are at least
$t\ell^r q/2\ge MX/(4b^2\ell)$ tuples. One of them has **every
color copy of every name** unpinned.

Take all those copies. In each jointly retained block choose a maximal
independent set avoiding its pins. These choices are independent by
separation. They are maximal in the full graph. Indeed every omitted
word name conflicts with a selected name on its own side or in another
placement, and all its colors therefore have selected neighbors.
Every grid vertex outside the joint retention conflicts with at least
one selected name and hence has a selected neighbor of the required
color relation. The retained blocks are internally dominated. Thus
every pin set of the stated size fails.

## Exact order

The order so far lies between $MA$ and

```math
(1+67/b^2)bMX=(1+67/b^2)(1-1/b)n\le n
```

for large $b$. Fill to $n$ by giving one vertex independent twins
in its own part. A maximal independent set uses either all or none of
this twin class, and maximal sets project and lift exactly. Thus $i$
cannot decrease and $\tau$ is unchanged.

For fixed $b$, we have $\ell r/M\ge 1-4/b-o(1)$ as $n$ tends to
infinity. Dividing (2) by $n$, the lower limit is at least

```math
(1-4/b)(1-1/\ell)^2
\left(1-\frac{16+\ell}{b}\right)(1-b^{-10})(1-1/b).
```

This tends to one as $b$ tends to infinity, so fix $b$ large enough for this expression
to exceed $c$ and then take $n$ sufficiently large. The transversal number is
greater than $\xi MX=\xi(1-1/b)n/b$, proving the theorem with
$s=b+1$.
