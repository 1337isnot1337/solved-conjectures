# Replication for rank at most three and a cover of size at most three

[Discovery issue #2448](https://github.com/1337isnot1337/solved-conjectures/issues/2448) · [ProofAtlas rank 282](https://www.proofatlas.ai/open-problems/#problem-conforti-cornuejols-packing-implies-mfmc) · 14 December 2026

**Partial theorem.** Let $H$ be a finite clutter of rank at most three with the
packing property. If some cover has at most three vertices, then $H$ has the
max-flow min-cut property (MFMC). There is no bound on the ground set size
or on the integer capacities.

The argument also gives restrictions on an arbitrary deletion-minimal
counterexample of rank at most three. The main step varies the capacities of
two vertices that occur in exactly the same minimum covers. Every interior
integer split fails, while the two endpoint packings impose disjointness
conditions on each other.

## Conventions and sources

A clutter is a family of pairwise inclusion-incomparable sets called edges.
Rank is maximum edge cardinality. A cover meets every edge. For nonnegative
integer capacities $w$ let $t(w)$ be the minimum weight of a cover and
$p(w)$ the largest number of edges, with repetition, whose vertex loads are
at most $w$. Deletion drops the incident edges. Contraction drops the vertex
from every edge and keeps the inclusion-minimal resulting edges.

The packing property means equality at unit capacities in every minor.
MFMC means equality at all nonnegative integer capacities. We consider
finite optima throughout. The empty family is immediate and a clutter
containing the empty edge has no finite optimum. We use the theorem that
the packing property implies idealness, so the fractional packing optimum
is $t(w)$, also in all minors. See [Cornuéjols, Guenin and Margot, The
Packing Property](https://doi.org/10.1007/PL00011389) and
[Abdi and Schwarcz, Theorem 7 and its consequence](https://arxiv.org/pdf/2606.16543v2).

Conforti and Cornuéjols asked in 1993 whether the packing property implies
MFMC without restrictions. See [Cornuéjols, Conjecture 1.6](https://www.sfu.ca/~mdevos/notes/pack-cover/Cornuejols.pdf)
and [Kashiwabara and Sakuma, Conjecture 1](https://arxiv.org/abs/1210.4753).
[Fischetti, 8 December 2026](https://doi.org/10.5281/zenodo.24968573)
treats rank at most three and covering number at most two. The argument
below includes that case directly. It uses the minimum-weight gap and mate
method of [Abdi and Schwarcz, Lemma 8 and Theorem 14](https://arxiv.org/pdf/2606.16543v2)
and the low-intersection observation of [Fischetti, Lemma 2.2](https://www.dei.unipd.it/~fisch/papers/2026_conforti_cornuejols_rank3.pdf).

## A least gap

Suppose the theorem fails. Pass to a deletion-minimal non-MFMC restriction
$G$ of $H$. A cover restricts to a cover under deletion. We make no such
assumption for contraction.

First consider **any** non-MFMC clutter of rank at most three with the
packing property. Choose a gap $p(w)<t(w)=t$ minimizing the sum of the
capacities. Every positive-capacity vertex is in a minimum cover, since
otherwise decreasing its capacity by one preserves the gap. Thus every
optimal fractional packing saturates every capacity. It also meets each
minimum cover exactly once on each positive edge, by summing the loads
over that cover.

In fact, let $E$ be any edge on positive-capacity vertices meeting all
minimum covers exactly once. There must be a cover $B$ with

```math
w(B)-|E\cap B|\le t-2.
```

Otherwise at $w-\mathbf 1_E$ there is an integral packing of size at least
$t-1$ by minimality, to which we could add $E$. This cover $B$ cannot be
minimum, so rank at most three forces

```math
|E|=3,\qquad E\subseteq B,\qquad w(B)=t+1.
```

Call such a cover a mate of $E$. In particular all edges of an optimal
fractional packing have size three. Summing the saturated loads gives
$w(V)=3t$, where $V$ is the ground set.

**Every one-vertex contraction of $G$ is MFMC.** If a contraction at $x$
had a least gap, its optimum fractional packing would use only triples
by the preceding argument. Every such triple already occurs in the deletion
of $x$, since an edge shortened by contraction has size at most two.
So the deletion admits the same fractional value. An integral packing
of that size in the deletion would yield one in the contraction by
shrinking each edge to a surviving minimal edge. This contradicts MFMC
of the deletion. This argument addresses the possibility that contraction
increases the ordinary covering number.

Now take a least gap of $G$, breaking ties by **maximizing the number of
minimum covers**. All weights are positive by deletion minimality, since
a zero-capacity vertex can be deleted. There is no singleton edge, since
its vertex could then occur in no triple. Nor is there a one-vertex cover
$`\{x\}`$. Indeed contraction of $x$ has cover value at least $t$,
so we could lift $t$ integral edges, using $x$ at most $t\le w_x$ times.
It follows that $t\ge3$. For $t=2$ every vertex in a minimum cover would
have weight one, contradicting the packing property.

## Equal labels and the two endpoint packings

Label each vertex $x$ by the nonempty family $L(x)$ of minimum covers
containing it. Each inclusion-minimal label is shared by at least two
vertices. Otherwise, for a vertex $x$ alone with such a label, every
other vertex belongs to a minimum cover avoiding $x$. Lift $t$ edges
from an integral packing in the contraction at $x$. Each of those covers
forces saturation of all its vertices, so the total load off $x$ is
$3t-w_x$. The edges use at most $3t$ incidences. This leaves at most
$w_x$ at $x$, a contradiction.

Choose any two distinct vertices with $L(u)=L(v)$ and put $q=w_u+w_v$.
Keep all other capacities fixed. Denote by $w^{(j)}$ the split assigning
$j$ to $u$ and $q-j$ to $v$.

**Every interior integer split is a least gap with exactly the original
minimum covers.** To see this, move one unit from $u$ to $v$ starting at
the chosen gap. The cover value stays $t$. All old minimum covers stay
minimum and every other cover loses at most one. Suppose the new vector
admits a packing of size $t$. Every vertex is saturated because the old
minimum covers still cover the ground set. Each packed edge $E$ meets
each old minimum cover exactly once, so it has a mate $B$ at the old
vector. The packing uses at least $3+(t-1)=t+2$ incidences on $B$.
Consequently $v\in B$, $u\notin B$, and all the other packed edges
meet $B$ exactly once. In particular **no packed edge can use the donor**
$u$, since each lies in its own mate. This is impossible if the donor
has positive capacity left. Thus a move staying in the interior gives
another least gap. By the tie break there are no new minimum covers.
Iterating in both directions proves the assertion.

At $j=0$ and $j=q$ the cover value is again $t$ by the same one-step
argument, and integral packings exist by deletion minimality. Write
$P_v$ for the first packing and $P_u$ for the second. All capacities are
saturated and all edges are triples. For each $E$ of $P_v$, at the
adjacent interior split $w^{(1)}$ we have a mate $B_E$ such that

```math
E\cup\{v\}\subseteq B_E,\qquad
u\notin B_E,\qquad w^{(1)}(B_E)=t+1.
```

Every other edge of $P_v$ meets $B_E$ once. The symmetric statement holds
for $P_u$ at $w^{(q-1)}$.

In particular, the $q$ edges through $v$ in $P_v$ use **$`2q`$ distinct
other vertices, all of weight one**. Indeed if a vertex $a$ of one such
edge belonged to any other edge $F$, the mate of $F$ would contain both
$a$ and $v$, contradicting the single intersection with that first edge.
The same holds at $u$ in $P_u$. Thus $B_E$ must hit the $q$ edges through
$u$ in $P_u$ at $q$ distinct unit vertices outside the pair. Counting
these and $v$ gives

```math
t+1\ge (q-1)+q,\qquad q\le (t+2)/2\lt t.
```

In particular no minimum cover has size two. Such a cover contains the
entire class of an inclusion-minimal label (descend from either vertex),
so its two vertices would be an equal-label pair with $q=t$.

## Forcing a small cover to be minimum

Let $K$ be a cover of size at most three. Call a vertex heavy if its
weight is at least two. If $K$ has no heavy vertex, it is minimum since
$t\ge3$. For a heavy $h$ in $K$, choose an inclusion-minimal label
contained in $L(h)$ and let $T_h$ be its whole vertex class. Every
minimum cover through a member of $T_h$ contains $T_h$ and $h$.

Suppose first that some $v\in T_h$ lies outside $K$. Pair it with
another $u\in T_h$. The $q$ edges through $v$ in $P_v$ require $q$
distinct unit vertices of $K$ outside the pair. Hence $q=2$ and $K$
consists of $h$ and two unit vertices. In particular $h$ is outside
the pair. No edge of $P_v$ contains both $v$ and $h$, since an old
minimum cover contains them both. Take a packed edge through $h$.
Its mate contains the triple and $v$, so $t+1\ge w_h+3$. Thus
$w(K)=w_h+2\le t$, as required.

It remains that $T_h$ is contained in $K$ for every heavy $h$ there.
These classes all coincide, since distinct classes are disjoint and
each has at least two vertices. A minimum cover through this common
class contains the class and every heavy vertex of $K$. If that includes
all of $K$, then $K$ is minimum. Otherwise the class is a pair and the
only remaining vertex of $K$ has weight one. Now $w(K)=q+1\le t$ by
the strict bound above. Again $K$ is minimum.

## Comparing the endpoints on three vertices

We must now have $`K=\{u,v,h\}`$ minimum, with an equal-label pair
$u,v$ obtained by descending to a minimal label. Put $k=w_h=t-q$.
The packing $P_v$ has $q$ edges through $v$ and $k$ through $h$,
each meeting $K$ just once. For an edge $`E=\{h,a,b\}`$ of $P_v$, its
mate contains $h,a,b,v$. At the adjacent split these vertices already
cost at least $k+2+q-1=t+1$. Hence $a,b$ have weight one and

```math
B_E=\{h,a,b,v\}.
```

The $q$ edges through $u$ in $P_u$ avoid $h,v$, so must meet this cover
at $a,b$. Their outside vertices are distinct. Thus $q=2$, and both
$a,b$ occur on those two edges. As $E$ ranges over the $k$ edges through
$h$, the resulting $2k$ vertices are distinct by unit capacity. They
lie among the four outside vertices of the two edges through $u$ in
$P_u$. Hence $k\le2$.

All vertices outside $K$ have weight one by saturation in $P_v$ and the
two unit-vertex conclusions. If $k=1$, all capacities are one, an
impossibility. If $k=2$, write $X$ for the four outside vertices on the
$h$ edges of $P_v$ and $Y$ for those on the $v$ edges. These are disjoint
and exhaust the outside vertices. We just proved that the $u$ edges of
$P_u$ use precisely $X$, so its $h$ edges use precisely $Y$.

On $`X\cup\{h,u\}`$, take the two $h$ edges from $P_v$ and the two
$u$ edges from $P_u$, each with coefficient one half. This gives a
unit-capacity fractional packing of value two. Every cover of this
deletion restriction has size at least two, so the packing property
gives two disjoint edges there. The same argument on
$`Y\cup\{h,v\}`$ gives two more. The restrictions share only $h$,
of capacity two. Together the four edges realize $t=4$, the final
contradiction.

## Scope and checks

This is a written argument with a self-check, without independent review
or Lean verification. The proof permits shorter edges. It uses rank three
to force a mate to contain the whole tight edge, and tracks the adjacent
interior weights separately at the two endpoints. In the last step the
packing property is applied to vertex deletions, without assuming it for
arbitrary subfamilies of edges.

The bounded search on 14 December included the issue and catalogue checks
in [#2448](https://github.com/1337isnot1337/solved-conjectures/issues/2448),
the authors' pages, DataCite, OpenAlex, arXiv and searches for the rank-three
and three-uniform variants. The cover-two theorem above, the
[ten-element result](https://arxiv.org/abs/2606.16543) and the
[uniform case with edge size two below the ground set size](https://arxiv.org/abs/2510.15864)
do not cover the statement here. No claim of exhaustive priority is made.

For a larger minimum cover the mate of an edge through $h$ may have
additional vertices, so the argument trapping both outside vertices
in the opposite packing no longer follows. The unrestricted replication
conjecture remains open in this work.
