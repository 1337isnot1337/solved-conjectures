# Replication in rank three via linear families of triples

[Discovery issue #2448](https://github.com/1337isnot1337/solved-conjectures/issues/2448) · [ProofAtlas rank 282](https://www.proofatlas.ai/open-problems/#problem-conforti-cornuejols-packing-implies-mfmc) · 14 December 2026

Let $H$ be a finite clutter of rank at most three with the packing property.
The **link** of a vertex $x$ here is the graph of pairs that form a triple
with $x$. Write $m_x$ for its matching number.

**Partial theorem.** Any of the following conditions implies the max-flow
min-cut property (MFMC) for $H$, for all nonnegative integer capacities.

1. Some set of at most three vertices meets every triple. It need not meet
   any of the shorter edges.
2. Every link has matching number at most three. Here even the number of
   pairwise disjoint triples can be arbitrarily large.
3. The ground set has at most 15 vertices.

**General reduction in rank three.** It suffices to test the weights
obtained by halving the vertex degrees in certain families of triples of
$H$. The family must be linear (two triples share at most one vertex),
have all degrees even, have no nonempty proper subfamily with all degrees
even, and have covering number at least four. It cannot contain three
triples meeting in pairs at three different vertices. In particular, on $n$
vertices it suffices to test integer weights satisfying

```math
0\le w_x\le\min\left\{\left\lfloor m_x/2\right\rfloor,
\left\lfloor (n-4)/6\right\rfloor\right\}
```

for every vertex when $n\ge 4$. A failed test can always be witnessed by
a half-integral optimum fractional packing. This last assertion concerns
the existence of a witness if MFMC fails. It does not assert
half-integrality at every weight.

The main step varies the capacities of two vertices that occur in exactly
the same minimum covers. Every interior integer split fails, while the
two endpoint packings impose disjointness conditions on each other.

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

Suppose $H$ is not MFMC. Pass to a deletion-minimal non-MFMC restriction
$G$ of $H$. We will construct the witness family in $G$.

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

## A linear family of triples

**Both vertices of every equal-label pair have weight one.** In fact
the same mate $B_E$ has cost $t+1-(q-1)$ at the other endpoint
$w^{(q)}$ since it contains $v$ and excludes $u$. The cover value
there is $t$, so $q\le2$. Both original weights were positive.

Fix one equal-label pair $u,v$. Let $S$ be the combined list of the
$2t$ triples in $P_v$ and $P_u$. Each vertex $x$ has degree $2w_x$
in $S$, so assigning one half to each occurrence gives an optimum
fractional packing. Moreover every triple $E$ has a mate containing
$E$ and meeting **every other occurrence** once. Indeed the mate at
the original weights has total incidence $2(t+1)$ on $S$ and the
one triple already contributes three. This proves that $S$ is a
linear family without repetitions.

No nonempty proper subfamily of $S$ has all degrees even. If it did,
its complement would have the same property. Halving the degrees in
each part gives smaller integer weight sums than $3t$. In each part
the half-packing attains half the number of triples, certified by
any original minimum cover, which hits each triple once. Minimality
therefore gives integral packings in both parts. Together they realize
$t$, a contradiction. Equivalently, the incidence rows form a circuit
over the two-element field.

Each of the two triples through $v$ in $P_v$ has both outside vertices
of weight one. If one such vertex appeared in another edge $F$ of
$P_v$, the mate of $F$ would contain both that vertex and $v$ and
would meet the first triple twice. Use saturation in $P_v$ to conclude.
The symmetric assertion holds through $u$ in $P_u$.

Call a vertex heavy if its weight is at least two. Some heavy vertex
exists by the packing property. For any such $h$, the $2w_h$ triples
through $h$ use $4w_h$ distinct other vertices by linearity.
Thus $m_h\ge 2w_h$, and the same link bound holds
for every vertex by linearity. Upon returning from $G$ to $H$,
extend the weights by zero. This preserves the two optima and can
only increase the available link matching numbers.

## No triangle with three different intersections

Suppose three members of $S$ meet in pairs at three distinct vertices.
By linearity their union consists of these three shared vertices
and three private ones. Denote the set of shared vertices by $D$.

For each shared vertex, take an original minimum cover through it.
This cover meets each of the three triples exactly once. Hence it
restricts on their union to that shared vertex and the private vertex
of the opposite triple. These three pairs partition the six vertices.
Every edge of $G$ inside the union has to meet each pair, so has size
three and takes exactly one vertex from each pair.

Restrict $G$ to the six vertices by deletion. The three triples have
empty common intersection, so by the packing property this restriction
contains two disjoint edges. They are complementary transversals of
the three pairs. There are only four complementary pairs of transversals.
Three involve the three original triples, respectively, and are impossible.
Indeed the mate of any one of those triples restricts to precisely that
triple, since it already meets the other two at the shared vertices.
It forbids the complementary edge.

Consequently $D$ itself is an edge. Every original minimum cover hits
$D$ exactly once, since any two of its vertices occur together on one
of the three triples. Thus $D$ has a mate containing it. That mate hits
each of the three original triples at least twice, so its incidence count
on $S$ is at least $2t+3$, exceeding $2(t+1)$. This proves the exclusion.

Fix any vertex $x$. Its $2w_x$ triples have $4w_x$ distinct neighbors
of $x$ in total. Each neighbor occurs on another triple, since its degree
is even. These additional triples avoid $x$ and are all distinct. Indeed
one such triple taking two neighbors would either repeat a pair or form
the triangle just excluded. Therefore

```math
2t\ge 2w_x+4w_x,\qquad w_x\le t/3.
```

In particular $t\ge6$ since a heavy vertex exists. Three vertices
cannot meet every member of $S$. Such a set must include at least two
unit vertices, either $u,v$ themselves or two distinct neighbors of
a missing one of them. Its weight is at most $2+t/3$, strictly less
than the half-packing value $t$.

## Counting independent minimum covers

Let $N$ be the number of vertices of $G$. The $2t$ incidence rows of
$S$ are independent over the reals. Their products with the transposed
matrix of their mates give $J+2I$, the all-ones matrix plus twice the
identity, which is invertible.

Let $b$ be the dimension of the real span of all minimum cover vectors.
The incidence matrix of $S$ sends every such vector to the all-ones
vector. Its kernel thus has dimension at least $b-1$, giving

```math
N\ge 2t+b-1.
```

Choose $b$ minimum covers forming a basis of that span. The label of
each vertex has a nonempty trace on this basis. Otherwise its coordinate
would vanish on every minimum cover. Moreover equal traces imply equal
labels, since the two coordinate functionals agree on the span.

A heavy vertex has a unique label by the equal-label result. Its label
cannot be inclusion-minimal. Thus it properly contains another label,
and the two traces are also properly nested. In particular every heavy
vertex belongs to at least two basis covers.

Suppose $b\le4$. Each member of $S$ meets each basis cover once, so its
three nonempty traces partition the basis. At most one vertex on the
triple can be heavy. Four distinct triples, the two through $u$ and the
two through $v$, have no heavy vertex. If $r$ is the number of heavy
vertices, counting heavy incidences gives

```math
2(3t-N+r)=2\sum_{x:\,w_x\ge2} w_x\le 2t-4.
```

For $r\ge2$ this gives $N\ge2t+4$. For $r=1$ the sole heavy vertex has
weight at most $t/3$, so $N\ge 3t-t/3+1\ge 2t+4$ since $t\ge6$.
When $b\ge5$ the kernel bound already gives the same conclusion.

Thus $n\ge N\ge2t+4\ge16$ and $w_x\le (n-4)/6$. Together with the
link matching bound this proves the stated test. For $n$ below 16
there is no counterexample in rank at most three.

## Scope and checks

The [audit](AUDIT.md) records the author check and a second Codex review.
There was no external refereeing; a [Lean formalization](FORMALIZATION.md), conditional on the idealness theorem, was added later. The proof permits shorter edges. It uses rank three
to force a mate to contain the whole tight edge, and tracks the adjacent
interior weights separately at the two endpoints. In the triangle argument the
packing property is applied to a vertex deletion restriction, without assuming it for
arbitrary subfamilies of edges.

The bounded search on 14 December included the issue and catalogue checks
in [#2448](https://github.com/1337isnot1337/solved-conjectures/issues/2448),
the authors' pages, DataCite, OpenAlex, arXiv and searches for the rank-three
and three-uniform variants. The cover-two theorem above, the
[ten-element result](https://arxiv.org/abs/2606.16543) and the
[uniform case with edge size two below the ground set size](https://arxiv.org/abs/2510.15864)
do not cover the statement here. No claim of exhaustive priority is made.

This proves the reduction and the three sufficient conditions. It leaves open
whether a linear family as above with a vertex of degree at least four
can ever witness failure inside a rank-three clutter with the packing
property. A packing may use edges outside the family. In particular the
packing property of the ambient clutter cannot be applied directly to
the family itself. The unrestricted conjecture also remains open here.
