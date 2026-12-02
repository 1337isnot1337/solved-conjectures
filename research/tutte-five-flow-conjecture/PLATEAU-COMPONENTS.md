# One-zero sections: exact census and transport criterion

**November 29, 2026.** The complete census below resolves the finite
12-vertex control in [REPAIR-GAP.md](REPAIR-GAP.md). It does not prove
the universal exchange statement or Tutte's conjecture.

## Complete census

The graph and initial flow are specified in [residual_repair.py](residual_repair.py).
The [plateau checker](plateau_components.py) enumerates its entire
$5^7=78,125$-element flow space using seven free chord coordinates.
It retains exactly the flows with at most one zero and joins two states
when their difference is a nonzero constant flow around a simple cycle.
All arithmetic is exact. A second cycle enumeration, from all $2^7$
binary flows, independently checks the 91 simple-cycle supports used.

| Quantity | Exact value |
| --- | ---: |
| Nowhere-zero states | 576 |
| Exactly-one-zero states | 4,848 |
| Connected components among the 5,424 retained states | 1 |
| Undirected reconfiguration edges | 175,156 |
| States at distance 0 from a nowhere-zero state | 576 |
| States at distance 1 | 4,840 |
| States at distance 2 | 8 |

The initial strict-repair trap has the following two-step repair, using
zero-based edge indices from the checker. A signed pair $(i,s)$ means
adding $sc$ to edge $i$.

1. Add $c=4$ around
   $((3,1),(6,1),(17,1),(12,-1),(11,1),(4,-1))$.
   The zero moves from edge 17 to edge 6; the new flow is
   $(2,1,2,1,3,1,0,1,3,4,3,3,4,2,1,4,3,4)$.
2. Add $c=2$ around
   $((3,1),(6,1),(15,-1),(14,-1),(10,-1),(9,1),(4,-1))$.
   The result is the nowhere-zero flow
   $(2,1,2,3,1,1,2,1,3,1,1,3,4,2,4,2,3,4)$.

```sh
python3 research/tutte-five-flow-conjecture/plateau_components.py
```

## Exact zero-transport criterion

Let $f$ be a flow with its unique zero on $e=uv$, and fix
$`c\in\mathbb F_5^*`$. Delete $e$ and form the residual digraph $D_c$:
the traversal $x\to y$ of an edge $a$ is permitted precisely when
its outward flow value $f(xy)$ satisfies $f(xy)+c\ne0$.
Let $R$ be the vertices reachable from $u$ in $D_c$, and let $T$ be
the vertices from which $v$ is reachable. Suppose that $v\notin R$,
so that no strict repair using this increment exists. Then $R\cap T$
is empty.

**Lemma.** For a nonzero edge $a$, a cycle change using increment $c$
on a path from $u$ to $v$, closed by $e$ backwards, transports the
unique zero from $e$ to $a$ if and only if some orientation $x\to y$
of $a$ has $x\in R$ and $y\in T$.

**Proof.** If $a=xy$ connects $R$ to $T$, the traversal $x\to y$
is forbidden; otherwise $y$ would belong to $R$. Thus
$f(xy)=-c$. Choose simple permitted paths from $u$ to $x$ and from
$y$ to $v$. They lie in $R$ and $T$, respectively, and hence are
vertex-disjoint. Together with $a$ and $e$ they form a simple cycle.
Adding $c$ along the resulting path from $u$ to $v$ makes only $a$ zero,
and changes the value on $e$ from zero to a nonzero value.
Conversely, a cycle change transporting the zero to $a$ has all its
path traversals except $a$ permitted. Its prefix reaches the tail of
$a$ from $u$, and its suffix reaches $v$ from the head of $a$, giving
the required membership in $R$ and $T$. $\square$

If $R\cup T=V(G)$, every nonzero edge in $\delta(R)$ is therefore
a possible destination for the zero. The cut calculation in
[REPAIR-GAP.md](REPAIR-GAP.md) gives
$|\delta(R)|\equiv1\pmod5$. Bridgelessness implies at least five
such destinations. The checker verifies that each of the eight
distance-two traps has $R\cup T=V(G)$ and exactly five destinations
for every nonzero increment.

## Two disjoint fans give a two-step repair

Retain the one-zero flow, increment $c$, and assumption that $v$ is
not reachable from $u$ in $D_c$. Define $A_2$ to contain $u$ and every
vertex reachable from $u$ by two edge-disjoint directed paths in $D_c$.
Define $B_2$ dually to contain $v$ and every vertex with two such paths
to $v$. The paths can be chosen disjoint in underlying edges:
from a two-unit integral flow with unit capacity on each directed arc,
cancel opposite uses of every bidirected edge, discard directed cycles,
and decompose again into two paths. This preserves the two-unit value
and makes their underlying edge sets disjoint.

**Lemma.** If an edge $h=ab$ of $G-e$ joins $`a\in A_2`$ to
$`b\in B_2`$, two cycle changes give a nowhere-zero flow, passing
through a flow whose only zero is on $h$.

**Proof.** Choose the two paths $`P_1,P_2:u\to a`$ and
$`Q_1,Q_2:b\to v`$. For $a=u$ or $b=v$, use two empty paths
for the corresponding pair. No $P_i$ shares a vertex with any $Q_j$:
their prefix and suffix would otherwise give a directed $`u`$--$`v`$
walk in $D_c$. The traversal $`a\to b`$ is forbidden for the same
reason, so $f(ab)=-c$. The edge $h$ lies on none of the four paths.

For $`i=1,2`$, form the cycle

```math
C_i=P_i+(a\to b\text{ along }h)+Q_i+(v\to u\text{ along }e).
```

First add $c$ along $C_1$. Every path edge stays nonzero by its
$D_c$ admissibility; $h$ becomes zero, and the value on $e$, oriented
$`u\to v`$, becomes $-c$. Next add $c$ along $C_2$. Its path edges
were unchanged by the first move, since the two fans have disjoint
underlying edges within each pair and disjoint vertices across pairs.
They therefore stay nonzero. The value on $h$, oriented $`a\to b`$,
becomes $c$, while the value on $e$ becomes $-2c\ne0$ in
$`\mathbb F_5`$. Both changes preserve flow conservation.

The same argument covers either empty fan. If $a=u$ and $b=v$, the
edge $h$ is parallel to $e$ and each $C_i$ is their two-edge cycle;
the successive values are again $`(f(h),f(e))=(0,-c)`$ and
$`(c,-2c)`$. $\square$

Thus an unrepairable one-zero section has no edge between $A_2$ and
$B_2$. The lemma supplies an explicit overlap with a nowhere-zero
tensor section when a connector exists. It does not prove that such
a connector must exist, or that changing the increment or the current
flow will produce one.

On November 29, 2026, the coordinating agent and the 3-flow research
agent independently reviewed this lemma and its endpoint cases.
No new computational validation was needed or claimed; this is a
written-proof agent review, not external peer review or Lean verification.

## Strict circular flows generate the integral cycle lattice

Fix an orientation of a finite graph $H$, and let $`Z_1(H;\mathbb Z)`$
be its lattice of integer circulations. Loops and parallel edges are
allowed. Here a bounded positive integer $q$-flow has every edge value
in $`\{1,\ldots,q-1\}`$.

**Lemma.** Let $`q\ge3`$ be an integer. If this orientation admits a real
circulation $g$ with $`1\lt g(e)\lt q-1`$ on every edge, then its bounded
positive integer $q$-flows generate $`Z_1(H;\mathbb Z)`$. In fact, differences
of such flows already generate the lattice. Consequently their reductions
generate the flow module over $`\mathbb Z/q\mathbb Z`$.

**Proof.** First choose an integer circulation $f$ in the closed box
$`[1,q-1]^{E(H)}`$. This is the usual integral circulation property, which
also has a direct rounding proof here: the edges with noninteger values
in any feasible real circulation cannot have a vertex of degree one.
They therefore contain an undirected cycle. Adjust around that cycle
until an edge becomes integral, without crossing the nearest integer
on any adjusted edge. Repeating removes all noninteger edges and stays
in the closed box. A noninteger loop can be rounded independently.

Form the capacity residual digraph $R_f$. An edge in the fixed orientation
has a forward arc if $`f(e)\lt q-1`$ and a backward arc if $`f(e)>1`$.
The circulation $g-f$ gives a strictly positive amount on every edge
having just one residual direction. On an edge having both directions,
represent its signed value in one direction and add an equal positive
amount in both directions. This produces a real circulation strictly
positive on every residual arc. Hence every residual arc belongs to a
directed cycle. Summing one such cycle for each arc gives a strictly
positive **integer** residual circulation $p$.

Let $`z\in Z_1(H;\mathbb Z)`$ be arbitrary. Choose one residual arc for
each original edge, and lift $z$ to an integer residual circulation $x$
on those arcs, allowing negative coefficients when necessary. For a
sufficiently large integer $M$, both $x+Mp$ and $Mp$ are nonnegative
integer circulations. Decompose each into directed simple cycles,
including loops. Subtracting the decompositions expresses $z$ as an
integer combination of their projections to the original edges.

For every such directed simple cycle $C$, its signed projection $\bar C$
satisfies

```math
f+\bar C\in[1,q-1]^{E(H)}\cap Z_1(H;\mathbb Z).
```

Indeed, each forward or backward use is permitted by its residual
capacity. A two-arc cycle using opposite directions of the same
underlying edge projects to zero; every other simple cycle uses each
underlying edge at most once. Thus $`\bar C=(f+\bar C)-f`$ is a difference
of bounded positive integer $q$-flows, proving integral generation.
Reduction modulo $q$ gives the final assertion: an integer fundamental
cycle basis reduces to a generating set for the entire flow module.
$\square$

For a nonempty graph, such an orientation exists if and only if the
circular flow number is less than $q$: a real circulation with values
in $`[1,r-1]`$ for $`r\lt q`$
can be scaled slightly upward to lie strictly between $1$ and $q-1$.
Conversely, divide a strict circulation by its minimum edge value.
The lemma asserts lattice generation, not that a subset of the bounded
flows forms a unimodular basis. The related question of bounded
nowhere-zero bases for incidence-matrix nullspaces is studied by
[Akbari, Ghodrati and Shahriari, *Linear and Multilinear Algebra* 68
(2020), 1642–1654](https://doi.org/10.1080/03081087.2018.1552916).
This is related background, not an assertion that the lattice-generation
argument resolves their basis problem or establishes the modulo-five
span statement at circular flow number exactly five.

### Every minimal-counterexample contraction has circular flow number five

Let $G$ be a hypothetical smallest bridgeless counterexample to Tutte's
5-flow conjecture, reduced to a cubic graph, and let $`e=uv`$ be any edge.
The bridgeless contraction $`H=G/e`$, retaining any loops, admits a
nowhere-zero 5-flow by minimality. On its cycle space, define $\ell$ to
be the signed sum of the two outward incidences that came from $u$
after deleting $e$.

Every nowhere-zero $`\mathbb F_5`$-flow on $H$ satisfies $`\ell=0`$:
otherwise splitting the contracted vertex and assigning $e$ the value
$`-\ell`$, oriented from $u$ to $v$, would give a nowhere-zero flow on
$G$. However, $\ell$ is not zero on the cycle space. Since $G-e$ is
connected, a simple path from $u$ to $v$ becomes a cycle after
contraction, and its signed vector has $`\ell=1`$.

If $H$ had circular flow number less than five, the lemma would imply
that its bounded integer 5-flows generate its integral cycle lattice.
Their values under $\ell$ are all divisible by five, contradicting the
cycle with $`\ell=1`$. Since $H$ already has a nowhere-zero integer
5-flow, its circular flow number is therefore **exactly five**. This
conclusion applies to every edge $e$; it does not exclude that remaining
critical case.

### The residual component at the contracted vertex

There is also an exact statement for every one-zero section of such a
counterexample. Let $f$ have its only zero on $`e=uv`$, fix
$`c\in\mathbb F_5^*`$, and form $D_c$ on $G-e$ as above. The vertices
$u$ and $v$ are incomparable in $D_c$: a permitted path in either
direction, closed by $e$, would repair the zero. Let $U$ and $V$ be
their respective strongly connected components.

Identify $u$ and $v$ to form the residual digraph on $H$. Its strongly
connected component containing the contracted vertex is precisely

```math
(U\sqcup V)/(u\sim v).
```

To see this, split any closed walk through the contracted vertex into
excursions between successive visits. An excursion lifted to $G-e$
cannot join $u$ to $v$ or $v$ to $u$, by incomparability. Each excursion
therefore stays in $U$ or in $V$. Conversely, those two components
become strongly connected after their roots are identified. There is
no edge of $G-e$ between $U$ and $V$: every nonzero edge has at least
one permitted residual direction, and such an edge would make the
roots comparable.

Thus the root component is a wedge of the two components. The contracted
vertex is a cutvertex of this component when both $`U\setminus\{u\}`$ and
$`V\setminus\{v\}`$ are nonempty; one of these sets can be empty.
Neither side is proved to be acyclic. The connectivity of the whole
graph does not alone exclude this component structure, since other
residual components can supply the remaining physical connections.

On November 29, 2026, the coordinating agent and the 3-flow research
agent independently reviewed the integral-generation proof, contraction
corollary and residual-component statement. This is a written-proof
agent review, not external peer review or Lean verification; no new
computational validation was needed or claimed.

## Alternative cubic splittings give exact-five snarks

The four-port tensor adds a structural consequence to the contraction
statement. Let $G$ be a hypothetical smallest counterexample as above,
and write the neighbors of the ends of $`e=uv`$ as
$`N_G(u)=\{v,a,b\}`$ and $`N_G(v)=\{u,c,d\}`$. Delete $u,v$, retaining
four ports numbered $`1,2,3,4`$ toward $`a,b,c,d`$, respectively. A port
value is directed into this outside fragment. The
[four-port zero-pairing classification](ARITHMETIC-CHANNELS.md#complete-classification-of-nonnegative-orthogonal-pairs),
as applied in [the path-face argument](GRAPHIC-PATH-FACE.md), gives its
extension-count tensor as

```math
X(x_1,x_2,x_3,x_4)
=c_e\mathbf1[x_1+x_2=0]\mathbf1[x_3+x_4=0],
\qquad c_e>0.
```

Nonvanishing follows from a nowhere-zero flow on $G/e$, and zero pairing
with the original two-vertex closure follows from the absence of a
nowhere-zero flow on $G$.

The original cubic splitting uses port pairs $`12\mid34`$. Let $J_1,J_2$
be the two alternative splittings, using $`13\mid24`$ and $`14\mid23`$.
Each adds two cubic vertices joined by a new central edge, so both have
the same order as $G$ and contract to $G/e$.

**Proposition.** Both $J_1$ and $J_2$ admit nowhere-zero 5-flows and have
circular flow number exactly five. They are cyclically 5-edge-connected
and have girth at least $`g(G)-1`$, hence at least eleven under the
[cited minimal-counterexample girth bound](README.md#target-and-sources).
Every nowhere-zero $`\mathbb F_5`$-flow on either alternative splitting
still satisfies the two original opposite-pair relations
$`x_1+x_2=x_3+x_4=0`$.

**Flow and rigidity proof.** The boundary $`(1,-1,2,-2)`$ has a positive
extension count $c_e$. Its pair sums for the two alternative splittings
are $`\pm3`$ and $`\pm1`$, respectively. Assigning the negative of the
appropriate pair sum to the central edge extends this same outside
flow to a nowhere-zero flow on each splitting. Conversely, the
restriction of any nowhere-zero flow on either graph belongs to the
support of $X$, proving the two inherited relations.

Contracting an edge cannot increase circular flow number: simply retain
the other values and sum conservation at its two ends. The preceding
contraction result therefore gives

```math
5=\phi_c(G/e)\le\phi_c(J_i)\le5
\qquad(i=1,2).
```

It remains to justify the connectivity and girth assertions; these use
only the graph structure, not the flow counts.

**Splitting lemma.** If a cubic graph $G$ is cyclically 6-edge-connected
and has girth $`g\ge6`$, both alternative cubic splittings of $G/e$ are
cyclically 5-edge-connected and have girth at least $g-1$.

**Proof.** It suffices to consider the splitting $J$ obtained by replacing
$`ub,vc`$ by $`vb,uc`$, keeping $`uv,ua,vd`$. The common contraction
$`G/e=J/e`$ has girth at least $g-1$: a cycle through its contracted
vertex lifts to a cycle in $G$ with at most one additional edge. Every
cycle of $J$ projects to a closed trail containing a cycle in this
contraction. Consequently $`g(J)\ge g-1\ge5`$.

Suppose a shore $S$ has cycles on both sides in $J$ and
$`\lvert\delta_J(S)\rvert\le4`$. If $u,v$ are on the same side, the
cut size is unchanged from $G$. Contracting $uv$ preserves the cycle
rank on that shore and produces the same induced graph from $G$ and
$J$; the other shore is unchanged. Both shores in $G$ are therefore
cyclic, contrary to its cyclic connectivity.

Otherwise take $`u\in S`$ and $`v\notin S`$. Directly comparing the two
changed edges gives

```math
\lvert\delta_G(S)\rvert-\lvert\delta_J(S)\rvert
=2\bigl(\mathbf1[c\in S]-\mathbf1[b\in S]\bigr).
```

In particular $`\lvert\delta_G(S)\rvert\le6`$. If both shores in $G$
are cyclic, the only remaining case has cut sizes six and four, with
$`c\in S`$ and $`b\notin S`$. The vertex $u$ then has at most one
neighbor in $S$. Moving it to the other shore preserves a cycle on
each side and reduces the cut size to at most five, again a
contradiction.

Thus some shore, say $A$, is a forest in $G$. Since $G$ is cubic,

```math
\lvert\delta_G(A)\rvert
=\lvert A\rvert+2\,\mathop{\mathrm{comp}}(G[A]).
```

It follows that $`\lvert A\rvert\le4`$. The same vertex set cannot
contain a cycle in $J$, whose girth is at least five. This contradicts
the choice of $S$ and proves the splitting lemma. The argument also
excludes a disconnected $J$: each nonempty cubic component contains a
cycle, giving a forbidden cyclic cut of size zero. $\square$

These alternative graphs have no two-edge cut. Indeed, a nonempty
forest shore in a cubic graph has boundary at least three; a cut of
size at most two would therefore be cyclic on both sides. The inherited
opposite-pair relations consequently do not arise from a two-edge cut.
They are deterministic relations between the two original port pairs
in every nowhere-zero flow on these already-flowable cubic graphs.
Circular flow number five excludes a nowhere-zero 4-flow, so these
simple bridgeless cubic graphs are snarks.

Goedgebeur, Mattiolo and Mazzuoccolo ask whether the Petersen graph is
the only cyclically 5-edge-connected snark with circular flow number
five ([*A unified approach to construct snarks with circular flow
number 5*, Problem 6.3](https://iris.univr.it/retrieve/e14ff6e5-6973-0209-e053-6605fe0ad24c/circular_flow_5_submissionJGT.pdf)).
An affirmative answer would exclude the alternative splittings above,
whose girth is at least eleven, and would therefore imply Tutte's
5-flow conjecture. That published question remains an open conditional
target here. This reduction neither proves it nor rules out the
inherited deterministic relations in a connected graphic tensor.

On November 29, 2026, the coordinating agent and the 3-flow research
agent independently reviewed the alternative-splitting proof, including
both flow extensions, the inherited pair relations, the circular-flow
equality, the girth and cut arguments, and the conditional implication
from the published Petersen-only question to Tutte's conjecture. This is a written-proof agent
review, not external peer review or Lean verification; no new
computational validation was needed or claimed.

## Cross smoothing gives a smaller rigid exact-five graph

The same pure four-port tensor also gives a graph with two fewer
vertices. Retain the preceding notation and put

```math
H=G-\{u,v\},\qquad
K_1=H+ac+bd,\qquad K_2=H+ad+bc.
```

The two edges added in either graph replace the four ports directly;
no new vertices are added.

**Proposition.** If $`G`$ is a hypothetical smallest counterexample of
order $`n`$, both $`K_1,K_2`$ have exactly $`4c_e`$ nowhere-zero
$`\mathbb F_5`$-flows and circular flow number exactly five. In each
graph its two added edges can be oriented so that their values agree
in every such flow. At least one of these graphs is a cyclically
5-edge-connected snark on $`n-2`$ vertices, of girth at least
$`g(G)-2\ge10`$. The equal-edge relation is not explained by a
two-edge cut.

The connectivity assertion follows from the following graph lemma,
which does not assume any flow obstruction.

**Cross-smoothing lemma.** Let $`G`$ be a connected cubic graph that is
cyclically 6-edge-connected and has girth $`g\ge11`$. For every edge
$`uv`$, the two cross smoothings above are connected simple cubic
graphs of girth at least $`g-2`$. At least one is cyclically
5-edge-connected.

**Connectedness and girth.** The girth hypothesis makes $`a,b,c,d`$
distinct. Every vertex of $`H`$ has degree two or three. Thus every
component of $`H`$ contains a cycle. If there were more than one
component, a component would have a cut of size at most four in $`G`$,
with cycles on both sides, contrary to cyclic connectivity six.
Therefore $`H`$, and hence both smoothings, are connected.

Every path in $`H`$ between distinct ports has length at least $`g-3`$:
adjoining its path through $`u,v`$ gives a cycle of $`G`$, and that
additional path has length two or three. A cycle of $`K_i`$ using no
added edge has length at least $`g`$. One using exactly one added edge
has length at least $`g-2`$. A cycle using both added edges consists
of two such paths in $`H`$ and the two added edges, so has length at
least $`2g-4`$. This proves the girth bound and also excludes loops
or parallel edges in the smoothings.

**The only possible small cyclic cuts.** Consider a shore
$`S\subseteq V(H)`$ that has cycles on both sides in $`K_i`$, with
$`\lvert\delta_{K_i}(S)\rvert\le4`$, and write
$`h=\lvert\delta_H(S)\rvert`$. Place $`u,v`$ on the two sides so
as to minimize the additional cut contribution in $`G`$. That
contribution is zero when $`S`$ contains zero or four ports, one when
it contains one or three ports, one for the partition
$`ab\mid cd`$, and two for either crossed partition.

The matching added in $`K_i`$ contributes zero, one or two crossing
edges. Comparing these contributions shows that the optimized cut
in $`G`$ has size at most four, except when $`S`$ separates precisely
the two matched pairs of $`K_i`$. In that exceptional case its size
is $`h+2\le6`$.

Both optimized shores in $`G`$ must contain cycles. Indeed, if an
optimized shore $`A`$ were a forest, the cubic degree identity would
give

```math
\lvert A\rvert
=\lvert\delta_G(A)\rvert
 -2\,\mathop{\mathrm{comp}}(G[A])\le4.
```

The corresponding shore in $`K_i`$ has at most $`\lvert A\rvert`$
vertices and could not contain a cycle, since $`g(K_i)\ge g-2\ge9`$.
Cyclic connectivity six now leaves only the exceptional case:
$`h=4`$, and the added matching lies entirely within the two shores.
Moreover, both shores are cyclic already in $`H`$. An $`H`$-forest
shore has two ports and would satisfy

```math
\lvert S\rvert=h+2
 -2\,\mathop{\mathrm{comp}}(H[S])\le4,
```

again too small for a cycle in $`K_i`$.

**Two exceptional cuts cannot coexist.** Suppose both smoothings have
such a cyclic four-edge cut. Choose their shores $`S,T`$ so that
$`S`$ contains $`a,c`$ and $`T`$ contains $`a,d`$. Their four
nonempty corners

```math
P=S\cap T,\quad Q=S\setminus T,\quad
R=T\setminus S,\quad U=V(H)\setminus(S\cup T)
```

contain exactly the ports $`a,c,d,b`$, respectively. Let
$`x,y,z,t,r,s`$ count the edges between the corner pairs
$`PQ,PR,PU,QR,QU,RU`$, in that order. The two cuts give

```math
y+z+t+r=4=x+z+t+s.
```

Consequently the sums of the opposite corner boundaries are

```math
\lvert\delta_H(P)\rvert+\lvert\delta_H(U)\rvert=8-2t,
\qquad
\lvert\delta_H(Q)\rvert+\lvert\delta_H(R)\rvert=8-2z.
```

A cyclic corner has $`H`$-boundary at least five: it has exactly one
port, and its complement contains one of the cyclic $`H`$ shores
already identified. Cyclic connectivity six in $`G`$ applies. Hence
each opposite pair has a forest corner. Two of the forest corners
are adjacent; relabel them $`P,Q`$ for the following count. Their
union is a cyclic shore of one of the two four-edge cuts.

Let $`d=\mathop{\mathrm{comp}}(H[P])+
\mathop{\mathrm{comp}}(H[Q])\ge2`$, and let $`x`$ now denote the
number of edges between these adjacent corners. Those edges belong
to the other four-edge cut, so $`x\le4`$. Applying the cubic degree
identity separately to the two forests, each with one port, gives

```math
\lvert P\rvert+\lvert Q\rvert
=\lvert\delta_H(P)\rvert+\lvert\delta_H(Q)\rvert-2d+2
=6+2x-2d\le10.
```

Their union cannot contain a cycle of $`H\subseteq G`$, whose girth
is at least eleven. This contradiction proves the lemma. In
particular, the chosen cyclically 5-edge-connected smoothing has no
cut of size one or two: a nonempty forest shore in a cubic graph has
boundary at least three. It is therefore bridgeless. $\square$

**Flow count and exact circular value.** Closing the pure tensor
$`X=c_eD_{12\mid34}`$ by either crossed matching leaves exactly four
boundary assignments: the original opposite-pair relations and the
matching relations determine all four nonzero values from one value.
Each assignment has $`c_e`$ extensions. This proves the count
$`4c_e>0`$ and the equal-value relation on the two added edges, with
suitable fixed orientations. In particular both smoothings are
bridgeless, independently of the cyclic-connectivity conclusion.

Write the added edges as $`p,q`$ and the relation as $`f(p)-f(q)=0`$.
It is a genuinely nonzero functional on the integral cycle lattice:
since $`H=K_i-\{p,q\}`$ is connected, a path in $`H`$ between the
ends of $`p`$, together with $`p`$, is an integral cycle on which the
functional is one after choosing its orientation. If
$`\phi_c(K_i)<5`$, the
[integral-generation lemma](#strict-circular-flows-generate-the-integral-cycle-lattice)
would make the reductions of bounded nowhere-zero integer 5-flows
span the entire cycle space modulo five. Their common equal-edge
relation contradicts that primitive cycle. Therefore both circular
flow numbers are exactly five. The chosen cyclically 5-edge-connected
graph is consequently a snark.

**The condition needed for another reduction.** All-flow pair
rigidity alone is weaker than the pure tensor used above. In the
four-port space, write $`S`$ for the total-zero indicator and
$`D_1,D_2,D_3`$ for the three opposite-pair indicators. Suppose a
fragment is closed by the matching $`D_i`$, the closure has a flow,
and every flow also satisfies $`D_j`$, where $`i\ne j`$. Its
nonnegative invariant tensor necessarily has the form

```math
X=cD_j+b(S-D_i),\qquad c>0,\quad b\ge0.
```

To see this, start with the four-port expansion
$`bS+c_iD_i+c_jD_j+c_kD_k`$. Vanishing on the states belonging to
$`D_i`$ alone gives $`c_i=-b`$. Vanishing on
$`D_i\cap D_k`$ gives $`c_k=0`$, while the positive closure gives
$`c_j=c>0`$. On a state in none of the three pairings the value is
$`b\ge0`$. Conversely the displayed form is nonnegative and has
exactly the required support after closing by $`D_i`$.

The original counterexample supplies the stronger condition $`b=0`$.
An iterative smoothing argument must preserve that condition, or
another sufficient obstruction invariant; preservation of the
equal-edge relation alone does not do so. No iteration, uniform size
bound or cutwidth bound follows from this one-step reduction.

Cyclic-connectivity-preserving graph reductions and generation are
studied in [McCuaig's edge reductions](https://doi.org/10.1016/0095-8956(92)90004-H),
[Robertson--Seymour--Thomas's generation theorem](https://arxiv.org/pdf/1503.02298v2),
and [Nedela--Škoviera's edge-elimination theorem](https://doi.org/10.1016/j.jctb.2022.01.007).
The application here specifies the two crossed pairings and retains
their flow-count and rigidity information. It is recorded as a
supporting reduction, without a general graph-generation novelty claim.

On November 29, 2026, the coordinating agent and the 3-flow research
agent independently reviewed this saved proof and its README scope.
The reviews checked all cut placements, the two crossing cuts and
forest-corner count, the exact flow counts, the primitive cycle
functional, and the residual tensor family governing iteration. This
is written-proof agent review, not external peer review or Lean
verification; no numerical tests were needed for this symbolic addition.

## Residual certificates in the actual cross-smoothed core

The original counterexample strengthens the
[residual-component certificate](TENSOR-SECTIONS.md#residual-components-give-conditional-cut-certificates):
a residual SCC containing a nontrivial directed cycle through a mark has
at least ten boundary edges even when it is neither a source nor a sink. This is a conditional
structural consequence, not a further smoothing rule.

Retain the actual construction $`H=G-\{u,v\}`$ and choose the cyclically
five-connected smoothing $`K=H+ac+bd`$, relabelling $`c,d`$ if needed.
Orient $`p=a\to c`$ and $`q=d\to b`$, so every nowhere-zero five-flow
has $`f(p)=f(q)`$. For each fixed $`A\ne0`$, the fibre $`f(p)=A`$
contains exactly $`c_e`$ flows, corresponding to the original boundary
$`(-A,A,A,-A)`$.

**A general endpoint count.** In any flowable cubic graph, deleting a
cubic vertex gives a positive constant multiple of the three-port
total-zero tensor: its partition expansion has no other nonzero term.
Fixing an incident outward value $`A`$ therefore leaves three equally
counted ordered triples,

```math
(A,A,3A),\qquad(A,2A,2A),\qquad(A,3A,A).
```

Exactly one makes that edge the minority edge. In the fixed fibre of
$`K`$, each endpoint makes $`p`$ minority in exactly $`c_e/3`$ flows.
The union bound consequently leaves at least $`c_e/3`$ flows in which
$`p`$ is a majority edge at both endpoints. No independence of these
events is assumed. This count is an application of the established
three-port tensor, not an additional classification unique to the
pure four-port face.

**Restoring the original vertices removes terminality.** Fix a flow
and any nonzero increment $`h`$. In its residual digraph $`D_h`$, a
nontrivial directed simple cycle has physical signed projection $`z`$.
Rigidity of the changed flow gives $`z_p=z_q`$ modulo five, hence as
integers, since both coordinates belong to $`\{0,1,-1\}`$. Opposite
arcs of one bidirected edge project to zero.

If such a cycle uses $`p`$, both marks belong to one SCC $`S`$.
The saved integer directed-cycle span makes $`z_p-z_q`$ vanish on
the full integer circulation lattice of $`K[S]`$. Neither mark is
a bridge there, so they form an internal two-edge bond. Its two
connected regions $`S_1,S_2`$ contain $`\{a,b\}`$ and
$`\{c,d\}`$, respectively: the chosen marked orientations cross
the bond in opposite directions.

Let $`M_i`$ count edges from $`S_i`$ to $`V(K)\setminus S`$.
In the original graph $`G`$,

```math
|\delta_G(S_1\cup\{u\})|=M_1+1,
\qquad |\delta_G(S_2\cup\{v\})|=M_2+1.
```

Each restored shore contains a cycle: a path joining its two ports
inside $`S_i`$, together with the two old spokes, supplies one.
Its complement contains the cycle supplied by the other region.
Cyclic six-connectivity of $`G`$ thus gives

```math
M_1\ge5,\qquad M_2\ge5,\qquad |\delta_K(S)|\ge10.
```

This uses the original $`G`$ and its port assignment; it does not
automatically survive further rigid-pair reductions. The SCC need
not be terminal. Its external edges have values $`h`$ in their
single permitted directions, and conservation on each bond region
gives $`\mathrm{out}_i-\mathrm{in}_i\equiv0\pmod5`$. At equality
$`M_1=M_2=5`$, each region's external arcs are uniformly directed,
but the two regions may have opposite directions.

**A large-boundary alternative.** Choose a fibre flow in which $`p`$
is majority at both endpoints and take $`h=2A`$. If a nontrivial
$`p`$-forward cycle exists, the preceding SCC has boundary at least
ten. Otherwise delete only the reverse-$`p`$ arc and take the set
reachable from its forward head. Its tail is unreachable; all other
boundary edges carry $`2A`$ inward, and the bidirected $`q`$ cannot
cross. Conservation gives a cut of size $`1+k`$ with
$`A+2Ak=0`$, hence $`k\equiv2\pmod5`$. A size-three cut would
isolate an endpoint of $`p`$ and make it minority there. The chosen
flow excludes both such cases, so this anchored cut has size at least
eight. Neither alternative supplies a replacement preserving the
pure four-port tensor, a bound on core order, or general nonvanishing.

The coordinating and three-flow agents independently reviewed the
off-file argument and the integrated section and README on 2026-11-30.
Both repository-file mathematical reviews passed. No numerical test
or graph census is used.

## Five-cut marginals in the actual cross-smoothed core

Let $`G`$ be a smallest bridgeless cubic five-flow counterexample, and
let $`K`$ be its cyclically five-edge-connected cross smoothing above.
Suppose $`\delta_K(B)`$ has size five and both shores contain cycles.
Write $`C=V(K)\setminus B`$, and let $`X_B\in W_5`$ count the
five-pole extensions on $`K[B]`$, summing over any internal marked edge.
Then
```math
 \langle X_B,Y\rangle>0
 \quad\text{for every nonzero nonnegative }Y\in W_5.
```
The same conclusion holds on $`C`$. This is an unmarked marginal
statement, not full boundary support or marked transmission.

**Port geometry.** Both shores are connected: two components would
have total boundary at least six. Every three-cut of $`K`$ is a vertex
star, since any forest shore satisfies
$`|\delta(F)|=|F|+2c(F)`$. If a vertex $`v\in B`$ has
$`h\ge2`$ ports, then
```math
 |\delta_K(B\setminus\{v\})|=5+3-2h\le4.
```
The remaining shore is nonempty, and its complement contains cyclic
$`C`$. For $`h=3`$ the bound contradicts three-edge-connectivity.
For $`h=2`$, cyclic five-connectivity makes the remaining shore a
forest, hence it has at most two vertices. Then $`B`$ has at most
three vertices, contradicting its cycle and the girth bound of ten.
Thus all five port endpoints are distinct.

**Small caps.** For any port pair $`e`$, close that pair by a wire
and the remaining triple by one new cubic vertex. This connected cubic
closure has $`|B|+1`$ vertices and flow count $`\langle X_B,D_e\rangle`$.
The new wire and star spokes lie on cycles through connected $`B`$.
If a bridge of $`K[B]`$ remained a bridge of the closure, both cap
components would have all their ports on their respective sides.
Neither side can have no ports, since $`K`$ has no bridge. The side
$`U`$ containing the wire's two ports would satisfy
$`|\delta_K(U)|=3`$. Its complement contains cyclic $`C`$, so $`U`$
would be a singleton carrying two ports, a contradiction. The closure
is therefore bridgeless.

For disjoint pairs $`e,f`$, instead attach a three-cubic path with
those pairs at its ends and the remaining port at its middle. Its
tensor is $`S-D_e-D_f`$: the two internal values are the pair sums,
and their zero events cannot coexist with a nonzero fifth port.
This connected cap also yields a bridgeless closure. Each cap edge
separates nonempty port sets joined through $`B`$; every bridge of
$`K[B]`$ has ports on both sides and is healed by the connected cap.
All remaining edges already lie on cycles. This closure has
$`|B|+3`$ vertices. Since $`|C|\ge10`$ and
$`|G|=|B|+|C|+2`$, both closures are strictly smaller than $`G`$.
Minimality gives
```math
 \langle X_B,D_e\rangle>0,
 \qquad
 \langle X_B,S-D_e-D_f\rangle>0
 \quad(e\cap f=\varnothing).
```

**Universal pairing.** Apply the
[complete five-port zero-pairing classification](FIVE-PORT-NONVANISHING.md#complete-classification-of-zero-pairings).
If a nonzero nonnegative $`Y`$ were orthogonal to $`X_B`$, one tensor
would be a positive multiple of $`D_e`$, or a positive sum of
$`D_e,D_f`$ for disjoint $`e,f`$. If that tensor is $`Y`$, the
first positivity test immediately fails. If $`X_B`$ is a multiple
of $`D_e`$, its pairing with any disjoint $`D_f`$ vanishes. If
$`X_B`$ is a positive sum on two disjoint pairs, its pairing with
the corresponding path cap vanishes. These are all classified cases,
and each contradicts one of the displayed tests.

The conclusion does not specify any internal marked value. In
particular, a genuine nontrivial five-cut cannot have a shore avoiding
every artificial marked endpoint: it would pull back to a cyclic
five-cut of the original $`G`$. On the complementary shore, restoring
the original two vertices keeps it connected and increases its cycle
rank by one (three additional edges and two additional vertices).
The seven-port marked shore data and their shared closure variables
therefore remain necessary for a further reduction. No replacement
preserving the pure face or finite-order bound is inferred here.

The coordinating and three-flow agents independently reviewed the
off-file proof and the integrated section and README on 2026-11-30.
Both repository-file mathematical reviews passed, including the
explicit $`W_5`$ restriction in the summary. No numerical test or
graph census is used.

### A seven-port partition annihilator forces a small marked boundary piece

Retain the genuine cyclic five-cut $`B\mid C`$ above, and suppose an
artificial marked edge $`p`$ lies wholly in $`B`$. Delete $`p`$,
exposing its two halves as additional ports, and put $`J=K[B]-p`$.
Let $`X_J\in W_7`$ be its full extension-count tensor. In particular
its two new ports need not have opposite values. For a partition
$`\pi`$ of the seven labels with no singleton block, let $`D_\pi`$
impose zero sum on every block.

If $`\langle X_J,D_\pi\rangle=0`$ for any such partition, then
$`J`$ has a bridge. Every bridge $`g`$ of $`J`$ has a shore of one
of these two forms:

- a singleton incident with one original five-cut port, $`p`$, and
  $`g`$;
- a two-vertex tree, with one original port at each vertex, $`p`$
  at one vertex and $`g`$ at the other.

Thus an endpoint of $`p`$ is itself an original cut-port endpoint.
If neither endpoint of $`p`$ carries a five-cut port, all the
partition pairings $`\langle X_J,D_\pi\rangle`$ are positive.

**Bridge classification.** First $`K[B]`$ is bridgeless. An internal
bridge would have a shore $`U`$ containing $`k\le2`$ ports, with
$`|\delta_K(U)|=k+1`$. The cases $`k=0,1`$ violate
three-edge-connectivity. The case $`k=2`$ forces a singleton with
two ports, contrary to their distinct endpoints. Hence deleting
$`p`$ leaves $`J`$ connected.

For a bridge $`g`$ of $`J`$, the edge $`p`$ must join its two shores.
Choose the connected shore $`U`$ with $`k\le2`$ original ports.
Then $`|\delta_K(U)|=k+2`$. The case $`k=0`$ is impossible. For
$`k=1`$, the three-cut forces the stated singleton. For $`k=2`$,
cyclic five-connectivity makes $`U`$ a tree, since its complement
contains cyclic $`C`$. The forest formula gives $`|U|+2=4`$.
Its distinct ports lie one at each vertex; the remaining incidences
of those vertices must be $`p`$ and $`g`$, respectively. These are
exactly the two configurations asserted.

**Partition closures.** Suppose instead that $`J`$ is bridgeless.
Refine each block of $`\pi`$ of size $`b`$ into a cubic tree with
those $`b`$ ports and $`b-2`$ new vertices; a two-port block is a
wire. If there are $`r`$ blocks, the resulting cap adds
$`7-2r\le5`$ vertices. Its nonnegative tensor $`T_\pi`$ satisfies
```math
 \mathop{\rm supp}(T_\pi)\subseteq
 \mathop{\rm supp}(D_\pi).
```
The closure is connected, cubic and bridgeless. Its old edges
already lie on cycles in $`J`$; every cap edge separates nonempty
terminal sets in its tree, and connected $`J`$ joins those sets to
complete a cycle. Coincident endpoints, loops or parallel edges in
this closure cause no difficulty. Its order is at most
```math
 |B|+5<|B|+|C|+2=|G|,
```
because $`|C|\ge10`$. Minimality of $`G`$ gives a positive flow
count $`\langle X_J,T_\pi\rangle`$, so the support inclusion
implies $`\langle X_J,D_\pi\rangle>0`$. This proves the
contrapositive.

This lemma does not show that the coupled seven-port shore tensors
have a partition annihilator. It retains all charged rows and does
not replace the other marked shore independently. Neither small
boundary configuration is claimed to permit a reduction preserving
the pure four-port tensor.

The coordinating and three-flow agents independently reviewed the
off-file proof and the integrated section and README on 2026-11-30.
Both repository-file mathematical reviews passed. No numerical test
or graph census is used.

## A three-edge cut localizes a rigid marked pair

The five-port boundary space gives an exact reduction when a cut of
size three separates the two marks. This is a consequence of the
[partition-incidence identities](README.md#1-six-terminal-gluing-and-the-partition-space)
and the [saved five-port expansion](FIVE-PORT-NONVANISHING.md#the-boundary-space).

**Deterministic three-port transmission.** Let a graph fragment have
three outward ports and an oriented internal marked edge $`p`$. Suppose
it has a nowhere-zero $`\mathbb F_5`$-flow and, for each fixed boundary,
all such extensions have the same value on $`p`$. Then there are a fixed
port $`j`$ and a fixed sign $`\sigma\in\{1,-1\}`$ such that every
extension satisfies

```math
f(p)=\sigma x_j.
```

**Proof.** At three ports the only partition with no singleton block is
the one-block partition. Thus the boundary tensor is $`cT`$, where
$`T(x)=\mathbf1[x_1+x_2+x_3=0]`$ and $`c>0`$. In particular every
nonzero zero-sum triple has exactly $`c`$ extensions.

Cut the marked edge into ports 4 and 5, ordered so their outward
values are $`t=f(p)`$ and $`-t`$. Write the resulting tensor as

```math
X=bS+\sum_{1\le r\lt s\le5}c_{rs}D_{rs},
\qquad
k=b+c_{45},\quad A_i=c_{i4},\quad B_i=c_{i5},
\quad A=\sum_{i=1}^3A_i,\quad B=\sum_{i=1}^3B_i.
```

Normalize the original boundary to two entries 1 and one entry 3,
and let $`i`$ be the position of the 3. Its counts for
$`t=1,2,3,4`$, in that order, are

```math
k+B-B_i,\qquad k+A_i,\qquad k+B_i,\qquad k+A-A_i.
```

Their sum is $`c=4k+A+B`$. Determinism says exactly one entry in
each row is $`c`$ and the other three vanish. The sums of entries
2 and 4, and of entries 1 and 3, are the row-independent quantities
$`2k+A`$ and $`2k+B`$. Hence one of these two groups vanishes
in all three rows.

If entries 2 and 4 vanish, then $`A_i=-k`$ for every $`i`$.
Consequently $`0=2k+A=-k`$, so $`k=0`$ and all $`A_i=0`$.
Now $`B=c`$, and $`B_i\in\{0,c\}`$ with sum $`c`$.
There is a unique $`j`$ with $`B_j=c`$. The marked value is 3
when $`i=j`$ and 1 otherwise, so $`t=x_j`$. If entries 1 and 3
vanish, the same argument gives $`t=-x_j`$. Simultaneous nonzero
scalar multiplication covers every nonzero zero-sum triple. The
coefficients in the partition expansion need not be nonnegative;
the argument used only the extension counts. $\square$

**Three-cut reduction.** Let $`G`$ be a connected loopless cubic graph
with a nowhere-zero $`\mathbb F_5`$-flow. Let distinct oriented edges
$`p,q`$ satisfy $`f(p)=\kappa f(q)`$ in every such flow, for fixed
$`\kappa\ne0`$, and suppose $`G-\{p,q\}`$ is connected. If a
three-edge cut separates $`p`$ and $`q`$, with both marks internal
to their respective shores, cap each shore by one new cubic vertex.
Then both capped graphs are flowable, and one cut position $`j`$
has the following properties:

- On each capped graph, the old marked edge is equal up to a fixed
  sign to the $`j`$th cap spoke in every nowhere-zero flow.
- For at least one capped graph, deleting that marked edge and cap
  spoke leaves a connected graph.

Both graphs are smaller when each shore has at least two vertices.
In particular the universally rigid relation on the chosen smaller
graph is still nonzero on its full cycle space.

**Proof.** Each shore has a nonzero three-port tensor, hence a positive
multiple of $`T`$. Every boundary triple occurs on both shores, and
the two extensions can be chosen independently. The relation between
$`p`$ and $`q`$ therefore makes each marked value deterministic for
each fixed triple. Apply the preceding lemma to the two shores.
If their selected positions differed, the ratio of those two boundary
coordinates would vary as the minority position varies. Thus the
positions agree; the orientation signs also force $`\kappa=\pm1`$.
Capping imposes exactly the same total-zero condition, so both capped
graphs are flowable and inherit the stated relations.

They are connected and bridgeless. Indeed a nowhere-zero flow excludes
bridges, and a disconnected shore would have at least two components,
each incident with at least two of the three cut edges, which is
impossible. Suppose deleting the two marked edges disconnects each
capped graph. On the first side choose a resulting component $`U`$
not containing its cap vertex. Its boundary in that capped graph is
exactly $`\{p,j\}`$: it is contained in this pair, and a boundary
of size one would have been a bridge. Define $`V`$ similarly on the
other shore, with boundary $`\{q,j\}`$. The original $`j`$th cut
edge joins $`U`$ to $`V`$, while the other two cut attachments lie
outside. Thus $`U\cup V`$ is a proper shore whose boundary in
$`G`$ is $`\{p,q\}`$, contradicting the assumed connectivity
after deleting those edges. At least one capped pair therefore has
connected complement. A path in that complement joining the ends
of its old mark gives a cycle on which the marked difference is
nonzero, proving the last assertion. $\square$

This supplies an obstruction-preserving reduction across a three-edge
cut. The current cyclically five-connected rigid core has no such cut
separating the marks; the lemma does not force one or give a size bound.
It is recorded as an application of the boundary-space calculation,
without a graph-generation novelty claim.

On November 29, 2026, the coordinating agent and the 3-flow research
agent independently reviewed this saved proof and its README scope.
They checked the five-port evaluations without assuming coefficient
positivity, the fixed-coordinate conclusion, and preservation of a
connected complement after capping. This is written-proof agent review,
not external peer review or Lean verification; no numerical tests were
needed or claimed.

## The two relations produced by a further smoothing

There is an exact necessary condition for transferring pair rigidity
through another cross smoothing. Let $`K`$ be cubic, with two marked
edges on which every nowhere-zero $`\mathbb F_5`$-flow satisfies
$`L_1=0`$, where $`L_1`$ is their signed difference. Delete adjacent
vertices $`u,v`$ away from the marked edges, with four distinct other
neighbors $`a,b,c,d`$ outside $`\{u,v\}`$, and put

```math
H=K-\{u,v\}+ac+bd.
```

Orient the added edges $`r=ac`$ and $`s=bd`$ from the first pair of
neighbors to the second, and set $`L_2(h)=h(r)+h(s)`$. A flow of
$`H`$ extends to $`K`$ by putting $`h(r),h(s)`$ on the corresponding
outer edges and $`L_2(h)`$ on $`uv`$. Thus every nowhere-zero flow
of $`H`$ satisfies

```math
L_1(h)L_2(h)=0.
```

If this particular two-hyperplane cover forced one of its factors to
vanish on every nowhere-zero flow, pair rigidity would pass to $`H`$.
To retain the exact-five conclusion, $`H`$ must have a nowhere-zero
flow and the inherited relation must be nonzero on its full cycle
space. These are additional hypotheses. In the original smallest
counterexample argument, a smaller bridgeless $`H`$ is flowable by
minimality; a cut identity still does not give the required rigidity.
The two-hyperplane assertion for these signed edge-pair relations
is unproved here.

**Why arbitrary linear relations do not suffice.** The triangular
prism gives a genuine two-hyperplane partition of its nonempty
nowhere-zero flow set. Its planar dual is a triangle with two
nonadjacent apices, $`K_5-e`$. In a proper coloring by $`\mathbb F_5`$,
the apices either have the same color or use the two colors missing
from the triangle. In the latter case all five colors occur, whose
sum is zero. Consequently the forms

```math
L_a=c(a)-c(b),\qquad L_b=\sum_{v\in V(K_5-e)}c(v)
```

have product zero on every proper coloring. Both descend modulo
constant colorings, hence define linear forms on the primal flow
space. Exactly one vanishes: if both apices have color $`c`$ and
$`d`$ is the unused color, the total is $`c-d\ne0`$. Each class
contains 24 flows. The prism has a cyclic three-edge cut. Moreover,
$`L_b`$ is not a signed difference of two primal edge values: its
potential coefficient vector has five nonzero entries, whereas two
dual edge differences have support on at most four vertices. This
example refutes the unrestricted linear-form statement, without
refuting the particular smoothing statement above.

**A necessary condition from component switches.** Suppose a graph's
nonempty nowhere-zero flow set lies in $`\ker L_1\cup\ker L_2`$,
and choose flows $`f,g`$ in the two exclusive classes. Write
$`L_1(f)=L_2(g)=0`$, $`b=L_2(f)\ne0`$, and $`L_1(g)\ne0`$.
For every $`c\in\mathbb F_5^*`$, decompose the circulation
$`cg-f`$ into its connected nonzero-support components $`h_i`$.
Every partial switch $`f+\sum_{i\in S}h_i`$ is nowhere zero:
on each edge it equals either $`f`$ or $`cg`$. Put
$`\alpha_i=L_1(h_i)`$ and $`\beta_i=L_2(h_i)`$.
The cover then forces the following polynomial to vanish at every
Boolean input:

```math
\left(\sum_i\alpha_i x_i\right)
\left(b+\sum_i\beta_i x_i\right).
```

Evaluating singletons and pairs, and using $`x_i^2=x_i`$, gives

```math
\alpha_i(b+\beta_i)=0,\qquad
\alpha_i\beta_j+\alpha_j\beta_i=0\quad(i\ne j).
```

Whenever $`\alpha_i\ne0`$, one has $`\beta_i=-b`$.
Two such indices would have opposite $`\alpha`$ values; three are
impossible in characteristic five. Exactly two would contradict
$`\sum_i\alpha_i=cL_1(g)\ne0`$. Hence exactly one component has
nonzero $`\alpha_i`$. The cross equations force
$`\beta_j=0`$ for all other components, and the exceptional
component has $`\beta_i=-b`$. Thus one connected difference
component carries both changes, for each of the four scalars $`c`$.
This statement concerns changes of the functionals: a neutral
component may still contain a cancelling pair of marked edges.
No bound on that component's size or separating cut follows here.

On November 29, 2026, the coordinating agent and the parallel 5-flow
research agent reviewed this saved subsection. They checked the flow
extension, the prism's two exclusive classes, and the component-switch
equations. This is supporting written-proof review, not a proof of the
special two-hyperplane assertion or of a finite-core theorem.

## Circuit expansions preserve the pure four-port face

One of the two operations in the
[Robertson--Seymour--Thomas generation theorem, Theorem 1.7](https://arxiv.org/pdf/1503.02298v2),
admits an exact support-preserving inverse for the present obstruction.
Their circuit expansion subdivides every edge of a five-cycle, adds
another five-cycle, and joins corresponding subdivision and new vertices
in the same cyclic order. It adds ten vertices. The order matters in the
following construction.

**The annular tensor has full support.** More generally, let
$`r\ge3`$, with indices read modulo $`r`$. Form a fragment with
vertices $`w_i,v_i,u_i`$, edges

```math
w_iv_i,\quad v_iw_{i+1},\quad v_iu_i,\quad u_iu_{i+1},
```

and one outward port at each $`w_i`$. Every boundary
$`(b_i)\in\mathbb F_5^r`$ with $`\sum_i b_i=0`$ extends to a flow
nonzero on every internal edge. Here the boundary entries themselves
may be zero; for the ordinary nowhere-zero boundary tensor they are
restricted to $`\mathbb F_5^*`$.

Choose $`x_i\in\mathbb F_5`$ satisfying
$`x_i-x_{i-1}+b_i=0`$. No nonzero condition is imposed on the
$`x_i`$. Give position $`i`$ the list

```math
A_i=\mathbb F_5\setminus\{0,-x_i,-x_{i+1}\}.
```

Each list has at least two colors. A cycle with such lists is colorable
unless it is odd and all lists are the same two-element set. Indeed,
if neighboring lists differ, start at one of them with a color absent
from the other, and greedily color around the cycle toward that other
list; the closing edge is then automatic. Identical lists with at least
three colors color any cycle, and identical two-element lists color an
even cycle. In the remaining case here, equality of the two-element
lists would force every pair $`\{x_i,x_{i+1}\}`$ to be the same pair
of distinct nonzero values. These values would alternate around an odd
cycle, which is impossible. Thus choose $`a_i\in A_i`$ with
$`a_i\ne a_{i+1}`$.

Assign the following directed values:

```math
\begin{aligned}
w_i\longrightarrow v_i &: x_i+a_{i-1},
\\ v_i\longrightarrow w_{i+1} &: x_i+a_i,
\\ v_i\longrightarrow u_i &: a_{i-1}-a_i,
\\ u_i\longrightarrow u_{i+1} &: -a_i.
\end{aligned}
```

The list exclusions and proper coloring make all four kinds of edges
nonzero. The outward divergences at $`w_i,v_i,u_i`$, respectively, are

```math
\begin{aligned}
&(x_i+a_{i-1})-(x_{i-1}+a_{i-1})+b_i=0,
\\ &(x_i+a_i)+(a_{i-1}-a_i)-(x_i+a_{i-1})=0,
\\ &-a_i+a_{i-1}-(a_{i-1}-a_i)=0.
\end{aligned}
```

This proves the claimed extension. In particular the fifteen-vertex
annular five-pole in a circuit expansion supports every nonzero
sum-zero boundary. The ordinary five-cycle does not: the boundary with
all five entries equal to one has no nowhere-zero extension.

**Two directions of replacement.** Replacing an ordinary five-cycle
by this annulus lifts every flow pointwise on the exterior: keep all
exterior values and extend the induced boundary by the construction.
Conversely, existence of a flow on the expanded graph implies existence
on the smaller graph, although its exterior values can change. To see
this, let $`Y`$ be the exterior five-port count tensor. An expanded flow
makes $`Y`$ nonzero. It is a nonnegative graphic tensor in $`W_5`$, so
the [universal positive pairing of the five-cycle](FIVE-PORT-NONVANISHING.md#a-directly-realizable-positive-contraction)
gives $`\langle T_{C_5},Y\rangle>0`$. Consequently inverse circuit
expansion preserves flowability and every relation that holds on
unchanged marked edges in all flows of the expanded graph. The latter
claim uses the pointwise forward lift, not a prescribed-boundary
reverse lift.

**Preservation of the extreme four-port obstruction.** Suppose a
four-port fragment has count tensor $`X=cD_i`$, with $`c>0`$, and
contains the annulus disjoint from its four boundary ports. Replace
the annulus by the ordinary five-cycle, obtaining $`X'`$. Pointwise
lifting gives

```math
\mathop{\rm supp}X'\subseteq\mathop{\rm supp}D_i.
```

Both tensors are graphic. The
[four-port classification](ARITHMETIC-CHANNELS.md#complete-classification-of-nonnegative-orthogonal-pairs),
or evaluation in $`W_4=\mathop{\rm span}\{S,D_1,D_2,D_3\}`$,
therefore gives $`X'=c'D_i`$ with $`c'\ge0`$. For completeness,
evaluating outside every pair channel kills the coefficient of $`S`$;
evaluating on each of the other two pair channels alone kills their
coefficients. Only $`D_i`$ remains.

Close the four ports by either different matching $`D_j`$,
$`j\ne i`$. The original closure has $`4c>0`$ flows. Its exterior
relative to the annulus is therefore a nonzero graphic five-port
tensor. The same universal positive pairing shows that the reduced
closure has a flow. Thus $`X'\ne0`$, proving $`c'>0`$.
This reduction preserves the pure face, rather than only the larger
family $`cD_j+b(S-D_i)`$ arising from an unrestricted rigid pair.

When the two graphs are consecutive cyclically five-connected graphs
in the cited generation theorem, their topology is supplied by that
theorem; the argument above supplies the flow and marked-tensor
preservation. It does not claim that deleting an arbitrary visible
annulus preserves cyclic connectivity. Furthermore, the initial rigid
cross-smoothings constructed above have girth at least ten and hence
contain no annulus with an inner five-cycle. This rule can control a
circuit step after other reductions, but does not force such a step
or resolve the handle steps. No unconditional finite-core bound follows.

On November 29, 2026, the coordinating agent and the 3-flow research
agent independently reviewed this saved subsection and its README
summary. They checked the lists, edge orientations, all conservation
equations, the two different lifting directions, and strict positivity
of the reduced pure tensor. This is written-proof agent review, not
external peer review or Lean verification. No numerical tests were
needed or claimed for this symbolic construction.

**Ordinary inverse handles away from the marked edges.** There is a
topological choice available before the tensor-preservation problem.
Let $`K`$ be a cyclically five-connected cubic graph on $`n`$ vertices
with girth at least six. Ordinary edge reduction deletes an edge
$`uv`$ and suppresses its two degree-two ends: if their other
neighbors are $`a,b`$ and $`c,d`$, respectively, the result is
$`K-\{u,v\}+ab+cd`$. This is the inverse of the
[handle expansion defined by Robertson--Seymour--Thomas, Section 1](https://arxiv.org/pdf/1503.02298v2);
the delete-and-suppress convention is also explicit in
[Nedela--Seifrtová--Škoviera's author statement](https://fmph.uniba.sk/fileadmin/fmfi/aktuality/kalendar/202425/2024_11_28_teoria_grafov_Roman_Nedela.pdf).

[McCuaig's forest theorem, stated in the original abstract](https://doi.org/10.1016/0095-8956(92)90004-H),
says that the nonremovable edges form a forest with at least five
components when that edge set is nonempty. There are consequently
at most $`n-5`$ nonremovable edges and at least $`n/2+5`$ edges
whose ordinary reduction preserves cyclic five-connectivity. The
same lower bound holds if every edge is removable. For $`t`$ marked
edges, at most $`2t`$ endpoints and hence at most $`6t`$ incident
edges are excluded. Thus $`n/2+5>6t`$ guarantees a removable edge
whose ends avoid every marked endpoint. For the two marked edges
above, $`n>14`$ suffices. The marked edges survive the reduction;
each cycle in the reduced graph expands to a cycle at most two
edges longer, so its girth is at least $`g(K)-2`$.

This applies the existing structural theorem; it supplies no flow
lifting assertion. The pairing is $`ab,cd`$, whereas the
[two-relation calculation](#the-two-relations-produced-by-a-further-smoothing)
uses $`ac,bd`$. A flow on the ordinary predecessor lifts canonically
with value zero on the restored central edge $`uv`$. Finding a
nowhere-zero lift while preserving the marked tensor constraint
remains the missing step, even when the inverse handle is disjoint
from all marks.

On November 29, 2026, the coordinating agent and the 3-flow research
agent independently reviewed this saved application, its primary-source
scope, the edge count, the marked exclusions and the girth comparison.
No new computational validation was needed or claimed.

## Remaining nonvanishing obligation

An at-most-one-zero state is a point of the support of the cubic flow
tensor after allowing the edge state zero at one location. A cycle move
is an explicit operation within that enlarged support. The lemma gives
a local test for overlap between two one-zero sections, indexed by the
old and new zero edges.

To obtain a universal nonvanishing theorem by this route, one must prove
that every relevant connected component of this enlarged support meets
the nowhere-zero support. The transport lemma alone does not do so:
there may be vertices outside $R\cup T$, and even available transports
need not provide an established decreasing potential. Neither possibility
is excluded here. The finite census supplies a complete certificate for
one graph, not an inference about arbitrary cubic contractions.

The smaller state space consisting only of nowhere-zero flows is already
known to be disconnected in some graphs: Esperet, Hendrey, Lagoutte,
Marseloo, Norin and Steiner construct frozen modulo-five flows in
[their July 2026 revision, Section 3](https://arxiv.org/html/2512.17342v4#S3).
That result rules out using connectivity of the nowhere-zero state space
as a general intermediate claim. It does not settle the enlarged
at-most-one-zero state space used here, or whether each of its relevant
components contains a nowhere-zero state.
