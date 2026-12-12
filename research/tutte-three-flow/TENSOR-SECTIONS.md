# Tensor sections for the 3-flow problem

**Research checkpoint, November 29, 2026 (UTC).** The tensor construction is
exact, and a fixed divergence section has an explicit permanent formula.
These are tools for the unresolved existence step, not a proof of Tutte's
conjecture. No novelty claim is made for the tensor encoding or the
pseudoforest characterization. This note belongs to [issue #375](https://github.com/1337isnot1337/solved-conjectures/issues/375).

## What is being tensorized

Fix a reference direction on every edge of a finite loopless multigraph.
Give an edge the two states $`x_e\in\{-1,1\}`$. At each vertex use the
nonnegative integer tensor

```math
A_v((x_e)_{e\ni v})
=\mathbf 1\!\left[\sum_{e\ni v}\epsilon_{v,e}x_e=0\pmod3\right],
```

where the incidence sign is positive at a reference tail and negative at
a reference head. The full contraction

```math
Z_3(G)=\sum_{x\in\{-1,1\}^{E(G)}}\prod_v A_v((x_e)_{e\ni v})
```

counts modulo-three orientations. It is positive exactly when a nowhere-zero
3-flow exists. This is the constraint-tensor approach described by
[Rivin](https://impurethoughts.substack.com/p/tensor-networks-meet-self-maintaining),
using the framework of
[Kourtis, Chamon, Mucciolo and Ruckenstein](https://arxiv.org/abs/1805.00475v2).
It provides an exact counting method; it does not itself prove positivity.

There is also a tensor over vertex colors. Character orthogonality gives

```math
Z_3(G)=3^{-|V(G)|}
\sum_{a:V(G)\to\mathbb F_3}
\prod_{uv\in E(G)}\left(3\mathbf 1[a(u)=a(v)]-1\right).
```

Indeed, expand each vertex constraint as the average of the three additive
characters, then sum each edge state. An equal-color edge contributes 2
and a different-color edge contributes -1. Thus an individual nonzero
coloring term is not an existence certificate: different terms can cancel.
For example, the constant-color terms are positive even for $K_4$, which
has no modulo-three orientation. At a cubic vertex all three edges must
point in or all three must point out, so such an orientation of $K_4$
would give a bipartition, which is impossible.

## Open boundary sections and gluing

For a shore $H$ with $k$ labeled ports, let $T_H(s)$ count internal
orientations with incoming port values $`s\in\{-1,1\}^k`$.
Leaving these indices open computes the entire tensor of extensions.
It satisfies

```math
T_H(s)\in\mathbb Z_{\ge0},\qquad T_H(-s)=T_H(s),\qquad
T_H(s)=0\text{ if }\sum_i s_i\ne0\pmod3.
```

Joining two shores at equally labeled ports gives exactly

```math
Z_3(G)=\sum_s T_A(s)T_B(-s).
```

For four ports there are six balanced assignments, or three types up to
global reversal. Writing $a_i,b_i$ for their extension counts reduces this
formula to $`Z_3(G)=2\sum_{i=1}^3a_i b_i`$. The four-port lemma in the
[existing note](README.md) proves positivity at all six assignments for a
shore with at most two odd vertices. A general shore has no such established
guarantee.

Nonzero nonnegative tensors can have zero pairing. A four-cycle with one
port at each vertex admits just the two alternating boundary assignments.
Relabeling its last two ports produces a nonzero tensor with disjoint
support. These controls have degree-three vertices, so they do not refute
the 4-edge-connected conjecture. They show why connectivity must enter a
proof of support intersection.

If the second shore is an identically labeled copy of the first, the
contraction is $`\sum_s T_H(s)^2`$. It is positive whenever $T_H$ is nonzero.
This proves existence for that doubling construction. Replacing two
different shores by identical ones changes the graph; it cannot establish
the required intersection for the original graph.

## Support replacement across four- and five-edge cuts

These reductions retain the original 4-edge-connected scope. They do
not assume a bound on treewidth or on the size of a highly connected
part. For a fragment with labeled ports, its **cap closure** is obtained
by adding one vertex incident with every port. Its support consists of
the boundary types having a positive tensor coordinate, modulo global
reversal. There are

```math
t_4=3,\qquad t_5=5
```

types: the three unordered partitions into two pairs for four ports,
and the five possible minority positions for five ports. Permuting the
ports induces every permutation of these types. For four ports this is
the usual surjection from the permutations of four elements onto the
permutations of their three pair partitions; for five ports it is the
natural action on the minority position.

**Connectivity under replacement.** Joining two fragments with
4-edge-connected cap closures along any bijection of their $`k`$ ports,
where $`k\in\{4,5\}`$, produces a 4-edge-connected graph.

To check a cut that meets both fragments partially, let $`a`$ ports of
one fragment lie on the chosen side and let $`d`$ count its internal
crossing edges. The two corresponding cuts in its cap closure give

```math
d+a\ge4,\qquad d+k-a\ge4,
\qquad d\ge\max(4-a,4-k+a)\ge2.
```

The last inequality uses integrality when $`k=5`$. Both fragments
therefore contribute at least two crossing edges. If only one fragment
is met partially, one of the two displayed cap inequalities applies
directly. If neither is met partially, a nontrivial cut has all $`k`$
joining edges. This proves the assertion, including parallel edges and
coincident port endpoints.

Consequently a fragment can be replaced by a smaller fragment whose
support, after port relabeling, is contained in its support: every flow
after replacement lifts to the original fragment. Equal supports give
equivalence of flow existence in every fixed exterior. This is a
statement about support; the positive tensor entries need not agree.

**A finite rank for nested small cuts.** Suppose $`G`$ is a
vertex-minimal 4-edge-connected graph with no nowhere-zero 3-flow,
and put $`n=|V(G)|`$. For a nontrivial $`k`$-cut shore $`S`$, meaning
$`2\le|S|\le n-2`$ and $`|\delta_G(S)|=k\in\{4,5\}`$, write
$`s(S)`$ for its support size. Then

```math
1\le s(S)\le t_k-1.
```

Indeed, capping either shore gives a smaller 4-edge-connected graph,
so each support is nonempty. They are disjoint, because an intersecting
type would glue to a flow of $`G`$. In particular,
$`s(S)+s(V(G)\setminus S)\le t_k`$.

For any two such shores $`S,T`$ of the same cut size, not necessarily
nested or disjoint, one has

```math
s(S)\le s(T)\quad\Longrightarrow\quad |S|\ge|T|.
```

To prove this, relabel the ports of a fresh copy of the fragment on
$`S`$ so that its support is contained in that on $`T`$. Replace
$`T`$ by this copy, keeping its exterior fixed. The preceding
connectivity argument applies to the two cap closures. Any flow of
the replacement would extend across $`T`$ and give a flow of $`G`$.
Thus the replacement is another counterexample, with exactly
$`n-|T|+|S|`$ vertices, which proves the inequality by minimality.

Equal support sizes therefore force equal shore sizes. Along a
strictly nested sequence of same-size cuts, the support size strictly
decreases. There can be at most two nontrivial four-cut shores and at
most four nontrivial five-cut shores in any strictly nested chain;
a chain using both cut sizes has length at most six.

There is also a useful size threshold. If $`s(S)\le\lfloor t_k/2\rfloor`$,
two copies of the fragment on $`S`$ can be relabeled to have disjoint
supports. Their gluing is a 4-edge-connected counterexample on
$`2|S|`$ vertices. Hence

```math
s(S)\le\lfloor t_k/2\rfloor\quad\Longrightarrow\quad |S|\ge n/2.
```

In particular, a shore strictly smaller than half the graph supports
at least two types for a four-cut and at least three for a five-cut.
A shore strictly larger than half supports at most one or two types,
respectively, by applying this conclusion to its complement and using
disjointness of the two supports.

**At most thirty laminar small-cut shores.** The same minimal
counterexample satisfies the stronger bound

```math
|S|\ge\frac{n-1}{5}
```

for every nontrivial four- or five-cut shore. Consequently at most
five such shores can be pairwise disjoint, and every laminar family
of them has at most thirty members. Here laminar means that two
members are either disjoint or one contains the other.

The additional ingredient is Li's explicit graph $`W`$ and its
minority-edge property, [Lemma 1(i)](https://arxiv.org/pdf/2005.00297).
The graph has a central vertex and a five-cycle, two parallel edges
on every cycle link, and one spoke to each cycle vertex. It is
5-edge-connected: a cut with the center outside and $`t`$ cycle
vertices inside has size five when $`t=5`$, and otherwise has at
least $`t+4\ge5`$ crossing edges. In every modulo-three orientation
of $`W`$, some spoke is the minority edge at its cycle endpoint.
For completeness, if no spoke were a minority there, then, after
global reversal, the center would have divergence $`-3`$, four
cycle vertices divergence $`3`$, and the fifth divergence $`-3`$.
Their total would be six rather than zero.

Let $`H`$ be a five-port fragment with 4-edge-connected cap closure
and with a missing minority position. Replace the five cycle
vertices of $`W`$ by copies of $`H`$, putting that missing port on
each spoke, and leave the center as a single vertex. Each replacement
is a five-port gluing of two 4-edge-connected cap closures, so the
result remains 4-edge-connected. A flow would contract to a flow of
$`W`$ with no spoke minority at its cycle endpoint, a contradiction.
This produces a counterexample on exactly $`5|V(H)|+1`$ vertices.

A four-port fragment missing type $`\{1,2\}\mid\{3,4\}`$ gives
the same construction without adding internal vertices. Duplicate
port 1 at its existing endpoint, producing a five-port fragment.
Its cap closure stays 4-edge-connected because it has merely gained
an edge. The five-port state whose minority is port 2 cannot extend:
its two copies of port 1 have the same sign $`\varepsilon`$, and
replacing those two ports by the original port of sign
$`-\varepsilon`$ preserves every vertex equation modulo three.
It would produce the missing four-port type, since ports 1 and 2
then both have sign $`-\varepsilon`$. Thus this enlarged-port
fragment also has a missing minority position. The duplicated port
can change an internal vertex degree; this step uses the original
4-edge-connected class, not a restriction to regular replacements.

Apply this construction to a shore $`S`$ of $`G`$. Its support is
not full, as already proved. Vertex minimality therefore gives
$`n\le5|S|+1`$. If six such shores were pairwise disjoint, their
sizes would give $`6(n-1)/5\le n`$, hence $`n\le6`$. Each shore
has at least two vertices, which instead forces $`n\ge12`$.
There are consequently at most five disjoint shores. In a laminar
family, the members at any fixed inclusion depth are pairwise
disjoint. The depth is at most six by the preceding support-rank
argument, giving at most $`5\cdot6=30`$ members.

**Positive gluing from two four-port types.** Let any collection of
four-port fragments each support at least two of the three types.
Every gluing of all their ports along a 4-regular quotient has a
nowhere-zero 3-flow; no connectivity hypothesis is needed here.

At each fragment choose a type to exclude, choosing its missing type
when exactly two are supported. If that type is
$`\{1,2\}\mid\{3,4\}`$, pair ports 1 with 2 and ports 3 with 4.
The internal port pairs and the external gluings form disjoint
alternating circuits. Orient each circuit. Each internal pair now
has one incoming and one outgoing port, so the fragment receives one
of the other two boundary types. Both are supported. Choose an
internal extension independently in each fragment and glue them.
This constructs a positive contraction and permits quotient loops
when they are treated as pairings of two distinct port incidences.

Kochol's equivalence between the 4-edge-connected conjecture and its
5-edge-connected rooted extension is established background; see
[Kochol (2001)](https://doi.org/10.1006/jctb.2001.2054) and
[Li (2020), Theorem 1 and Section 2.2](https://arxiv.org/pdf/2005.00297).
Li's proof uses a minimum four-cut and a prescribed orientation at a
five-valent cap. The support arguments here are supporting reductions,
with no priority claim. They bound the number of interfaces in a
laminar decomposition using cuts of size four or five. They do not
bound the sizes of the remaining parts, control all crossing cuts,
or force all four-port fragments to have two supported types. Thus
they do not supply a finite core for the full conjecture.

**Review scope, November 29, 2026.** Two independent internal reviewers
checked the complete written support-replacement argument, including
the cap cut inequalities, port permutation actions, cardinality order,
Li-gadget and duplicated-port construction, laminar bound, and
two-type gluing with quotient loops. This is a written mathematical
review, without Lean verification. No computational test or graph
census was needed or run for this subsection.

## A six-port support bound gives a four-port reduction

There are eleven six-port types: the uniform type and the ten
unordered partitions into two triples. Here a triple such as
$`123`$ denotes the partition $`\{1,2,3\}\mid\{4,5,6\}`$.
The following reduction assumes that at most five balanced types
are supported. The uniform coordinate may be positive or zero.

**Reduction.** Let $`G`$ be a simple, 5-regular, 5-edge-connected
graph in which every five-edge cut isolates a vertex. Let
$`S\subset V(G)`$ have $`|\delta_G(S)|=6`$, and let $`H=G[S]`$
with its six labeled ports. Suppose its balanced support has size
at most five. Closing a suitable pair of ports by a new edge
produces a four-port fragment $`F`$ with the same vertices as
$`H`$. Its cap closure is 4-edge-connected, and at least one
four-port type is missing. The new edge is allowed to be parallel
to an existing edge. Nonempty support of $`F`$ will follow from
minimality when that additional hypothesis is imposed below.

First, every proper nonempty internal cut of $`H`$ has size at
least three. For $`X\subsetneq S`$, put
$`d=|E_H(X,S\setminus X)|`$ and let $`a`$ be the number of ports
at $`X`$. The two corresponding cuts of $`G`$ give

```math
d+a\ge5,\qquad d+6-a\ge5.
```

Thus $`d\ge2`$. Equality would give $`a=3`$ and two five-edge
cuts. The complement in $`G`$ of each of $`X`$ and
$`S\setminus X`$ contains at least two vertices, so the hypothesis
would force both sets to be singletons. Their two internal edges
would then be parallel, contrary to simplicity. Hence $`d\ge3`$.
In particular every vertex of $`H`$ has at most two ports, so at
most three port pairs have coincident internal endpoints.

There are at least five missing balanced types. Fix one of them,
$`P=A\mid A^c`$, with $`|A|=3`$. For any other missing type
$`Q`$, exactly one of its two triples, say $`B`$, satisfies
$`|A\cap B|=2`$: the two intersection sizes are one and two.
Write

```math
A\setminus B=\{p\},\qquad B\setminus A=\{q\}.
```

Closing ports $`p,q`$ gives the same four-port type from $`P`$
and $`Q`$, namely

```math
(A\cap B)\mid\bigl((A\cup B)^c\bigr).
```

These are exactly its two possible six-port lifts: the closed
ports must have opposite signs, with either one carrying the sign
on $`A\cap B`$. For fixed $`P`$, the pair $`\{p,q\}`$ uniquely
determines $`Q`$, since its oriented triple is
$`(A\setminus\{p\})\cup\{q\}`$ with $`p\in A`$ and
$`q\notin A`$. Four other missing types therefore yield four
distinct candidate closing pairs. At most three have coincident
endpoints, so choose one with distinct endpoints. Both lifts of
the displayed four-port type are missing; hence that type is
absent from $`F`$. The uniform six-port type cannot contribute,
because the closed ports have opposite signs.

It remains to check the cap. Put its new four-valent vertex outside
a tested nonempty shore $`X\subseteq S`$, and let $`t\in\{0,1,2\}`$
count the two closed port endpoints lying in $`X`$. Its cut size is

```math
d+a-t+1_{t=1}.
```

For $`t=0,1`$ this is the original cut size, at least five.
For $`t=2`$ it is smaller by two. A cut of size at most three
would therefore come from an original five-edge cut containing
both distinct endpoints. This shore has at least two vertices,
and its original complement contains $`V(G)\setminus S`$, also
of size at least two: a six-cut cannot isolate a vertex in a
5-regular graph. This contradicts the hypothesis on five-edge
cuts. Finally $`X=S`$ gives the cap's cut of size four. The cap
closure is therefore 4-edge-connected.

**Consequence for a smallest counterexample.** If this $`G`$ is
also vertex-minimal among all 4-edge-connected graphs without a
nowhere-zero 3-flow, and $`n=|V(G)|`$, then

```math
|S|\ge\frac{n-1}{5}.
```

The cap of $`F`$ has $`|S|+1\lt n`$ vertices, because the other
shore of the original six-cut has at least two vertices. Thus
minimality also ensures that $`F`$ has nonempty support.
It is a four-port fragment with a missing type and a
4-edge-connected cap. The preceding duplicated-port construction
turns it into a five-port fragment with a missing minority position,
without changing its vertices. Li's five-copy gadget then produces
a 4-edge-connected graph without a nowhere-zero 3-flow on exactly
$`5|V(F)|+1=5|S|+1`$ vertices. Vertex minimality gives the bound.

**The exceptional pentagon family.** In particular, the reduction
applies to the balanced support

```math
\mathcal R=\{123,124,125,134,136\},
```

with arbitrary port relabeling and either value of the uniform
coordinate. Equivalently, distinguish port 4 and take the five-cycle
$`1,2,5,6,3,1`$ on the others: port 4's two companions must be
adjacent on that cycle. In this case closing a distinct-endpoint
pair among ports 4, 5 and 6 gives exactly two four-port types.
Such a pair exists since a vertex has at most two ports.

Indeed, the closing excludes the uniform type and $`123`$.
For the other four types the minority positions within the triples
$`123`$ and $`456`$ are, respectively,

```math
\begin{array}{c|cccc}
\text{type}&124&125&134&136
\\ \hline \text{minority in }123&3&3&2&2
\\ \text{minority in }456&4&5&4&6
\end{array}
```

Every two-element subset of $`\{4,5,6\}`$ meets both
$`\{4,5\}`$ and $`\{4,6\}`$. Thus both minority positions
2 and 3 in $`123`$ remain feasible, while position 1 does not.
For example, closing ports 5 and 6 leaves precisely
$`12\mid34`$ and $`13\mid24`$.

If this pentagon family has no uniform state, minimality gives the
stronger bound $`|S|\ge n/2`$. Relabel a second copy of $`H`$
by fixing the distinguished port and mapping its five-cycle to
the complementary five-cycle. The two balanced supports are
disjoint. Their six-port gluing is 4-edge-connected: a cut meeting
both copies partially has at least three internal crossing edges
in each; a cut meeting only one partially has the size of a cut
in its original cap, at least five; and a cut separating the intact
copies has size six. The gluing has no flow and has $`2|S|`$
vertices. If the uniform state is present, it survives every port
permutation, so this two-copy argument does not apply.

**Support order and laminar six-cut shores.** For the support order
and chain bound, vertex minimality among 5-edge-connected
counterexamples suffices; the earlier vertex minimality among all
4-edge-connected counterexamples also suffices. Retain the stated
simplicity, regularity and essential connectivity hypotheses on
$`G`$. Any two six-cut shores $`S,T`$
obey the following size order: if a port relabeling makes the support
of $`G[S]`$ a subset of the support of $`G[T]`$, then
$`|S|\ge|T|`$. Indeed, replace $`G[T]`$ by a fresh copy of
$`G[S]`$ with that port identification. A cut meeting both remaining
fragments partially has at least three internal crossing edges in
each. A cut meeting just one fragment partially has the size of a
cut in its original cap, at least five; separating the two intact
fragments gives six. Thus the replacement is 5-edge-connected.
Support inclusion ensures that a flow on it would give a flow on
$`G`$. Its vertex count is $`n-|T|+|S|`$, proving the assertion
even when the original shores overlap.

Every six-cut shore has nonempty proper support among the eleven
types. Both shores have at least two vertices, so their caps are
smaller 5-edge-connected graphs and have flows by minimality. Their
supports are disjoint in the port identification inherited from
$`G`$, so neither support is full. Give each shore any fixed port
labeling. A strict nested chain cannot repeat a labeled support,
by the size order just proved. Its length is consequently at most
$`2^{11}-2=2046`$.

For the following laminar bound, again assume vertex minimality
among all 4-edge-connected counterexamples. Call a six-cut shore
eligible when it supports at most six balanced types. Each
eligible shore has size at least $`(n-1)/5`$: the one-pair
reduction and the four-copy transfer below cover the six-type
case as well. Six
pairwise disjoint eligible shores would give
$`6(n-1)/5\le n`$, hence $`n\le6`$, whereas their sizes of at
least two would give $`n\ge12`$. Thus at most five are pairwise
disjoint. In a laminar family, shores at each inclusion depth are
disjoint, so every laminar family of eligible six-cut shores has at
most $`5\cdot2046=10230`$ members. This bounds regions in such a
family, not their individual sizes or the number of arbitrary
crossing shores.

**Positive gluing from seven balanced types.** There is also a
sufficient condition at the other end of the support range: any
collection of six-port fragments, each supporting at least seven
balanced types, has a positive contraction under every complete
wiring of its ports. No connectivity hypothesis on the fragments
or quotient is needed for this assertion.

A perfect matching of the six ports is compatible with a balanced
type when every pair crosses its two triples. There are fifteen
perfect matchings, each compatible with four balanced types, and
each type is compatible with six matchings. Two distinct types are
compatible with exactly two common matchings: orient their triples
to intersect in two ports, match that two-port intersection to the
opposite two-port intersection in either order, and match the two
remaining singleton intersections together. If three types are
missing, the union of their compatible matchings therefore has size
at most $`18-6+2=14`$. With fewer missing types it also has size
less than fifteen. Hence some matching is compatible only with
supported types.

Choose such a matching in every fragment. The chosen local pairs
and the external wires form disjoint circuits on the port
incidences. Orient each circuit. Its signs are opposite on each
local pair, so the resulting boundary type of every fragment is
one of its four supported balanced types. Extend these boundary
states independently inside the fragments. This gives a flow on
the full wiring, including wiring with quotient loops. The uniform
coordinate is irrelevant. In particular, a six-cut of a
counterexample cannot have seven supported balanced types on both
sides. The support count of six remains between this gluing
criterion and the preceding small-support reduction.

**Safe full pairings bound the support.** In the same minimal
4-edge-connected counterexample, every six-cut shore supports at most eight balanced
types. The bound improves to seven if the exterior has at most one
pair of ports at a common vertex, and to six if its six port
endpoints are distinct. Here the exterior is the shore retained
when the other shore is replaced by three pairing edges.

For either shore $`H`$, closing all six ports by a perfect matching
fails 4-edge-connectivity if and only if that matching contains a
pair incident to one vertex of $`H`$. To prove the forward
direction, let a proper nonempty internal shore have internal cut
size $`d`$, contain $`a`$ ports, and have $`j`$ new pairing edges
crossing its cut. A cut of size at most three forces $`d=3`$ and
$`j=0`$. Thus $`a`$ is even, while the original cuts give
$`3+a\ge5`$ and $`3+6-a\ge5`$. Hence $`a=2`$ or $`4`$.
The side with two ports is an original five-cut, whose complement
in $`G`$ contains at least two vertices. It must be a singleton.
Its two ports are paired together, as asserted. Conversely, such
a pair becomes a loop at a vertex with three internal edges, so
the singleton cut has size three.

The coincident pairs are disjoint, since each vertex has at most
two ports. With zero, one, two or three such pairs, respectively,
the number of unsafe matchings is zero, three, five or seven:
each prescribed pair belongs to three matchings, two prescribed
pairs belong to one, and all three belong to one. One missing
balanced type forbids six matchings from being fully supported;
two missing types forbid ten; three forbid at most fourteen by
the preceding incidence calculation. Consequently a fully
supported matching safe on the exterior exists if the removed
shore supports at least nine types, at least eight when the
exterior has at most one coincident pair, or at least seven when
it has none.

Closing the exterior by such a matching gives a smaller
4-edge-connected graph. A flow on it realizes one of the matching's
four balanced types, all supported by the removed shore, and
would extend to $`G`$. Thus the smaller graph has no flow,
contradicting minimality and proving all three bounds. Uniform
states play no role in this argument.

**The exact six-type exception to one-pair reduction.** Suppose a
shore supports exactly six balanced types. The earlier one-pair
closure still gives a missing four-port type and the bound
$`|S|\ge(n-1)/5`$, except possibly in the following configuration:
the four missing types are precisely the four states of a port
perfect matching $`M`$, and every pair of $`M`$ has coincident
internal endpoints. This identifies a residual configuration;
it does not assert that a graph with it exists.

Indeed, fix one of the four missing types $`P`$. Each of the
other three missing types gives a distinct closing pair by the
earlier symmetric-difference construction. If one pair has distinct
endpoints, the complete four-port reduction already proved applies.
Otherwise the three pairs are disjoint coincident pairs and form
$`M`$. They cross $`P`$, and the other three missing types are
obtained by reversing one pair at a time in $`P`$. These are
exactly the remaining three types compatible with $`M`$.
Conversely, for these four missing types the possible closing
pairs are exactly the three pairs of $`M`$, so none has distinct
endpoints in the stated configuration.

There is also a symbolic classification of six-type supports that
contain no full matching section. Distinguish port 6 and identify
the type $`6ab`$ with edge $`ab`$ of $`K_5`$ on the other ports.
The matching $`\{6i,ab,cd\}`$ has as its four types the edges of
the four-cycle between $`\{a,b\}`$ and $`\{c,d\}`$.
Thus the question is to classify six-edge graphs on five vertices
with no four-cycle. Such a graph cannot have maximum degree at
most two. A vertex of degree three has three neighbors inducing
at most one edge, since a two-edge path among them would form a
four-cycle with that vertex. Its unique nonneighbor meets at
most one of those neighbors for the same reason. There would
then be at most five edges in total, a contradiction. Hence a
vertex of degree four exists; the two remaining edges must be
disjoint. The graph is exactly two triangles sharing that vertex.
Its four missing edges form a four-cycle. Therefore the six-type
supports without a full matching section are exactly complements
of the four-type sections of perfect matchings. This classification
uses no finite enumeration.

In the triple-coincident residual configuration, the three port
vertices have internal degree three and every other vertex has
degree five. Full closure by $`M`$ adds three loops, and its
boundary types are all missing, so the internal graph $`H`$
itself has no nowhere-zero 3-flow. It is 3-edge-connected. Moreover,
every internal three-cut isolates one of the three cubic vertices:
the number of ports on either side is even, so the same cut
calculation forces a two-port side, which the original essential
six-connectivity makes a singleton. The one-pair reduction stops
at this configuration; the four-copy transfer below removes its
three-cuts at the cost of increasing its order. In particular, the
assertion that every bridgeless graph with at most three three-edge
cuts has a 3-flow is already an equivalent version of the original
conjecture, not an available extension theorem; see Kochol's
[Theorem 1.7 in his research summary](https://www.avcr.cz/export/sites/avcr.cz/cs/veda-a-vyzkum/.content/dsc/dsc-teze/kochol_teze_dsc.pdf)
and the explicit attribution preceding
[Li--Ma--Shi--Wang--Wu, Theorem 2.5](https://www.lijiaao-dm-nk.com/pdf/pub/Jiaao27_3flow_critical_EJC22.pdf).

**When the three cubic vertices form a path.** The residual
configuration does admit a further reduction if its cubic vertices
induce $`x-y-z`$. It gives

```math
|S|\ge\frac{n+14}{5}
```

under vertex minimality among either all 4-edge-connected or all
5-edge-connected counterexamples. No inclusion minimality of
$`S`$ is required here. A triangle on these vertices is impossible:
its three-edge boundary would be a nontrivial three-cut of $`H`$
with neither side a cubic singleton.

Contract the path to one vertex $`w`$ in a graph $`K`$. Its five
incident edges are the two external edges at $`x`$, the unique
external edge at $`y`$, and the two external edges at $`z`$.
The graph $`K`$ is 5-edge-connected. Indeed, the preimage in
$`H`$ of a proper cut of $`K`$ contains either all three cubic
vertices or none. The side containing none has no original six-cut
ports, so its cut in $`H`$ is a cut in $`G`$ and has size at
least five. Parallel edges created by contraction are allowed.

A modulo-three orientation of $`K`$ lifts to $`H`$ precisely
when its minority edge at $`w`$ is the edge originally incident
to $`y`$. At a cubic vertex all three signs agree; along the path
the signs at $`x,z`$ agree and are opposite to those at $`y`$.
This gives four equal external signs and the opposite sign at the
middle edge, and these signs also suffice to orient the path.
Since $`H`$ has no flow, this minority position is missing from
the five-port support of $`K-w`$.

The fragment $`K-w`$ has $`|S|-3`$ vertices and a
5-edge-connected cap. Li's five-copy construction therefore gives
a 5-edge-connected graph without a 3-flow on
$`5(|S|-3)+1=5|S|-14`$ vertices. The indicated minimality of
$`G`$ gives the bound. The cases in which the cubic vertices
induce one edge or no edges are not resolved by this contraction.

**A dichotomy according to the uniform coordinate.** The
triple-coincident six-type residual has a stronger size bound when
its uniform coordinate is zero. Under vertex minimality among all
4-edge-connected counterexamples,

```math
|S|\ge\frac n2+1.
```

Let $`x,y,z`$ be the three cubic vertices of its internal graph
$`H`$. Add a new vertex $`r`$ joined once to each of them,
obtaining $`J`$. A 3-flow on $`J`$ would give equal nonzero
outward signs on the three edges at $`r`$. At each of $`x,y,z`$,
the corresponding boundary contribution can be replaced by two
equal port signs, the same at all three vertices: in
$`\mathbb F_3`$, two copies of a sign sum to its negative.
This would be a uniform six-port state of $`H`$, contrary to
the hypothesis. Thus $`J`$ has no 3-flow.

Contract $`rx`$. The resulting graph is
$`K=H+xy+xz`$, with the two added edges distinguished even when
they are parallel to old edges. It is 4-edge-connected: all
three-edge cuts of $`H`$ isolate one of $`x,y,z`$, and each
is crossed by an added edge; every other proper cut already has
size at least four. At the degree-five vertex $`x`$, a flow whose
minority is one of its three original edges has equal signs on
the two added edges. Such a flow lifts through the cubic vertex
$`r`$ to $`J`$. Therefore those three minority positions are
missing; the five-port fragment $`F=K-x`$ supports at most the
two remaining positions. Its cap is 4-edge-connected, and it has
$`|S|-1`$ vertices.

Relabel two copies of $`F`$ so that their minority supports are
disjoint, which is possible for two sets of size at most two among
five positions. Their gluing has no flow and is 4-edge-connected.
For completeness, every proper internal cut of a five-port
fragment with a 4-edge-connected cap has size at least two:
$`d+a\ge4`$ and $`d+5-a\ge4`$. A cut meeting both copies
partially therefore has size at least four; one meeting just one
partially has the size of a capped cut, at least four; and the
cut separating the intact copies has size five. The resulting
graph has $`2(|S|-1)`$ vertices, proving the bound by minimality.
In particular, this residual cannot occur on a shore of size at
most $`n/2`$. The size comparison requires global
four-connectivity minimality: $`K`$ has degree-four vertices at
$`y,z`$, so five-connectivity minimality alone cannot be used.

If instead the uniform state is supported, the internal graph
$`H`$ is 3-flow-critical under either of the two global minimality
hypotheses. It already has no 3-flow and is 3-edge-connected. For
any internal edge $`e`$, the smaller graph $`G/e`$ retains the
relevant edge connectivity and so has a 3-flow. If $`H/e`$ had
no 3-flow, all four types of the matching $`M`$ would still be
absent from its six-port support: each port pair has zero sum in
such a state, including when contraction identifies port vertices,
so the internal restriction would be a 3-flow of $`H/e`$.
Every other possible type is one of the six balanced types or
the uniform type already supported by $`H`$. Hence every boundary
state of $`H/e`$ occurring in a flow of $`G/e`$ extends through
$`H`$, giving a flow of $`G`$, a contradiction. Thus $`H/e`$
has a 3-flow for every internal edge $`e`$. This criticality
does not resolve the remaining uniform-positive case with one
edge or no edges among the three cubic vertices.

**Kochol's four-copy transfer bounds every residual shore.**
Every triple-coincident residual, with either value of the uniform
coordinate and any adjacency pattern among its three cubic
vertices, satisfies

```math
|S|\ge\frac n4
```

under vertex minimality among all 4-edge-connected counterexamples.
This uses the construction in Kochol's
[2000 author preprint, Theorem 12.5, printed page 19](https://www.mat.savba.sk/preprints/2000/00-18.PS),
published as Theorem 9.1 in
*Superposition and constructions of graphs without nowhere-zero
$`k`$-flows*. [Journal article](https://doi.org/10.1006/eujc.2001.0563).
The following specialization proves the needed connectivity and
exact vertex count directly; it does not require the residual
graph to be a minimum counterexample in a marked class.

For a graph $`L`$ with distinct vertices $`a,b`$, form
$`D(L;a,b)`$ from two disjoint copies of $`L`$ by adding the four
edges of $`K_{2,2}`$ between their copies of $`\{a,b\}`$.
There are no new vertices or vertex identifications. If $`L`$
has no nowhere-zero 3-flow, neither does $`D(L;a,b)`$. Indeed,
restricting a hypothetical flow to one copy leaves possible
nonzero boundary only at $`a,b`$. Their boundary values sum to
zero and cannot both vanish, since that would give a flow on
$`L`$. Replace that copy by an edge between $`a,b`$ carrying
the same nonzero terminal boundary values. Doing this for both copies
produces a nowhere-zero 3-flow on $`K_4`$, consisting of the
two replacement edges and the four added edges. This is
impossible: a cubic graph with a nowhere-zero 3-flow is
bipartite, because all three outward signs agree at each vertex.

Suppose additionally that $`L`$ is 3-edge-connected, every
three-edge cut isolates a cubic vertex, and $`a,b`$ are cubic.
Then the three-edge cuts of $`D(L;a,b)`$ are exactly the
singleton cuts of the undesignated cubic vertices in its two
copies. A cut partial in both copies has at least six internal
crossing edges. A cut separating two intact copies has size
four. For a cut partial in just one copy, its internal cut has
size at least three. Equality can occur only at a cubic
singleton or its complement. If that vertex is $`a`$ or $`b`$,
exactly two added edges also cross, giving size five. Otherwise,
the added edges contribute either zero or four, and contribution
zero leaves precisely that cubic singleton on one side of the
full cut. This proves the claim and also excludes cuts of size
one or two.

Apply this operation to the residual $`H=G[S]`$ with designated
cubic vertices $`x,y`$. The graph $`H_1=D(H;x,y)`$ has no
3-flow, has $`2|S|`$ vertices, and has exactly two cubic vertices,
the copies $`z_1,z_2`$ of $`z`$. Its only three-edge cuts isolate
these vertices. Now put

```math
H_2=D(H_1;z_1,z_2).
```

The same argument shows that $`H_2`$ has no 3-flow and is
4-edge-connected. It is 5-regular, with exactly $`4|S|`$
vertices: each of the original cubic vertices gains two incident
edges at one of the two stages, and all other degrees remain
five. Global four-connectivity minimality gives $`n\le4|S|`$.
The constructed graph has four-edge cuts, so this comparison
does not follow from minimality only among 5-edge-connected
counterexamples.

Consequently every six-cut shore with at most six supported
balanced types satisfies $`|S|\ge(n-1)/5`$ under the stated
global four-connectivity minimality and simple essential-core
hypotheses. For at most five types, or six outside the
triple-coincident exception, use the one-pair reduction. In the
exception use $`n/4\ge(n-1)/5`$. Thus the earlier bound of
10,230 members applies to any laminar family of these shores,
including all six-type residuals. This bounds the number of
regions in such a family, not the sizes of the remaining atoms
or the existence of the residual nonflow graph itself.

**Inclusion-minimal shores under five-connectivity minimality.**
There is a restricted shore-size conclusion that needs only vertex
minimality among 5-edge-connected counterexamples. Suppose $`G`$
has this minimality and retains the stated simple, 5-regular,
essentially six-edge-connected structure. Let $`S`$ be a six-cut
shore containing no proper nonempty six-cut shore. Suppose the
one-pair reduction applies: its balanced support has at most five
types, or it has six types outside the triple-coincident exception.
Then $`|S|\ge(n-1)/5`$ still follows.

Let $`F`$ be the resulting four-port fragment. In its cap, every
cut except the cap singleton has size at least five. Indeed, with
the cap vertex outside a proper nonempty $`X\subsetneq S`$,
closing the selected pair leaves the original cut size unchanged
unless both endpoints belong to $`X`$, in which case it decreases
the size by two. A resulting cut of size at most three was already
excluded by the earlier cap proof. A resulting four-cut would be
an original six-cut at $`X`$, contrary to the choice of $`S`$.
The only remaining four-cut is $`X=S`$.

Duplicate any remaining port. This adds an edge from the cap to
its internal endpoint, so the resulting five-port cap is
5-edge-connected. The duplicated-port conversion of the missing
four-port type gives a missing minority position without adding
vertices. Substituting five copies of this fragment for the outer
vertices of Li's gadget preserves 5-edge-connectivity. To see this
directly, the fragment of a five-port 5-edge-connected cap has
every proper internal cut of size at least three: the two capped
cuts give $`d+a\ge5`$ and $`d+5-a\ge5`$. Gluing two such
fragments has cuts of size at least six when both sides are
partial, at least five when only one is partial, and five when
it separates the intact fragments. Apply this observation at each
substitution into the 5-edge-connected gadget. Its missing-minority
property still prevents a flow. The resulting counterexample has
$`5|S|+1`$ vertices, so five-connectivity minimality gives the
claimed bound.

This argument does not transfer the arbitrary-shore size bound or
the 10,230-member laminar bound to five-connectivity minimality.
Only the support order and 2046 chain bound hold for all six-cut
shores under that minimality; the new size bound additionally
requires inclusion minimality and the stated support condition.

These reductions give the stated shore-size bounds. They do not
assert that every six-cut shore supports at most six balanced
types, or bound the sizes
of the remaining atoms. In particular, one cannot assume that
all full pairings of six ports preserve connectivity: pairing
coincident endpoints can create a loop and leave a three-edge
cut. In the arguments using four-connectivity minimality, the
original 4-edge-connected class is retained in the comparison;
the constructed counterexample need not
be 5-regular or simple. Two internal reviewers independently read
the complete written argument on November 29, 2026, including the
missing-type pigeonhole, cap connectivity, minimality comparison,
no-uniform pentagon doubling, support-order and laminar bounds,
seven-type positive gluing, safe full-pairing support bounds,
the symbolic four-cycle classification, the triple-coincident
residual structure, the inclusion-minimal-shore argument under
five-connectivity minimality, the cubic-path contraction with
its exact minority condition and vertex count, and the uniform-coordinate
dichotomy with its two-copy size bound and contraction-criticality
argument. The latter review checked the distinct four- and
five-connectivity minimality scopes. These are written-proof reviews,
without Lean verification or a graph census.

On November 29, 2026, the coordinating reviewer and the independent
five-flow reviewer also read Kochol's cached original preprint,
Theorem 12.5, and audited the saved four-copy specialization.
Both checked its nonflow argument, all cut cases, exact vertex
count, global four-connectivity minimality scope, and the extension
of the shore-size and 10,230-member laminar bounds to all supports
of at most six balanced types. The published Theorem 9.1 numbering
is cited through da Silva and Lucchesi's source attribution; these
source reviews read the author preprint itself. No computational
test or Lean verification was performed for this written deduction.

## A computable section in a 5-regular graph

Let $G$ be loopless and 5-regular. Fix a set $A$ of vertices required to
have integer divergence $+3$, and require divergence $-3$ on its complement
$B$. Write $Z_{A,B}$ for this section count. It is zero unless
$`|A|=|B|`$ and both induced graphs are pseudoforests.

The existence characterization by pseudoforests and matched transversals
already appears in **Ahanjideh–Kovács, Lemma 3.2**, with the orientation
construction in Lemma 3.1, for simple 5-valent graphs:
[arXiv:2603.24175v2, §3](https://arxiv.org/html/2603.24175v2#S3).
The tree-component formulation in the earlier repository note is the same
criterion in that setting. It should not be credited as a new discovery.
The counting below uses that construction as a dependency; parallel edges
are distinguished throughout.

Let $u(A,B)$ be the total number of unicyclic components in the two
induced graphs. Make a matrix $M$ with rows indexed by the tree components
of $G[A]$ and columns indexed by those of $G[B]$, with $M_{ij}$ the number
of original edges between those components. Then

```math
Z_{A,B}=2^{u(A,B)}\mathop{\mathrm{perm}}M.
```

Here the empty permanent is 1. The matrix is square: 5-regularity and
equal shore sizes imply equal internal edge counts, and for a pseudoforest
the number of tree components is its vertex count minus its edge count.

To count, a vertex of divergence $+3$ has indegree one; a vertex of divergence $-3$
vertex has outdegree one. Each tree component has precisely one unused
internal indegree or outdegree quota, respectively. A crossing edge directed
from $B$ to $A$ uses one quota of each kind. Choosing all such edges is
therefore a perfect matching of tree components, with $M_{ij}$ choices of
the actual edge for a matched pair. All other crossing edges go from $A$
to $B$. Once these choices are made, each tree has a unique orientation:
away from its selected endpoint in $A$, toward it in $B$. Each unicyclic
component has exactly two cycle directions, and every attached tree is
then forced. These choices are reversible from the resulting orientation,
so there is no overcounting. This proves the formula, including two-edge
cycles in multigraphs.

Summing over the ordered bisections gives

```math
Z_3(G)=\sum_{\substack{A\subseteq V(G)\\|A|=|V(G)|/2}}Z_{A,V(G)\setminus A}.
```

Every summand is nonnegative. The remaining universal assertion is that
at least one summand is positive for every 4-edge-connected 5-regular
graph. Selecting a successful bisection by assuming its permanent is
positive would assume this assertion. A proof must supply a structural
selection or exchange argument that establishes Hall's condition.

## Maximizing the cut can select only zero sections

The existing 26-vertex Hall control provides a stronger obstruction than
failure of an arbitrary bisection: **its maximum cut is unique up to
reversal, is a bisection, and has zero orientation section.** Thus even
an exact maximum-cut or maximum-bisection rule need not select a positive
section in a simple 5-edge-connected graph.

Here is a direct proof using the block definition in
[verify.py](verify.py). In one 13-vertex block, the four pair edges are
$`(5,6),(7,8),(9,10),(11,12)`$. Their endpoints have the respective
common star-neighbor pairs $`(0,1),(0,2),(2,4),(1,4)`$.
Choose one triangle through each pair edge. These four triangles are
edge-disjoint, so every cut leaves at least four edges monochromatic.
If a pair edge crosses a cut, both of its common-neighbor triangles
require a monochromatic star edge, and these two star edges are distinct.
The other three pair triangles each require a further monochromatic edge.
They cannot share an edge with the first pair's triangles. Hence a cut
crossing any pair edge leaves at least five monochromatic edges.

A block has 29 edges. It has a cut of size 25 separating the five stars
from the other eight vertices. Equality requires all four pair edges
monochromatic and all 25 star edges crossing. The star-incidence graph is
connected, so these requirements force that standard coloring or its
reverse. Connectivity can be seen directly: stars 0, 1, 3 and 4 meet
vertex 5, and star 2 connects to star 0 through vertex 7.

In the full graph a cut has at most $`25+25+7=57`$ edges. Equality
requires both blocks to use standard colorings and all seven interblock
edges to cross. This forces the two blocks to have opposite standard
colorings, giving exactly the displayed bad bisection and its reverse.
The five isolated tree components from the first block have only four
neighboring opposing tree components. Hall's condition fails, so the
section count is zero. The original checker establishes simplicity and
5-edge connectivity of this graph.

An independent agent reviewed this argument on November 29 and separately
enumerated all 8,192 block colorings, confirming exactly the two stated
maximizers. This review concerns this obstruction, not a full conjecture
resolution. The example is kept here as a diagnostic for choosing tensor
sections; priority for this extra observation has not been established.

## Exact replay and scope

[tensor_sections.py](tensor_sections.py) performs sparse tensor contractions
with arbitrary-precision integers. It also implements the permanent formula
and extracts an orientation by repeatedly choosing a positive restricted
section. It uses no numerical rank test or approximate tensor compression.

```sh
python3 research/tutte-three-flow/verify.py
python3 research/tutte-three-flow/tensor_sections.py
```

The replay checks all 20 bisection sections of $K_6$ against direct edge
orientation enumeration; the total is 80. Five parallel edges give two
sections of size 5. For the existing 26-vertex Hall control, the displayed
bisection still has count zero, while the full contraction is **7,369,824**.
An independent enumeration of the five stars and four pair edges in each
13-vertex block reproduces every entry of its boundary tensor; gluing the
two identical blocks gives the same total as its squared norm.

The extracted orientation has positive-divergence side

```math
A=\{5,6,7,8,9,10,12,16,18,20,23,24,25\},
```

whose section has **142** orientations. Its count is checked both by the
permanent formula and by the constrained tensor contraction. The script
prints a full edge-direction certificate and checks every vertex equation.
This demonstrates that the earlier failed section is not a failed graph.
It is a finite control, not a general selection theorem.

The source check also read the primary 2015 5-regular equivalence, the
September 2026 forbidden-cut result and the November modular-orientation
revision linked in [README.md](README.md). None of those sources supplies
the missing general selection statement. Both repository catalogues were
checked at main `f58b5be` and research `346b952`; no published resolution
of the target was present. The matching characterization attribution is
corrected here and on the landing page. No full proof, independent review
of a new resolution, or Lean verification is claimed.
