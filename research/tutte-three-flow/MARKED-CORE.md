# A globally minimal marked core and its rigid six-port section

This is a supporting reduction toward Tutte's original conjecture
that every 4-edge-connected graph has a nowhere-zero 3-flow. It does
not prove nonvanishing of the remaining tensor section. In particular,
the six-type support identified below is not excluded.

## The counterexample class and source scope

A marked graph is a finite bridgeless multigraph $`H`$ with a set
$`S\subseteq V(H)`$ of at most three vertices such that every
three-edge cut separates $`S`$: both shores contain a mark. Loops
may be deleted. The assertion that every such marked graph has a
nowhere-zero 3-flow is equivalent to the original conjecture.
We use a counterexample minimizing

```math
\mu(H)=|V(H)|+|E(H)|
```

over this entire marked class. This is a different minimum from a
vertex-minimum restricted to 4- or 5-edge-connected graphs. A shore
extracted from one of those graphs is not assumed to have marked
minimality.

The equivalence and the conclusion that a minimum marked
counterexample is 3-connected, cyclically 4-connected and cyclically
7-edge-connected are stated in the published
[da Silva--Lucchesi, *3-Flows and Combs*, JGT 77 (2014), 260--277](https://doi.org/10.1002/jgt.21785).
The antecedent primary
[da Silva thesis, *Fluxos Inteiros e Colorações* (2009)](https://www.servidores.ufscar.br/candida/publications/phd-thesis.pdf)
defines this size minimum and gives the regularity argument in
Lemma 3.13, printed pages 42--43: the graph is simple, its marked
vertices have degree three, and every other vertex has degree five.
Its Lemma 3.8 gives flowability after every proper vertex
identification. We use these regularity and identification arguments,
and the published cyclic-seven conclusion. **We do not import the
thesis's stronger cyclic-eight claim.** The published abstract and
the cited thesis arguments were read; the published full proof was
not available for this source check. No priority claim is made for
the minimum-counterexample framework.

Here cyclically 7-edge-connected means that a cut of size at most
six has a forest shore. If a nonempty forest shore has $`n_3`$
cubic vertices, $`n_5`$ quintic vertices and $`c`$ components, then

```math
|\delta(X)|=n_3+3n_5+2c.                       \tag{1}
```

In particular, a forest shore with a cut of size three is a cubic
singleton; one of size four is an adjacent cubic pair. A forest
shore of size five is a quintic singleton or a path of three cubic
vertices. The latter possibility requires all three marks.

For completeness, the vertex-identification consequence follows
directly from the marked hypothesis. Identify a set of at least two
vertices and delete resulting loops, replacing its marks by the
identified vertex if necessary. A cut of the new graph lifts to a
cut of $`H`$, so bridgelessness and separation of the image of
$`S`$ by every three-cut persist. The size decreases. Therefore
the identified graph has a flow. This does not assert that its
flow lifts through the identification.

## There are exactly three cubic marks

We use Mader's local-connectivity splitting-off theorem, in the form
of [Király--Lau, Theorem 2.3](https://cs.uwaterloo.ca/~lapchi/papers/ori.pdf):
at a vertex of positive degree other than three, with no incident
bridge, an incident pair can be split while preserving all local
edge connectivities between other vertices. Splitting replaces
$`av,vb`$ by $`ab`$. Any nowhere-zero 3-flow of the split graph
lifts along $`a,v,b`$, with cancelling contributions at $`v`$.
Created loops can be deleted and restored as oriented closed
trails when lifting. Thus a split of a nonflow graph remains a
nonflow graph. Each split reduces $`\mu`$ by one, before any
additional loop deletion.

Regularity first excludes $`|S|=1`$: the cubic mark's singleton
three-cut cannot separate the one-element set $`S`$.

Suppose $`S`$ is empty. By (1), no cut of size at most four is
possible: its forest shore would have to contain a cubic vertex.
Thus $`H`$ is 5-edge-connected and 5-regular. Split once at a
vertex $`v`$, then once at a different vertex $`w`$. The first
split preserves local connectivity at least five between every
two vertices other than $`v`$, and leaves $`v`$ of degree three.
The intermediate graph is 3-edge-connected, so the second split
at the degree-five vertex $`w`$ satisfies Mader's hypotheses.
After it, all ordinary vertices still have pairwise local
connectivity at least five, and all pairs not involving $`w`$
retain local connectivity at least three. The graph remains
3-edge-connected because $`w`$ has degree three.

Any three-cut now has a shore contained in $`\{v,w\}`$: it
cannot separate two ordinary vertices. The two-vertex shore has
even cut size, since both vertices have degree three. Hence every
three-cut isolates $`v`$ or $`w`$. Marking these two vertices
gives a smaller member of the marked class with no flow, a
contradiction. There are enough ordinary vertices for this
argument: a simple 5-regular graph has at least six vertices.
Loop deletion does not change any cut, and the retained local
connectivities preclude a new cubic ordinary singleton.

Suppose next that $`S=\{x,y\}`$. A cut of size at most four has
a forest shore containing only these cubic marks, by (1).
Consequently any two ordinary vertices have local connectivity
at least five. Split once at an ordinary degree-five vertex $`v`$.
The split graph is 3-edge-connected: cuts separating two vertices
other than $`v`$ retain size at least three, and $`v`$ itself
has degree three. Ordinary vertices other than $`v`$ retain
pairwise local connectivity at least five. A three-cut must
therefore have a shore contained in $`\{x,y,v\}`$.

Two of these cubic vertices have an even cut. The whole triple
could have cut size three only if it contained three internal
edges. Before splitting, that would require the triangle
$`xyv`$, since $`H`$ is simple; splitting at $`v`$ cannot
increase the number of edges within this triple. Such a triangle
is impossible. It has a five-edge boundary and is cyclic, so its
complement would be a forest. That complement has only quintic
vertices; (1) would make it a singleton. This would give a simple
graph on four vertices with a degree-five vertex, a contradiction.
Thus every resulting three-cut isolates one of $`x,y,v`$.
The smaller graph with these three marks again contradicts
minimality.

It follows that

```math
|S|=3,
\qquad \deg_H(s)=3\ (s\in S),
\qquad \deg_H(t)=5\ (t\notin S).              \tag{2}
```

This is a reduction within the globally minimal marked class.
It does not assert that a previously chosen minimum in a different
class has exactly three cubic vertices.

## All eight nonzero terminal-charge fibres are positive

Write the three marks as $`S=\{x,y,z\}`$. For a zero-sum vector
$`\beta\in\mathbb F_3^S`$, let $`N_H(\beta)`$ count assignments of
nonzero values to the edges of $`H`$ that conserve flow at every
unmarked vertex and have outgoing charge $`\beta(s)`$ at each mark.
Then marked minimality gives the exact support statement

```math
N_H(0,0,0)=0,
\qquad
N_H(\beta)>0
\quad\text{for every nonzero }\beta
\text{ with }\beta(x)+\beta(y)+\beta(z)=0.       \tag{3}
```

For the six permutations of $`(1,-1,0)`$, identify the two marks
intended to have nonzero charges. The smaller graph has a flow.
Restore any edge deleted as a loop with a nonzero value. Conservation
holds at the third mark and the two restored charges sum to zero.
They cannot both vanish, since that would give a flow of $`H`$.
Global sign reversal gives both signs of this terminal vector.

The two remaining vectors $`(1,1,1)`$ and $`(-1,-1,-1)`$ require
a coupled construction. Add a new vertex $`t`$ and the three edges
$`tx,ty,tz`$, obtaining $`H^Y`$. The old marks now have degree
four, $`t`$ has degree three, and the ordinary vertices retain
degree five. For $`A\subseteq V(H)`$, with $`t\notin A`$,

```math
|\delta_{H^Y}(A)|
=|\delta_H(A)|+|A\cap S|.                    \tag{4}
```

The only cuts of $`H^Y`$ of size at most four isolate $`t`$
or one old mark. Indeed, $`A=V(H)`$ isolates $`t`$. Otherwise
the old cut has size at most four and has a forest shore by
cyclic-seven connectivity. Formula (1) makes that shore a cubic
singleton or an adjacent cubic pair. A singleton has new cut size
four when it is $`A`$, and five when its complement is $`A`$.
An adjacent pair has new cut size six or five, respectively.

Consequently every two ordinary vertices have local edge
connectivity at least five, each old mark has local connectivity
at least four to every other vertex except $`t`$, and $`t`$
has local connectivity three to every other vertex.

Completely split off the three old marks, one at a time. At an
unprocessed degree-four mark, Mader's theorem applies. Its first
split leaves degree two and preserves all connectivities between
other vertices. No incident edge at this degree-two vertex is a
bridge: such a bridge would separate two other vertices, or would
isolate the degree-two vertex itself. Both are impossible. Its
two remaining edges can therefore be smoothed, and the isolated
vertex deleted. The retained local connectivities prevent loops
from consuming degree at an ordinary vertex, at $`t`$, or at an
unprocessed old mark: their non-loop cut sizes must remain at least
five, three, or four, respectively.

The final graph $`J`$ has the ordinary vertices and $`t`$.
Ordinary pairs still have local connectivity at least five, and
$`t`$ has connectivity three to them. Thus $`J`$ is bridgeless
and every three-cut isolates $`t`$. Marking $`t`$ and any one
ordinary vertex makes it a member of the marked class. There are
ordinary vertices available: simplicity and a quintic vertex give
$`|V(H)|\ge6`$. Its size is strictly smaller:

```math
|V(J)|=|V(H)|-2,
\qquad |E(J)|=|E(H)|-3,
\qquad \mu(J)=\mu(H)-5.                      \tag{5}
```

Minimality gives a flow of $`J`$, which lifts through all the
splittings to $`H^Y`$. At its cubic vertex $`t`$, the three
outgoing values are equal and nonzero. Removing the three star
edges therefore leaves equal nonzero charges at $`x,y,z`$.
Reversal supplies the other sign and proves (3).

This is a statement about all three marked terminals at once.
Positivity of these eight fibres does not prove positivity of the
zero fibre, and no such inference is used below.

## Contracting a cubic--quintic edge gives a rigid pair

Choose a cubic mark $`x`$ and an adjacent quintic vertex $`v`$.
Such an edge exists: a cubic vertex cannot have all three neighbors
among only two other marks in a simple graph. Let
$`K=H/xv`$, with identified vertex $`w`$. Then $`w`$ has
degree six, the other two marks remain cubic, and all other
vertices are quintic. The marked identification argument gives a
nowhere-zero 3-flow of $`K`$.

Label the two remaining incidences formerly at $`x`$ by 1 and 2.
In every flow of $`K`$, their outgoing values at $`w`$ are
opposite. Indeed, if they were both $`a\in\mathbb F_3^*`$,
restoring the edge $`xv`$ with outgoing value
$`-2a=a\ne0`$ at $`x`$ would satisfy conservation at $`x`$.
Conservation at $`v`$ would then follow from conservation at
$`w`$, giving a flow of $`H`$.

Cyclic-seven edge connectivity survives this contraction. If
both shores of a cut in $`K`$ had cycles, both lifted shores in
$`H`$ would have cycles: contracting an edge in a forest cannot
create a cycle. We do not infer that $`K`$ is itself a globally
minimal marked counterexample; it is flowable.

Put $`F=H-\{x,v\}`$ and retain the six incidences of its cut as
labeled ports. Conservation permits eleven types up to global
sign reversal: one uniform type and ten balanced $`3+3`$ types.
The tensor of $`F`$ is nonzero, and its support lies in the six
balanced types in which ports 1 and 2 have opposite signs. Call
this six-element set $`U`$. Equivalently, the uniform coordinate
and all four balanced coordinates having equal signs at 1 and 2
vanish. This is an all-flow statement, not a condition on a
single orientation or one cycle-reconfiguration component.

## At least fourteen full pairings have positive contraction

A full pairing joins the six ports in three pairs, producing
three new edges on $`V(F)`$. A pair is *coincident* if its two
ports have the same endpoint in $`F`$; its new edge is a loop.

Each remaining cubic mark of $`F`$ has at most one port. Otherwise
it is adjacent to both $`x`$ and $`v`$, forming a triangle with
two cubic vertices and one quintic vertex. That triangle has cut
size five. Its complement contains the third cubic mark, and
(1) shows that a forest complement of size-five boundary is
impossible. This contradicts cyclic-seven connectivity. Every
quintic endpoint has at most two ports by simplicity. A coincident
pair must use one of the two ports formerly incident with $`x`$
and one formerly incident with $`v`$. Hence there are at most two
coincident pairs, and they are disjoint.

**Claim.** Every full pairing with at most one coincident pair
has positive contraction with the tensor of $`F`$.

To prove the topological part, let $`J`$ be its paired graph and
consider a proper nonempty shore $`A\subset V(F)`$. Write
$`d=|E_F(A,V(F)\setminus A)|`$, let $`a`$ be its number of
ports, and let $`j`$ count the added pairing edges crossing it.
Complement $`A`$ if necessary so that $`a\le3`$. The new cut
has size $`s=d+j`$, while its old cut in $`H`$ has size

```math
d+a=s+2k,
\qquad k=(a-j)/2\in\{0,1\}.                \tag{6}
```

Suppose $`s\le3`$. The old cut has size at most five, so one
shore is a forest. The complement of $`A`$ in $`H`$ contains
$`x,v`$ and at least one further vertex. If it were a forest,
(1) would give boundary at least six, with equality possible
only for the two-vertex tree $`xv`$. It therefore cannot be
the forest shore. Thus $`H[A]=F[A]`$ is a forest containing
at most the two remaining cubic marks.

There is no proper zero-cut: (6) would give an old cut of size
at most two. A new one-cut would give an old three-cut, so its
forest shore would be a cubic singleton. But then $`k=1`$
requires at least two ports at that singleton, contrary to its
port bound. Thus $`J`$ is connected and bridgeless. Two-cuts
are allowed in the marked class.

If $`s=3`$ and $`k=0`$, the forest shore is an old cubic
singleton. If $`s=3`$ and $`k=1`$, it has old cut size five.
Formula (1), with at most two cubic vertices, forces a quintic
singleton. Its two ports must be paired together. After deleting
that loop it becomes a new cubic vertex, and no cut changes.
These are the only new three-cuts.

Mark the two old cubics and, if present, this one new cubic.
Every three-cut isolates one mark, so separates the marked set.
The paired graph has two fewer vertices than $`H`$ and four
fewer edges even before loop deletion. It is therefore a smaller
member of the marked class, and must have a nowhere-zero 3-flow.
Restoring any deleted loop and opening the three paired edges
gives a supported state of $`F`$ compatible with the chosen
pairing. This proves the claim.

There are fifteen full pairings. At most one contains both of
the possible coincident pairs: after fixing those two pairs,
the last pair is determined. Consequently at least fourteen
pairings have positive contraction. If there are at most one
coincident pair, all fifteen do. The paired graphs need not
remain simple or cyclically seven-edge-connected; only the
marked-class hypotheses used above are required.

## The resulting support restriction

Fix the sign at port 1 to be positive and at port 2 to be negative.
A type in $`U`$ is specified by the two positive ports chosen
from the other four. Identify these six choices with the six
edges of $`K_4`$, and write $`R\subseteq U`$ for the actual
support of $`F`$.

There are three pairings containing the pair $`12`$. Their
compatible subsets of $`U`$ are the four-edge cycles in $`K_4`$,
the complements of its three disjoint edge pairs. None of these
pairings has a coincident pair, because each of the original
vertices $`x,v`$ has distinct neighbors.

Each of the other twelve pairings has the form
$`\{1a,2b,cd\}`$. Its two compatible types in $`U`$ are
$`\{b,c\}`$ and $`\{b,d\}`$. These are two adjacent
edges of $`K_4`$, and all twelve adjacent-edge pairs occur
exactly once. At most one of these twelve pairings can be
excluded by the topological argument.

If $`|R|\le3`$, its missing set contains at least three
$`K_4`$ edges. Any three edges of $`K_4`$ contain at least
two distinct adjacent pairs: a matching has size at most two,
and a third edge cannot be disjoint from both edges of an
adjacent pair. These would give two zero contractions among
the twelve pairings, a contradiction. Therefore

```math
4\le |R|\le6.                               \tag{7}
```

If $`|R|=4`$, the two missing edges are either disjoint, in
which case $`R`$ is exactly a four-type full-pairing section,
or adjacent. The adjacent case can occur under these constraints
only when its unique corresponding pairing contains both
coincident pairs. This is a necessary restriction on graphic
supports, not an assertion that each remaining pattern has a
graphic realization. In particular, the full six-type support
$`R=U`$ remains compatible with all the constraints.

## Rigid pairs permit a change of marked vertex

The contraction at $`xv`$ also permits a change of the cubic mark,
without assuming that a particular orientation can be reconfigured.
Let $`w`$ be the degree-six vertex of $`K=H/xv`$. For any pair
$`P`$ of its six incident edge occurrences, replace $`w`$ by
vertices $`x_P,v_P`$, attach the two occurrences in $`P`$ to
$`x_P`$ and the other four to $`v_P`$, and add $`x_Pv_P`$.
Call the resulting graph $`H_P`$, marked at $`x_P,y,z`$.
Then $`H_P`$ belongs to the marked class and has the same
numbers of vertices and edges as $`H`$.

Here is the cut verification, including possibly coincident port
endpoints. The graph $`H`$ has no triangle containing at least
two marks, and no four-cycle containing all three marks. A triangle
with exactly two marks would have cut size five; its complement
would be a forest containing exactly one mark, which cannot satisfy
(1) with cut size five. A triangle containing all three marks would
have a three-cut not separating the marked set. A four-cycle with
all three marks has no chord, since a chord would give one of the
already forbidden triangles. It would therefore have cut size six
and a quintic-only forest complement, also impossible by (1).

Contraction preserves cyclic-seven connectivity. The forest cut
formula in $`K`$, with one vertex of degree six, two of degree
three and the others of degree five, therefore shows that every
three-cut isolates $`y`$ or $`z`$, and every four-cut isolates
the adjacent pair $`\{y,z\}`$. Moreover, each of $`y,z`$ has
at most one edge to $`w`$: two would lift to a triangle with two
marks in $`H`$.

A cut of $`H_P`$ not separating $`x_P,v_P`$ is a cut of
$`K`$. For a cut that separates them, take its shore as
$`A\cup\{x_P\}`$, where $`A\subseteq V(K)\setminus\{w\}`$,
and let $`a`$ count the edges of $`P`$ whose other endpoint lies
in $`A`$. Its size is

```math
|\delta_{H_P}(A\cup\{x_P\})|
=|\delta_K(A)|+3-2a.                         \tag{8}
```

If $`A`$ is empty, this is the cubic singleton cut; if
$`A=V(K)\setminus\{w\}`$, it is the quintic singleton cut.
Otherwise a cut of size at most three requires $`a=2`$ and
$`|\delta_K(A)|\le4`$. A three-cut of $`K`$ cannot contain
both chosen legs on its cubic singleton shore. A four-cut would
require one chosen edge from $`w`$ to each of the adjacent marks
$`y,z`$. In $`H`$, those edges attach either both to $`x`$,
both to $`v`$, or one to each. Together with $`yz`$ and,
when needed, $`xv`$, these give respectively one of the forbidden
marked triangles or the forbidden four-cycle. Thus no such cut
occurs. The graph $`H_P`$ is 3-edge-connected and its only
three-cuts isolate one of its three marks, as required.

Suppose now that the two legs in $`P`$ have opposite outgoing
values in every flow of $`K`$. Then $`H_P`$ has no flow: its
cubic vertex $`x_P`$ would require the two legs to have equal
values, and contracting $`x_Pv_P`$ would contradict the assumed
rigidity. Consequently $`H_P`$ is another globally minimum
marked counterexample. In particular, its structural regularity
forces it to be simple. It follows that a universally opposite
pair cannot have coincident endpoints, since that would create
parallel edges at $`x_P`$.

This gives a conditional exclusion of the four-type full-matching
case. Among globally minimum marked counterexamples, first maximize
the number of edges induced by the three marks. If their induced
subgraph is disconnected, next minimize the distance between two
distinct marked components. The marks cannot form a triangle,
so the disconnected cases are three independent marks or one
marked edge and an isolated mark. In the first case choose a
closest pair $`x,y`$; in the second let $`x`$ be the isolated
mark and let $`y`$ be a nearest mark in the other component.
Let $`xv`$ be the first edge of a shortest path between them.
Its length is at least two, so $`v`$ is quintic.

If the six-pole support $`R`$ is a full four-type section of a
matching $`M`$, exactly the three pairs of $`M`$ are universally
opposite. The original two $`x`$-ports form one of these pairs.
The pair containing the next edge of the chosen path therefore
consists of two original $`v`$-ports. Re-splitting on that pair
gives a new minimum counterexample in which the new cubic mark
has a path to $`y`$ shorter by one.

The old mark $`x`$ was isolated in the marked subgraph, and the
edge between the other two marks, if present, is unchanged. If the
new cubic mark becomes adjacent to another mark, the number of
marked edges increases, contradicting the first choice. Otherwise
the marked components remain separate and their minimum distance
decreases, contradicting the second choice.

Thus, when the marked subgraph is disconnected, this particular
contracted edge cannot have the full-matching four-type support.
The connected three-mark path, the other four-type pattern, and
supports of five or six types are not excluded. The change is
an all-flow support argument, not a directed-cycle move within a
fixed outdegree section.

The connected marked case has a complementary exact formulation.
Suppose the three marks induce the path $`x-y-z`$. Contract this
path to a vertex $`w`$, obtaining $`K`$, and distinguish the edge
$`e`$ that was the unique edge from $`y`$ to the rest of $`H`$.
Then $`K`$ is a simple, 5-regular, 5-edge-connected,
cyclically seven-edge-connected graph with a nowhere-zero 3-flow.
Indeed, an ordinary vertex adjacent to two marks would give one
of the forbidden marked triangles or the forbidden four-cycle,
so the five exterior edges of the path have distinct endpoints.
Any cut of size at most four in $`K`$ would lift to such a cut
of $`H`$. Its forest shore would be a marked singleton or an
adjacent marked pair, whereas the contraction keeps all three
marks on the same shore. Hence no such cut remains. Cyclic-seven
connectivity is inherited by contraction, and marked minimality
gives the flow.

In every flow of $`K`$, the edge $`e`$ is a majority edge at
$`w`$. In fact a flow lifts through the contracted path if and
only if $`e`$ is the minority edge: the four exterior values at
$`x,z`$ must all equal some nonzero $`a`$, while the exterior
value at $`y`$ must equal $`-a`$. These values extend uniquely
through the two path edges. A minority at $`e`$ would therefore
give a flow of $`H`$, which is impossible.

Consequently $`e`$ lies on no directed cycle in any modulo-three
orientation of $`K`$. If such a cycle existed, its passage through
$`w`$ would use the unique minority edge as well as the majority
edge $`e`$: at $`w`$ the outdegree is either one or four.
Reversing the cycle preserves all outdegrees and makes $`e`$ the
minority, a contradiction. Thus this particular edge joins distinct
strongly connected components in every flow orientation. The argument
does not supply an undirected small cut common to those orientations.

**All four other minority positions occur.** In this connected-path
case, split off any two incident edges $`p,r`$ at $`w`$ in $`K`$,
and call the resulting graph $`L_{p,r}`$. The two other endpoints
are distinct by simplicity, so no loop is created. The vertex
$`w`$ becomes cubic and every other vertex remains quintic.
Every cut of $`K`$ of size at most six isolates a quintic vertex:
by cyclic-seven connectivity one shore is a forest, and (1) with
only quintic vertices forces that forest to be a singleton.

For a cut of $`L_{p,r}`$, take its shore $`A`$ not containing
$`w`$. The cut size is unchanged unless both other endpoints of
$`p,r`$ lie in $`A`$, in which case it decreases by two.
A cut of size at most four would therefore come from a cut of
$`K`$ of size at most six. If its singleton shore is a vertex
other than $`w`$, simplicity prevents the decrease by two. The
remaining possibility is $`A=V(K)\setminus\{w\}`$, giving the
cubic singleton cut at $`w`$. Thus $`L_{p,r}`$ is bridgeless
and every three-cut isolates $`w`$; all other cuts have size at
least five.

Marking $`w`$ and any one ordinary vertex makes $`L_{p,r}`$ a
member of the marked class. Its exact size relative to $`H`$ is

```math
|V(L_{p,r})|=|V(H)|-2,
\qquad |E(L_{p,r})|=|E(H)|-3,
\qquad \mu(L_{p,r})=\mu(H)-5.                \tag{9}
```

It consequently has a flow. Lifting the new edge through $`w`$
gives opposite values on $`p,r`$. Exactly one of them is therefore
the minority at the degree-five vertex $`w`$ in $`K`$. The
minority support at $`w`$ meets every two-element set of positions.
Since $`e`$ is absent, each of the other four positions occurs.

There is also an all-flow constraint in each of the four smaller
graphs $`L_{e,r}`$. Write $`e=wq`$, $`r=wt`$, and orient the
new edge from $`q`$ to $`t`$. If the three outgoing values at
the cubic vertex $`w`$ equal $`a`$, then the new edge has value
$`-a`$ in every flow of $`L_{e,r}`$. Its value $`a`$ would
instead lift to a flow of $`K`$ with $`e`$ as the minority.
These four rigid relations concern different smaller graphs; they
do not yet yield a cut shared by all flows or a compatible repair.

**The distinguished edge lies in no triangle.** Suppose instead that
$`e=wq`$ belongs to a triangle $`wqt`$ of $`K`$, and delete its
three edges to obtain $`J`$. Every cut loses either zero or two
edges, so $`J`$ is 3-edge-connected. A three-cut of $`J`$ comes
from a five-cut of $`K`$, which isolates a quintic vertex by the
preceding cut classification. Its size decreases only when that
vertex is one of $`w,q,t`$. Thus these are the three cubic vertices
of $`J`$, every three-cut isolates one of them, and marking all
three makes $`J`$ admissible. Moreover,
$`\mu(J)=\mu(H)-7`$, so marked minimality gives a nowhere-zero
3-flow of $`J`$.

The three outgoing values at $`w`$ in this flow all equal some
$`a\ne0`$. Add a directed triangle flow with outward value
$`-a`$ on $`e`$ at $`w`$ and $`a`$ on its other triangle edge.
The two flows have disjoint edge supports, so their union is a
nowhere-zero flow of $`K`$. At $`w`$ its four values away from
$`e`$ equal $`a`$, making $`e`$ the minority, a contradiction.
This excludes triangles containing the distinguished edge; it
does not exclude longer cycles or supply a general repair.

**A four-cycle gives an additional linear relation.** Suppose that
$`C=wqrsw`$ is a four-cycle through $`e=wq`$, and put
$`J=K-E(C)`$. Neither diagonal is present, since either would give
a triangle through $`e`$. Thus $`w,q,r,s`$ are the four cubic
vertices of $`J`$, and all other vertices are quintic.

Every cut loses zero, two or four edges. A cut of $`J`$ of size
at most two would come from a cut of $`K`$ of size at most six,
hence a singleton cut; such a cut has size three or five in $`J`$.
Therefore $`J`$ is 3-edge-connected. Its three-cuts are either
cubic singleton cuts, obtained from five-cuts of $`K`$, or cuts
obtained from seven-cuts of $`K`$ by deleting all four cycle
edges. The latter separate $`\{w,r\}`$ from $`\{q,s\}`$.
Moreover, $`J`$ has no nowhere-zero 3-flow: adding a cycle flow
to such a flow, with the appropriate choice of its two nonzero
values, would make $`e`$ the minority at $`w`$.

In fact no alternating three-cut exists. Suppose its shores are
$`A,B`$, with $`w,r\in A`$ and $`q,s\in B`$. Cap each shore
by a new cubic vertex incident with its three cut edges. In the
cap on $`A`$, mark $`w,r`$ and the cap vertex. A cut whose
shore $`U`$ omits the cap vertex has exactly the size of
$`\delta_J(U)`$. Hence the cap is bridgeless. If that size is
three, the preceding classification says that $`U`$ is an old
cubic singleton or contains both $`w,r`$; a complement of an old
singleton cannot lie inside $`A`$, because $`B`$ contains two
old cubic vertices. Thus both shores of every three-cut contain a
mark. The other cap is admissible by the same argument.

Both caps are smaller than $`H`$. Indeed,
$`\mu(J)=\mu(H)-8`$, and the cap on $`A`$ has measure
$`|A|+|E_J(A)|+4\lt\mu(J)`$, since $`|B|\ge2`$.
Marked minimality gives a flow on each cap. The three outward
values at a cubic cap vertex are all equal and nonzero; reversing
one flow if necessary makes the two boundary triples compatible.
They glue to a flow of $`J`$, a contradiction. Consequently the
only three-cuts of $`J`$ are its four cubic singleton cuts.

Identify the opposite vertices $`q,s`$ to a vertex $`t`$, and
call the result $`L`$. It has cubic vertices $`w,r`$, a
degree-six vertex $`t`$, and quintic vertices elsewhere. No loop
is created. Every cut lifts to a cut of $`J`$, and the only
three-cuts that survive isolate $`w`$ or $`r`$. Marking
$`w,r,t`$ therefore makes $`L`$ admissible. Its measure is
$`\mu(H)-9`$, so it has a nowhere-zero 3-flow.

Split any such flow back to $`J`$. Write $`a\in\mathbb F_3`$
for the sum of the three outward values at $`q`$; the sum at
$`s`$ is $`-a`$. Write $`b\ne0`$ for the common outward
value at the cubic vertex $`w`$. Orient the deleted cycle as
$`w\to q\to r\to s\to w`$. Conservation at $`w,r`$ forces
its values to have the form

```math
t_{wq}=t_{sw}=x,\qquad t_{qr}=t_{rs}=y,
\qquad x-y=a.                                      \tag{10}
```

If $`a=0`$, both choices $`x=y=\pm1`$ extend the flow, and
$`x=-b`$ makes $`e`$ the minority at $`w`$. Thus $`a\ne0`$.
The unique nonzero solution of (10) is $`x=-a,y=a`$.
Since $`e`$ must be a majority edge, $`x=b`$. Every nowhere-zero
3-flow of $`L`$ consequently satisfies the linear relation

```math
a+b=0.                                             \tag{11}
```

This relation does not follow from the ordinary flow equations and
the two cubic-star equalities alone. By 3-edge-connectivity, $`J`$
has three edge-disjoint paths from $`w`$ to $`r`$. Give each path
unit flow in that direction and give every other edge value zero.
Their sum is an ordinary $`\mathbb F_3`$-flow: its integer
divergences at $`w,r`$ are three and minus three. It uses all
three edges at each of those vertices, so it satisfies both cubic
equalities. It conserves at $`q,s`$ separately and descends to a
flow of $`L`$ with $`a=0,b=1`$, violating (11).
Thus the reduction gives an additional all-nowhere-zero-flow
identity in a smaller marked graph having no nontrivial three-cut.
It does not exclude the four-cycle or prove that the nowhere-zero
flows span the subspace defined by the cubic equalities.

**An alternating four-cut localizes the relation.** Continue with
this $`J`$, and suppose $`\delta_J(A)`$ has size four, with
complement $`B`$. Every four-cut is alternating: it comes from
an eight-cut of $`K`$ losing all four cycle edges, since cuts of
$`K`$ of size at most six are singleton cuts. Label the shores
so that $`w,r\in A`$ and $`q,s\in B`$.

Merge $`q,s`$ inside $`B`$ and attach its four ports to a new
quartic cap vertex $`c`$. Call this graph $`F`$. It is
4-edge-connected: a cut avoiding $`c`$ pulls back to a cut of
$`J`$ containing both $`q,s`$ or neither, and none of the four
cubic singleton three-cuts can survive. Replace $`c`$ by two
adjacent cubic vertices $`u,v`$, assigning any chosen pair of
ports to $`u`$ and the other pair to $`v`$. Cuts keeping the two
new vertices together correspond to cuts of $`F`$. For a cut
separating them, let $`U`$ be its old vertices and let $`a\le2`$
count the ports from $`U`$ assigned to $`u`$. When $`U`$ is a
proper nonempty subset of the old part, its size is

```math
\delta_F(U)+3-2a\ge3.
```

The empty and full old-part cases are the new cubic singleton
cuts. Thus the split graph is bridgeless, and every three-cut
separates $`u`$ from $`v`$. Marking those two vertices and the
merged degree-six vertex is admissible. Its measure is
$`|B|+|E_J(B)|+6`$, smaller than
$`\mu(J)=|A|+|E_J(A)|+|B|+|E_J(B)|+4`$, because $`A`$
contains two independent cubic vertices and
$`|A|+|E_J(A)|\gt2`$. Marked minimality supplies a flow.
The cubic tree realizes precisely the selected balanced
four-port type. Since its port partition was arbitrary, the
fragment on $`B/(q=s)`$ supports all three types.

Consequently every flow of the fragment on $`A`$ participates
in a flow of $`L`$. For a fixed compatible boundary tuple,
the two fragment flows can be chosen independently. Relation
(11) therefore makes the common cubic value $`b`$ at $`w`$
a uniquely determined nonzero function of the boundary tuple
$`x=(x_1,x_2,x_3,x_4)`$ on $`A`$. It changes sign under global
reversal. Normalize $`x_1=1`$ and represent the three types by

```math
(1,1,-1,-1),\qquad(1,-1,1,-1),\qquad(1,-1,-1,1).
```

The four coordinate columns on these representatives are
$`(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)`$.
Together with their negatives, these are all eight possible
sign triples. Extending the function arbitrarily on unsupported
types shows that, for some port $`i`$ and sign $`\kappa`$,

```math
b=\kappa x_i
```

holds for every fragment flow. Capping $`A`$ by a quartic vertex
permits exactly its balanced boundary tuples. This gives a
smaller flowable marked graph in which the cubic value at $`w`$
is universally a signed value of one cap edge. Its only
three-cuts isolate $`w`$ or $`r`$.

There is a useful topological qualification when the support on
$`A`$ is a singleton. First, $`J[A]`$ is connected and internally
bridgeless. Disconnected components would have total boundary at
least six. An internal bridge would partition $`A`$ into two
shores whose $`J`$-cut sizes sum to six, so both would be cubic
singletons, contrary to independence of $`w,r`$. A cubic vertex
has at most one cut port, and an ordinary vertex at most two:
removing a vertex with more ports would leave a cut of size at
most three; its singleton classification and simplicity rule out
both cases.

Close the four ports by a perfect matching and discard any
resulting loops. For a proper shore $`U\subset A`$, write
$`d=|E_J(U,A\setminus U)|`$, let $`a`$ count its ports, and
let $`j`$ count the matching edges crossing it. Then $`d\ge2`$
and the new cut has size $`d+j`$. If $`d=2,j=0`$, the old cut
lower bounds and parity force $`a=2`$; both old shores would be
four-cut shores, each containing two cubic marks, impossible
inside $`A`$. The cases
$`d=2,j=1`$ isolate an old cubic mark. If $`d=3,j=0`$, then
$`a=0,4`$ again gives an old cubic singleton. For $`a=2`$,
a shore containing no old mark is a five-cut shore of $`K`$,
hence an ordinary singleton carrying two coincident ports.
After their pairing loop is discarded, it is a new cubic vertex.
All remaining three-cuts separate $`w`$ from $`r`$.

Hence every pairing with at most one coincident endpoint pair
gives a smaller admissible graph, marked by $`w,r`$ and at most
one new cubic vertex. It has a flow. Each pairing permits two
of the three boundary types. A singleton support therefore
requires that its unique unsupported pairing have two coincident
pairs: the four ports attach twice each to two ordinary vertices.
The supported type has equal signs within each such pair.
In this case the localized cap edge is not incident with $`w`$,
so the relation is not just one of its cubic-star equalities.

Both quartic shore caps have nonempty support by marked minimality,
and their supports are disjoint because $`J`$ has no flow. At
least one shore is a singleton, but the other may support two
types. In fact the receiving shore $`A`$ must be the singleton.
Suppose instead that $`B`$ had singleton support. The symmetric
port argument puts its four ports twice each at two ordinary
vertices $`u,v`$, and its supported type has equal signs within
those pairs. Every supported $`A`$-boundary uses one of the other
two types, so each coincident pair on $`B`$ has opposite values.

Choose a flow on $`A`$ and extend its boundary to $`B/(q=s)`$
using the full-support result above. Reverse every edge on $`A`$
and all four cut edges, leaving every internal edge on $`B`$
unchanged. At $`u,v`$, the two boundary contributions sum to
zero before and after reversal, so this is another nowhere-zero
flow of $`L`$. The split charge $`a`$ at $`q`$ is unchanged:
$`q,s`$ have no cut ports and their internal edges were fixed.
But $`b_w`$ changes sign. Applying (11) to both flows gives
$`a+b_w=a-b_w=0`$, impossible for $`b_w\ne0`$.
Thus $`B`$ has exactly two supported types and $`A`$ exactly
one. The following singleton-shore reduction therefore applies
to every alternating four-cut; this does not itself exclude
such a cut.

**A singleton receiving shore permits quartic elimination.** Suppose
the receiving shore $`A`$ has singleton support, with its ports
attached twice each at ordinary vertices $`u,v`$. Let
$`G=J[A]+e_0`$, where $`e_0=uv`$ is a new distinguished edge.
The singleton type has equal values within each port pair, with
opposite values on the two pairs. Replacing each pair by its
nonzero sum gives precisely a flow of $`G`$, and conversely
each such flow expands uniquely to the quartic cap. Consequently
$`G`$ is flowable and, after fixing the orientation of $`e_0`$,
every nowhere-zero flow satisfies

```math
b=\kappa f(e_0).
```

Its cubic vertices are $`w,r`$, its quartic vertices $`u,v`$,
and all others are quintic. The fragment $`J[A]`$ is
3-edge-connected: an internal two-cut has an even number of
ports on each shore. Zero or four ports contradict
3-edge-connectivity of $`J`$; two ports on each shore would
give two $`J`$ four-cuts, each requiring both $`w,r`$.
Thus $`G`$ is 3-edge-connected, and its only three-cuts isolate
$`w`$ or $`r`$. Indeed, a cut separating $`u,v`$ gains the
new edge, while a cut keeping them together has a port-free
shore whose cut size is unchanged from $`J`$.

Completely split off the quartic vertex $`u`$ using any of its
three port pairings, discarding a resulting loop if necessary.
For a cut of the resulting graph, zero or one port on a shore
leaves its old $`G`$ cut unchanged. With three or four ports,
use the complementary shore. Only the two-plus-two case gives
a new low cut, and its size drops by two if its ports are paired
together. A new bridge would therefore come from a cubic-star
three-cut containing two incidences at $`u`$, impossible by
simplicity of $`J`$.

A new three-cut with a mark-free shore $`U`$ would come from
a $`G`$ five-cut. If $`v\notin U`$, this is also a five-cut
of $`K`$, so $`U`$ is an ordinary singleton. It cannot have
two incidences at $`u`$. If $`v\in U`$, then
$`\delta_J(U)=\delta_G(U)+1=6`$; since $`U`$ contains no
old cycle vertex, this is also a six-cut of $`K`$, impossible.
In the unchanged-cut cases, a mark-free shore or its complement
would have to be an old cubic singleton despite containing no
mark or both marks. Thus the split graph is bridgeless and all
three-cuts separate $`w,r`$. Marking these two vertices makes
it admissible and smaller than $`H`$.

Every one of its flows lifts to $`G`$, so the cubic-to-edge
relation is preserved. In particular, $`J[A]`$ cannot already
contain an edge $`uv`$: pairing it with $`e_0`$ would create
a loop whose nonzero value could be chosen freely while the
value at $`w`$ stays fixed, contradicting the relation.
The remaining three neighbours of $`u`$ are therefore distinct
from $`v`$. Pair $`e_0`$ with $`ux`$ for any such neighbour
$`x\ne w`$. Its replacement edge $`xv`$ is nonincident with
$`w`$, carries the transferred relation, and the measure has
decreased from $`\mu(G)`$ by three.

The pairing can also preserve a witness that the relation is
independent of the ordinary flow equations and both cubic
equalities. Choose three simple edge-disjoint $`w`$--$`r`$
paths in $`J[A]`$, give each unit flow toward $`r`$, and give
all other edges, including $`e_0`$, value zero. At $`u`$,
these paths use either zero or two of its three old incidences;
two visiting paths would require four distinct incidences.
Choose an unused edge $`ux`$ to pair with $`e_0`$.
Its other endpoint is neither $`w`$ nor $`r`$, since all
incidences at those vertices are used. This pair carries two
zeros, and the other pair carries cancelling values or two
zeros. The ordinary flow therefore descends through the split,
still with cubic values $`1,-1`$ at $`w,r`$ and value zero
on the distinguished replacement edge. It violates the
preserved nowhere-zero-flow relation.

Every two-cut in this split graph separates $`w`$ from $`r`$.
Otherwise choose its mark-free shore $`U`$. It must arise in
the two-plus-two case from a $`G`$ four-cut. If $`v\notin U`$,
it is a $`J`$ four-cut omitting both $`w,r`$, impossible.
If $`v\in U`$, its $`J`$ and $`K`$ cut sizes are five,
so $`U=\{v\}`$. Two incidences from $`u`$ to this shore
would require the second $`uv`$ edge just excluded.

For the witness-compatible pairing, the three paths themselves
survive: replace the two-edge segment of the one path visiting
$`u`$, if any, by the other new edge. They are still simple and
edge-disjoint and avoid the distinguished replacement edge
$`e'`$. Since every two-cut would separate their endpoints,
this chosen split has no two-cut. It is 3-edge-connected, every
three-cut separates its two cubic vertices, and no three-cut
contains $`e'`$: the three avoiding paths must use all three
edges of every separating three-cut.

We can now localize across nontrivial three-cuts. Cap each shore
by a new cubic vertex. Every cut avoiding that cap vertex has
the same size as its old cut, so each cap is 3-edge-connected
and every three-cut separates its old cubic from its new cap
cubic. Both capped graphs are smaller and admissible with these
two marks, hence flowable. Their boundary triples are uniform
and nonzero, so any flow on one cap can be joined to a scaled
flow on the other.

Retain the shore containing $`e'`$. If it also contains the
distinguished cubic vertex, its relation is inherited directly.
Otherwise fix one flow on the other capped shore. Scaling it
to the boundary phase of any retained-shore flow and applying
the global relation shows that $`f(e')`$ is a fixed signed
multiple of the retained cap cubic's value. Thus a relation of
the same form holds in the retained graph.

The ordinary witness is preserved as well. Its three paths
cross a separating three-cut exactly once each: any additional
crossing would require more than its three available edges.
Their portions on the retained shore, extended to the cap,
give three simple edge-disjoint paths between its two cubic
vertices, avoiding $`e'`$. Their unit-flow sum still has a
nonzero value at the distinguished cubic and zero on $`e'`$,
and therefore violates the preserved relation while satisfying
both cubic equalities.

Iterating strictly decreases the graph's order until no
nontrivial three-cut remains. The retained core has exactly two
cubic vertices, one quartic vertex, and quintic vertices
elsewhere. The quartic vertex is retained because it is an
endpoint of $`e'`$, which is never a cut edge in the reduction.
The edge is nonincident with the distinguished cubic, and its
universal relation remains independent of the ordinary flow
equations and both cubic equalities. This reduces the singleton
receiving-shore case to a smaller core with only cubic-star
three-cuts; it supplies neither a finite core bound nor a
four-cycle exclusion, and does not justify arbitrary splitting
at the remaining quartic vertex.

**The remaining quartic can be eliminated with a relational
certificate.** Write $`R`$ for the last core, relabel its cubic
vertices as $`w,r`$, its quartic vertex as $`v`$, and its
distinguished edge as $`e=vx`$. The preceding construction gives
three simple edge-disjoint $`w`$--$`r`$ paths avoiding $`e`$,
and every nowhere-zero flow satisfies

```math
b_w=\kappa f(e),\qquad \kappa\in\{1,-1\}.
```

Here $`x`$ is an ordinary quintic vertex. We can completely split
$`v`$ so that the resulting graph is smaller, flowable and
admissible with at most three marks. It has exactly two cubic
vertices and quintic vertices elsewhere. The distinguished
replacement edge joins two ordinary vertices, and its inherited
relation is still independent of the ordinary flow equations and
both cubic-star equalities. The two cases below preserve different
cut properties, but both retain three avoiding paths.

First, $`v`$ has at most one edge to either cubic vertex. Three
such edges would give a cut of size at most one around their two
endpoints. Exactly two would give a three-cut around them. Since
the only three-cuts of $`R`$ are cubic stars, the complement
would have to be the other cubic singleton. This is impossible
because it also contains the ordinary endpoint $`x`$ of $`e`$.

Suppose $`v`$ has a cubic neighbour. The three avoiding paths use
every incidence at $`w,r`$, so they use this cubic-neighbour edge.
At $`v`$ they therefore use exactly two of the three non-$`e`$
incidences, on a single path. The unused edge $`vy`$ has an
ordinary other endpoint: an edge to a cubic would necessarily
be used. Pair $`e`$ with $`vy`$, and pair the other two edges.
The latter pair contains an edge to a cubic, so its replacement
cannot be a loop, by the preceding nonmultiplicity observation.

The usual port-cut calculation proves admissibility of this
particular split. For a shore with zero or one old $`v`$-port,
the cut is unchanged; with three or four, apply this statement
to its complement. Only two ports paired within each shore can
decrease a cut, by two. A new bridge would require an old
cubic-star three-cut with two incidences at $`v`$, already
excluded. A new three-cut with a shore $`U`$ containing neither
$`w`$ nor $`r`$ must come from an old five-cut and contain the
two endpoints of one replacement edge. It cannot contain the
pair with a cubic endpoint. It therefore contains both endpoints
of the distinguished replacement $`e'=xy`$. In the unchanged
cases, such a cut would be an old three-cut with no cubic mark
on one shore, also impossible.

Thus the split graph is connected and bridgeless, and marking
$`w,r`$ and one endpoint of $`e'`$ makes every three-cut
separate the marks. This remains true if $`e'`$ is initially a
loop and that loop is deleted. Marked minimality supplies a flow
of the smaller graph. A distinguished loop would then have a
freely choosable nonzero value while $`b_w`$ stayed fixed;
restoring it and lifting the split would contradict the relation.
Hence $`e'`$ is not a loop. No degree is lost to loop deletion,
so only $`w,r`$ are cubic and all other vertices are quintic.
Every nowhere-zero flow lifts, preserving the relation.

The three paths also descend through this split: replace the
two-edge segment at $`v`$ by the nondistinguished replacement
edge. They still avoid $`e'`$. Their unit-flow sum has cubic
values $`1,-1`$ and distinguished-edge value zero, proving the
required independence. The third mark may be ordinary. This
case does not assert that every new three-cut separates $`w,r`$;
two-cuts and three-cuts with a shore containing neither cubic
are allowed.

Suppose instead that $`v`$ has no cubic neighbour. Add two
distinguished parallel edges between $`w,r`$, obtaining $`Q`$.
Every cut of $`Q`$ has size at least four: the only old
three-cuts separated $`w,r`$ and gained two edges. Every cut
separating $`w,r`$ has size at least five. Completely split
$`v`$ by Mader's theorem, preserving all local edge
connectivities between the other vertices. The degree-two
intermediate step has no incident bridge: such a bridge would
separate surviving vertices, contradicting their retained local
connectivity, or isolate a vertex that still has degree two.

Call the completely split graph $`Q'`$. A created loop would
leave its surviving endpoint with cut degree at most three,
contrary to the retained local connectivity of at least four.
Thus no loop is created. Delete the two added $`wr`$ edges.
The result $`R'`$ has every cut separating $`w,r`$ of size
at least three, and every other cut of size at least four.
It is admissible with these two marks, is smaller than $`H`$,
and hence is flowable. Its only cubic vertices are $`w,r`$.
Since no old neighbour of $`v`$ was cubic, the replacement
$`e'`$ of $`e`$ joins ordinary vertices. Lifting every flow
again preserves $`b_w=\kappa f(e')`$.

In any complete split of $`R`$ at $`v`$, a three-cut
containing a replacement edge must be an unchanged old
three-cut. Indeed, zero or one old port leaves the cut
unchanged; three or four ports are handled by complementation.
With two ports, either the two new edges cross and the cut
is unchanged, or neither crosses and its size drops by two.
The latter case contains no replacement edge. The unchanged
old three-cuts are cubic stars. Since $`e'`$ has ordinary
endpoints, it lies in no three-cut of $`R'`$.

Consequently $`R'-e'`$ is still 3-edge-connected. Menger's
theorem supplies three simple edge-disjoint $`w`$--$`r`$
paths avoiding $`e'`$, even if they differ from the original
paths. Their unit-flow sum has cubic values $`1,-1`$ and
distinguished-edge value zero, so it violates the inherited
relation while satisfying both cubic equalities.

The earlier three-cut localization now applies without a
quartic vertex: every three-cut separates the two cubic marks,
none contains $`e'`$, and the three avoiding paths cross
each such cut exactly once. Cap its shores, retain the one
containing $`e'`$, and transfer the relation directly or by
scaling a fixed flow on the discarded shore. The retained
path portions give the same ordinary violating witness.
Iteration yields a smaller core whose only three-cuts are
its two cubic stars, with quintic vertices everywhere else.
The distinguished edge still joins ordinary vertices and
avoids three edge-disjoint paths between the two cubics.

**Small relational caps exclude the additional low cuts.** Two
elementary conversions remove the remaining cut cases in the
cubic-neighbour branch. Both increase $`\mu`$ by five.

First, let $`R_0`$ be loopless and 3-edge-connected, with all
vertices quintic and two distinct edges $`e,g`$. Suppose neither
edge belongs to a three-cut, every three-cut separates the whole
of $`e`$ from the whole of $`g`$, and every nowhere-zero flow
satisfies $`f(e)=\sigma f(g)`$ for a fixed sign $`\sigma`$.
Deleting the edges leaves four ports. Restoring them as wires
permits two balanced four-port types, of which the relation
forbids one. Attach the two-cubic four-pole realizing that
forbidden type. The resulting graph has no nowhere-zero flow.

Contracting its new cubics to a quartic cap gives a
4-edge-connected graph. For a shore $`U`$ avoiding the cap,
its cut size is

```math
\delta_{R_0}(U)
+2\mathbf1[e\text{ is internal to }U]
+2\mathbf1[g\text{ is internal to }U].
```

Every old three-cut gains two; all other proper old cuts already
have size at least four, and the cap singleton has size four.
Splitting the cap into two adjacent cubics
makes every three-cut separate them: a cut splitting the new
marks has size $`\delta(U)+3-2a\ge3`$, with $`a\le2`$
chosen ports in the old shore; the extreme shores are cubic
stars. Thus the nonflow graph is admissible with two marks.
Removing two edges and adding two vertices and five edges
increases $`\mu`$ by five.

Second, let $`R_1`$ be loopless and 3-edge-connected, with one
cubic vertex $`c`$ and quintic vertices elsewhere. Let $`e`$
join ordinary vertices, belong to no three-cut, and lie wholly
opposite $`c`$ across every three-cut. Suppose every nowhere-zero
flow satisfies $`f(e)=\sigma b_c`$. Delete $`c`$ and $`e`$.
Restoring the cubic and the wire permits exactly the two
five-port types whose minority is at an $`e`$-port. The relation
excludes one. Attach a three-cubic path with that forbidden port
as its middle leg. Its unique boundary type is forbidden, so
the result is nonflow.

After contracting the new path to a quintic cap, a shore $`U`$
avoiding the cap has cut size

```math
\delta_{R_1}(U)+2\mathbf1[e\text{ is internal to }U].
```

Every old three-cut gains two, so the contracted graph is
4-edge-connected. To check the path expansion, complement any
cut splitting its three marks so that its shore contains just
one new cubic. For a proper old shore its cut is at least
$`4+3-2a\ge3`$, where that cubic has at most two external
ports and $`a`$ of them enter the shore. The extreme shores
have size at least three. Cuts keeping all marks together are
unchanged. Thus the expansion is bridgeless and every three-cut
separates its three marks. It is admissible. Removing one vertex
and four edges, then adding three vertices and seven edges,
again increases $`\mu`$ by five. Either relational graph is
therefore impossible when its measure is at most $`\mu(H)-6`$.

Return to the cubic-neighbour split, calling its graph $`S`$
and its distinguished edge $`e`$. There is ample size slack:

```math
\mu(S)\le\mu(H)-19.
```

Indeed, for the original four-cut complement $`B`$, the graph
$`G=J[A]+e_0`$ satisfied
$`\mu(G)=\mu(J)-(|B|+|E_J(B)|)-3\le\mu(H)-13`$,
since $`|B|\ge2`$ and $`\mu(J)=\mu(H)-8`$.
The two complete quartic splittings each decrease measure by
three, and intervening three-cut localizations only decrease it.

Every two-cut of $`S`$ comes from an old four-cut decreased by
two, so contains neither replacement edge. The three avoiding
paths prevent it from separating $`w,r`$. Its shore containing
neither cubic must contain the whole of $`e`$: the other
replacement pair has a cubic endpoint and cannot lie there.
Every three-cut with a shore containing neither cubic likewise
puts the whole edge $`e`$ in that shore, and $`e`$ belongs
to no three-cut.

Suppose a two-cut exists. Choose an inclusion-minimal shore $`B`$
containing $`e`$ and neither cubic; write $`A=V(S)\setminus B`$.
Cap each shore by a wire joining its two attachment incidences.
For a proper shore $`U`$ of either cap, let $`k\in\{0,1,2\}`$
count those incidences in $`U`$. Its cut equals the old cut
of $`U`$ when $`k=0,1`$, and the old cut of the complementary
subshore when $`k=2`$. Thus both caps are bridgeless.

In the $`B`$-cap, a cut with $`k=1`$ equals both old cuts
of $`U`$ and $`B\setminus U`$. If its size were two or
three, both would have to contain the whole edge $`e`$,
impossible. For $`k=0,2`$, a two-cut would give a strictly
smaller eligible $`B`$, and a three-cut separates the whole
edge $`e`$ from the whole new wire $`g`$. This cap is
3-edge-connected and admissible with one endpoint of each of
$`e,g`$ marked. Minimality supplies a flow.

The $`A`$-cap is admissible using $`w,r`$ and one endpoint
of its cap wire. A three-cut with $`k=1`$ gives two old
three-cuts on shores that both omit $`e`$, so each contains
an old cubic. For $`k=0,2`$, the cap-free shore of a three-cut
contains an old cubic, while the other contains the extra cap
mark. This cap also has a flow. Fix one. Every flow on the
$`B`$-cap joins a scaled copy of it, since a nonzero two-port
boundary is an opposite pair. The relation on $`S`$ forces
$`f(e)=\sigma f(g)`$ for every $`B`$-cap flow.
If $`g`$ is a loop, its freely variable value already contradicts
the relation. Otherwise the first conversion applies. The cap
is smaller than $`S`$, so the converted nonflow graph is smaller
than $`H`$, a contradiction. Thus $`S`$ has no two-cut.

Suppose a three-cut now has a shore $`B`$ containing neither
cubic. It contains the whole edge $`e`$. Cap both shores by
cubic vertices. The $`B`$-cap is 3-edge-connected, has just
its new cap cubic, and every three-cut separates that cap from
the whole edge $`e`$: a cap-free three-cut pulls back to a
shore containing neither old cubic and hence containing $`e`$.
It is admissible with the cap and an endpoint of $`e`$ marked.
The complementary cap is admissible with $`w,r`$ and its new
cubic marked, because every cap-free three-cut omitting $`e`$
contains an old cubic. Both caps are smaller than $`S`$ and
have flows. Fixing and scaling a flow on the complementary cap
transfers the relation to $`f(e)=\sigma b_c`$ on the $`B`$-cap.
The second conversion gives a smaller admissible nonflow graph,
again a contradiction.

Thus the cubic-neighbour branch is also 3-edge-connected and
every three-cut separates $`w,r`$. The existing three-cut
localization applies, retaining $`e`$, the relation and three
avoiding paths. In both branches the final core has exactly two
cubic vertices, quintic vertices elsewhere, and only its two
cubic-star three-cuts. Its ordinary-to-ordinary distinguished
edge is rigid in every nowhere-zero flow, while the three-path
ordinary witness violates the relation and satisfies both cubic
equalities. This is a smaller relational core, not a nonflow
graph. No bound on its order or number of possibilities, and
no four-cycle exclusion, follows from the reduction.

**Without a four-cut, a good tip pairing exists.** The complementary
case gives the same clean relational core. Suppose $`J`$ has no
four-cut. In $`L=J/(q=s)`$, label the three incidences inherited
from $`q`$ and the three from $`s`$. Choose one incidence of
each kind as a cross pair, and pair the remaining two $`q`$
incidences together and the remaining two $`s`$ incidences
together. Completely splitting $`t`$ this way gives a graph
$`G`$ with three replacement edges. Denote the cross edge by
$`e'`$.

The neighbours of each of $`q,s`$ are three distinct ordinary
vertices, since $`J`$ is simple and its four cubics are
independent. Thus neither same-kind pair creates a loop, and
at most three of the nine cross choices create a loop. Restrict
throughout to the at least six loop-free choices. Every surviving
vertex retains its degree, so $`G`$ has cubics $`w,r`$ and
quintic vertices elsewhere.

For a shore $`U\subseteq V(G)`$, let $`a`$ count its old
$`t`$-incidences and let $`j`$ count the replacement edges
crossing it. Then

```math
\delta_G(U)=\delta_L(U)-a+j.
```

Complementing inside $`V(G)`$ lets us assume $`a\le3`$.
Then $`a-j`$ is zero or two. A new cut of size at most two
would therefore be an old cut of size at most four. The only
old three-cuts are cubic stars, which have no $`t`$-incidences;
old four-cuts do not exist. None can decrease to size at most
two. Hence every loop-free pairing gives a 3-edge-connected
graph.

Call a three-cut bad if one of its shores $`U`$ contains
neither $`w`$ nor $`r`$. Without complementing this shore,
all seven possible port counts give the following classification.
For $`a=0,1`$, its old cut has size three, impossible. For
$`a=2`$, either $`j=2`$ gives the same impossibility or
$`j=0`$ gives an old cut of size five. For $`a=3`$,
$`j=3`$ again gives an old three-cut and $`j=1`$ an old
five-cut. An old five-cut on such a shore is also a five-cut
of $`K`$, because the shore contains none of its four cycle
vertices. It must be an ordinary singleton. That singleton
has at most two $`t`$-incidences; pairing both together would
create a loop. Thus neither case produces a bad three-cut.

For $`a=4`$, the possibility $`j=2`$ similarly requires a
five-cut singleton with four incidences and is impossible.
The only remaining case is $`a=4,j=0`$: the shore has old
cut size seven and contains two complete replacement edges.
For $`a=5,6`$, pass to the complementary shore inside $`G`$.
Its port count is one or zero, so its old cut has size three;
it contains both $`w,r`$ and cannot be a cubic singleton.

A bad shore cannot contain $`e'`$. If it contained the cross
edge and the $`q`$-pair edge, it would contain all three
$`q`$-incidences and one $`s`$-incidence. Adjoining $`q`$
to this old $`J`$ seven-cut would give a four-cut. The same
argument applies to the $`s`$-pair edge. Consequently every
bad shore contains the two same-kind replacement edges and
omits the cross edge.

At most one loop-free cross choice has a bad shore. To prove
this, associate to a bad $`U`$ the shore
$`V=U\cup\{q,s\}`$ in $`J`$. Its cut size is
$`7+6-2\cdot4=5`$. It contains $`q,s`$, omits $`w,r`$,
and contains exactly two of each of their three incident
neighbours. Contract both pairs $`\{q,s\}`$ and $`\{w,r\}`$
in $`J`$. The quotient is 5-edge-connected: no old cubic-star
three-cut survives, and there was no four-cut.

Its minimum five-cuts separating the two contracted vertices
are nested. Here is the elementary odd-cut argument. If two
such shores crossed, their intersection, both differences and
the exterior would all be nonempty. Submodularity and
posimodularity, with every cut at least five, force all four
corner cuts to have size five and both diagonal edge sets to
be empty. The union of two adjacent corners would then have
cut size $`10-2m`$ for an integer $`m`$, and could not have
size five. This contradicts either original five-cut.

Thus the shores $`V`$ from any two bad choices are nested.
Nestedness and the count of exactly two internal incidences
at each of $`q,s`$ force the same two included incidences at
each vertex. The omitted $`q`$- and $`s`$-incidences, hence
the cross choice, are identical. Among at least six loop-free
choices, at least five therefore have no bad shore. Choose one.
Every three-cut of its $`G`$ separates $`w,r`$, making it
admissible with these two marks. Its measure is exactly

```math
\mu(G)=\mu(J)-5=\mu(H)-13,
```

because identifying $`q,s`$ removes one vertex and the
complete degree-six split removes one vertex and three edges
net. Minimality gives a nowhere-zero flow. Every such flow
lifts to $`L`$; the same-kind pairs cancel in the split
$`q`$-charge, leaving the signed value of $`e'`$. Equation
(11) therefore becomes $`b_w=\kappa f(e')`$ for a fixed sign.

Finally, $`e'`$ lies in no three-cut. For a three-cut
containing a replacement edge, complement to $`a\le3`$.
If $`a=j`$, it is an unchanged old cubic-star cut, which
has no tip ports. The only remaining crossing case is
$`a=3,j=1`$, an old $`J`$ five-cut with three incidences
to $`q,s`$. One of those cubics has at least two incidences
into the shore. Adjoining it produces a four-cut or a two-cut,
both impossible. Thus no replacement edge crosses a three-cut.

The graph $`G-e'`$ is 3-edge-connected, giving three
edge-disjoint $`w`$--$`r`$ paths that avoid $`e'`$.
Their unit-flow sum violates the rigid relation while satisfying
both cubic equalities. The earlier two-mark three-cut localization
retains the relation and these paths until only the two cubic-star
three-cuts remain, with quintic vertices everywhere else.
Together with the four-cut case, this proves that any four-cycle
through the original distinguished edge yields a smaller flowable
relational core of this form. It does not exclude that core or
the four-cycle, or bound the number or order of such cores.

**Low-cut regions can be pruned while preserving the relation.**
Let $`R`$ be a clean relational core produced above: it is
flowable, has exactly two cubic vertices $`w,r`$ and quintic
vertices elsewhere, and its only three-cuts are the two cubic
stars. Its distinguished edge $`e=xy`$ joins ordinary vertices,
and every nowhere-zero flow satisfies $`b_w=\kappa f(e)`$.
We retain the measure bound $`\mu(R)\le\mu(H)-13`$.
The following reductions use the global minimality of $`H`$;
they are not assertions about arbitrary flowable graphs with
the same degree sequence.

Let $`B`$ contain neither cubic and have boundary size $`k=4`$
or $`5`$. Its degree-$`k`$ cap is 4-edge-connected, since
every cut avoiding the cap is an old cut on an ordinary-only
shore and cannot be a cubic star. For $`k=4`$, replacing the
cap by two adjacent cubics realizes any chosen balanced
four-port type. For $`k=5`$, a three-cubic path with a chosen
middle leg realizes any chosen minority position. Both expansions
are admissible: after complementing a cut that separates the
new marks, its shore contains just one new cubic and has size
at least $`4+3-2a\ge3`$, with $`a\le2`$; extreme shores
also have size at least three. All other cuts retain size at
least four. The only marks are the two or three new cubics.

Write $`m(B)=|B|+|E_R(B)|`$ and $`A=V(R)\setminus B`$.
The expanded caps have measures $`m(B)+7`$ and $`m(B)+10`$,
respectively, while

```math
\mu(R)=m(A)+m(B)+k.
```

If $`B`$ avoids both endpoints of $`e`$, then $`m(A)\ge5`$:
$`A`$ contains the two cubics, both ordinary endpoints, and
the edge $`e`$. The expansions are therefore no larger than
$`R`$ and are strictly smaller than $`H`$. For the four-port
case the same conclusion holds when $`e`$ crosses the cut,
because then $`m(A)\ge3`$. For a crossed five-cut, $`A`$
contains the two cubics and at least one ordinary vertex;
the degree count gives $`m(A)\ge6`$, which is also enough.
Marked minimality thus proves full balanced boundary support
for $`B`$ in all these situations.

Replace $`B`$ in $`R`$ by its degree-$`k`$ cap vertex $`c`$.
Every flow of the resulting graph extends through $`B`$ and
inherits the rigid relation, since every boundary type is
supported. The capped graph is flowable and has only the
two cubic-star three-cuts. Its measure is
$`\mu(R)-m(B)+1`$.

For $`k=5`$, whether $`e`$ is outside $`B`$ or crosses its
boundary, the cap is quintic and the distinguished edge is
still ordinary-to-ordinary. This is already a clean relational
core. The reduction is strict when $`|B|>1`$;
a quintic singleton merely gets renamed and is not a pruning
step. Suppose next that $`k=4`$ and $`B`$ avoids both
endpoints of $`e`$. Completely split the quartic cap by Mader's
theorem. Before splitting, every pair of ordinary vertices has
local edge connectivity at least four, and every pair of
surviving vertices has local edge connectivity at least three.
The complete split preserves these bounds; its degree-two
intermediate has no incident bridge for the same reason used
above. A loop at an ordinary vertex would leave cut degree at
most three, contradicting its connectivity to another ordinary
vertex; the two endpoints of $`e`$ ensure there are at least
two such vertices. A cubic loop would contradict connectivity
at least three. Thus no degree is lost to loops.

Every three-cut of the split graph has all ordinary vertices
on one shore. The other shore is a subset of $`\{w,r\}`$;
the two-vertex subset has even boundary and cannot be a
three-cut. Hence only the cubic stars remain. The distinguished
edge was untouched, every flow lifts and retains its relation,
and deleting that edge still leaves a 3-edge-connected graph.
Three avoiding paths give the ordinary violating witness.
The split lowers measure by three more, making this a strict
reduction.

Suppose instead that $`k=4`$ and $`e`$ crosses the cut.
After capping $`B`$, the distinguished edge joins the quartic
cap $`c`$ to an ordinary vertex. The graph has only the two
cubic-star three-cuts, so deleting this edge leaves it
3-edge-connected and supplies three avoiding paths. It meets
the hypotheses of the remaining-quartic elimination above.
The required measure slack persists: because every vertex of
$`B`$ is quintic,

```math
m(B)=\frac{7|B|-4}{2}\ge5,
```

so the capped graph has measure at most $`\mu(H)-17`$ and
its complete split at most $`\mu(H)-20`$. The earlier
relational-cap cleanup, including its increases by five, remains
strictly below $`H`$. It therefore gives another strictly
smaller clean two-cubic/quintic core, with the relation and
three avoiding paths retained.

Choose $`R`$ of least measure among all loopless,
three-edge-connected, flowable clean relational cores with
exactly two cubics $`w,r`$, all other vertices quintic,
only the two cubic-star three-cuts, an ordinary--ordinary
edge $`e`$, and $`b_w=\kappa f(e)`$ in every nowhere-zero
flow, subject to $`\mu(R)\le\mu(H)-13`$. Either cubic may
carry the distinguished phase and the ordinary edge may be
rechosen. This class is nonempty by the preceding constructions.
Since $`e`$ crosses no three-cut, $`R-e`$ is
three-edge-connected and the three avoiding paths are automatic.
All following reductions use only these hypotheses and the
original $`H`$ budget, not the origin of the core.
The preceding reductions show that it has no nontrivial four- or
five-cut shore avoiding $`w,r`$ and both endpoints of $`e`$,
and no nontrivial ordinary-only four- or five-cut shore crossed
by $`e`$.

**No four-cut separates the cubic vertices.** Two extensions of
the earlier five-unit reconversions are useful here. The
one-cubic phase conversion remains valid when other vertices
have degree four: if the only three-cut is the cubic star and
the rigid edge avoids that cubic, deleting the cubic and edge
still gives a 4-edge-connected contracted quintic cap. Its
three-cubic-path expansion is admissible with three marks and
increases measure by five; the other degrees are unchanged.

The edge-pair conversion can retain one old cubic $`c`$.
Suppose the only three-cut is its star, and two distinct edges
$`e,g`$ avoiding $`c`$ satisfy $`f(e)=\sigma f(g)`$ in
every nowhere-zero flow. Delete the edges and attach the
two-cubic four-pole selecting the forbidden wire-compatible
type. The resulting graph is nonflow. Contracting the new pair
to a quartic cap leaves only the old $`c`$-star three-cut:
the cut formula adds twice the number of deleted edges internal
to the old shore. Expanding the cap cannot create a bridge,
since a separating cut has size at least $`3+3-4=2`$.
A shore containing none of the old cubic and two new cubics
has cut size at least four, and the same holds for its
complement. Hence every three-cut separates these three marks.
This is again an admissible nonflow graph at cost $`\mu+5`$.
Existing quartic vertices do not affect the argument.

Now suppose a four-cut of $`R`$ has shores $`A,B`$ with
$`w\in A,r\in B`$. Each quartic shore cap has exactly one
old cubic and only its star as a three-cut. Expanding its cap
into two adjacent cubics is bridgeless: the same cut formula
has lower bound two. Every mark-free shore has old cut size
at least four, so the old cubic and two new cubics make it
admissible. Each shore has $`m\ge4`$ by the degree count,
and the expansion has measure at most $`\mu(R)-1`$.
Thus both shores support all three balanced boundary types.

If $`e`$ lies in $`A`$ or crosses the cut, the quartic
$`A`$-cap inherits $`b_w=\kappa f(e)`$: every one of its
flows extends through $`B`$. Its distinguished edge avoids
its only cubic, and the one-cubic phase conversion gives a
nonflow graph at measure at most $`\mu(R)+2\lt\mu(H)`$,
a contradiction.

If $`e`$ lies wholly in $`B`$, independence of the two
shore flows shows that both $`b_w`$ and $`f(e)`$ are
uniquely determined nonzero odd functions of each boundary
tuple. All three types occur. The eight signed coordinate
functions listed earlier are all such functions, so every
flow of the $`B`$-cap satisfies $`f(e)=\sigma f(g)`$
for some cap edge $`g`$. If $`g`$ meets $`r`$, this is
a cubic-phase relation and the first conversion applies.
Otherwise the one-old-cubic edge-pair conversion applies.
In both cases the cap plus five has measure at most
$`\mu(R)+2\lt\mu(H)`$, again a contradiction.
Therefore no four-cut separates $`w,r`$.

**Only the adjacent-cubic four-cut can remain.** Work in the
least-measure descendant just chosen. Any
four-cut puts both cubics on one shore $`A`$. Its ordinary
complement $`B`$ must contain the whole distinguished edge:
the other two placements were excluded by pruning.
Fix a nowhere-zero flow of $`R`$ and restrict it to $`A`$.
Replace $`A`$ by the two-cubic four-pole realizing that
boundary type. Every flow of the
replacement graph extends through a scaled copy of the chosen
$`A`$-flow, so the rigid edge value is a fixed signed value
at one of its new cubics. The replacement graph is flowable,
by restricting a compatible flow of $`R`$.

The quartic cap on $`B`$ is 4-edge-connected. Its two-cubic
expansion is therefore 3-edge-connected, with every three-cut
separating the new cubics. A nontrivial such cut has size
$`\delta(U)+3-2a=3`$, so $`a=2`$ and the old cap cut
has size four. If it crossed $`e`$, the ordinary shore
$`U\subset B`$ would be an old four-cut shore crossed by
$`e`$, already excluded at the chosen minimum. The extreme
cuts are new cubic stars and also avoid $`e`$. Thus deleting
$`e`$ leaves a 3-edge-connected graph. Three avoiding paths
give the ordinary violating witness, and the earlier three-cut
localization restores a clean core.

Before localization the measure change is $`3-m(A)`$.
This is negative unless $`A`$ consists of $`w,r`$ and a
single edge joining them. Indeed, if $`A`$ contains $`k`$
ordinary vertices, its four-edge boundary gives
$`m(A)=(7k+6)/2`$. Thus $`k=0`$ gives the single-edge
case and $`k>0`$ gives a strict reduction, contrary to
minimality among descendants.

We may therefore choose a clean relational core whose only
possible four-cut is $`\delta(\{w,r\})`$, when the cubics
are adjacent. It also has no nontrivial ordinary-only five-cut
shore avoiding or crossed by the distinguished edge. This is
not a claim of 5-edge-connectivity: the cubic stars remain,
as may the adjacent-cubic four-cut and other five-cuts. No
bound on the order of the resulting core is proved.

**The distinguished edge can be chosen simple.** In this full
minimum class, break ties in $`\mu(R)`$ by the multiplicity
of the distinguished edge. Every preceding pruning argument applies,
since it uses only the clean-core conditions and the original
$`H`$ budget.

First, no parallel pair meets a cubic. At least three edges from
$`w`$ to an ordinary vertex would give a cut of size at most
two, excluded by 3-edge-connectivity. Exactly two would give a
four-cut separating $`w,r`$. Two or more edges between the
cubics likewise give a cut of size at most two. An
ordinary pair has multiplicity at most two. Indeed, multiplicity
at least three gives a cut of size at most four, so the only
remaining case has exactly three parallel edges and just four
vertices $`w,r,u,v`$. The distinguished edge must then be one
of the three $`uv`$ edges. In every nowhere-zero flow all its
parallel mates have its value, after common orientation: an
opposite-valued pair could be reversed while fixing the cubic
phase. Reversing three equal-valued parallel edges also preserves
conservation over $`\mathbf F_3`$ and changes the distinguished
value, again a contradiction.

Suppose now that the distinguished edge $`e=uv`$ has exactly
one parallel mate $`h`$. Orient both from $`u`$ to $`v`$.
Their values are equal in every nowhere-zero flow, by the same
two-edge reversal argument. Write that common value as $`a`$
and the rigid relation as $`b_w=\kappa a`$.

If $`u`$ meets both cubics, its other edge is a simple edge
$`ux`$ with ordinary endpoint $`x`$. With outward value $`p`$
on this edge, conservation says

```math
p=a+b_w+b_r.
```

For $`\kappa=-1`$ this gives $`p=b_r`$. For $`\kappa=1`$,
nonvanishing of $`p=-a+b_r`$ forces $`b_r=-a`$, and then
$`p=a=b_w`$. Thus the same graph has a simple rigid
ordinary edge, possibly after exchanging the cubic labels.
Deleting that edge still leaves three avoiding paths, since it
meets neither cubic star. This contradicts the second minimum.
The same argument applies at $`v`$ after exchanging $`u,v`$
and changing the common edge orientation. Hence each of $`u,v`$
meets at most one cubic.

Put $`F=R-\{e,h\}`$. It has four cubic vertices
$`w,r,u,v`$, all other vertices quintic, and is 3-edge-connected:
the only cuts that lose two edges are old cuts crossing $`e`$,
and these have size at least five. It has no nowhere-zero flow,
since such a flow could be extended by opposite nonzero values
on $`e,h`$, contradicting the equality just proved.

Every nontrivial three-cut of $`F`$ would come from a five-cut
of $`R`$ crossing $`e`$. Its two shores must each contain one
of $`w,r`$ and one of $`u,v`$: an ordinary-only shore in
$`R`$ is excluded by pruning unless it is the singleton $`u`$
or $`v`$. Cap both shores by cubic vertices. Each cap is
bridgeless, and every three-cut separates its two old marks or
an old mark from the cap mark, because every three-cut of $`F`$
separates its four cubic vertices. Both capped graphs are smaller
than $`H`$, so both have flows. Their uniform nonzero triples
can be scaled to glue, a contradiction. Thus the only three-cuts
of $`F`$ are its four cubic stars.

Every four-cut of $`F`$ splits those four cubics two and two.
A mark-free shore would be an ordinary four-cut shore of $`R`$
avoiding $`e`$, already excluded. For a one-versus-three cut,
the quartic cap on the one-cubic shore supports all three
balanced types: expand its cap into two cubics and apply marked
minimality with three marks, as above. The opposite quartic cap
is admissible with its three old cubics and therefore flowable.
Its boundary extends through the full-support shore, again
contradicting nonflow of $`F`$. These caps and expansions remain
below $`H`$: their measures are $`m(A)+5`$ and $`m(A)+7`$,
whereas $`\mu(F)=\mu(R)-2\le\mu(H)-15`$.

No four-cut of $`F`$ contains both an ordinary leg $`ux`$ and
an ordinary leg $`vy`$, where $`x,y\notin\{w,r,u,v\}`$.
To see this, such a cut must separate $`u,v`$; otherwise it
is an old four-cut of $`R`$, necessarily the cut around
$`w,r`$, which contains neither leg. Each shore consequently
contains two cubic vertices and has a port at one of them.
A shore consisting of an adjacent cubic pair cannot have both
legs on its boundary: the other leg would need an ordinary
endpoint in that pair or the absent edge $`uv`$.

For any other two-cubic four-shore, the earlier singleton-support
argument applies with the following explicit cut checks. Its
interior is connected and bridgeless; an internal bridge would
split it into two cubic singleton shores. A cubic has at most
one port and an ordinary vertex at most two. In a paired closure,
an internal two-cut with no new crossing wire would give two
disjoint four-shores of $`F`$, each requiring two cubic marks.
An internal three-cut with two ports on a mark-free side gives
an ordinary five-cut shore of $`R`$ avoiding $`e`$; pruning
therefore makes that side a singleton. Its paired loop is the
only possible new cubic mark. All other three-cuts separate the
two old marks. Thus every pairing with at most one coincident
pair is admissible with at most three marks and has a flow.
Singleton support would require two coincident port pairs at
ordinary vertices, impossible in a shore having a cubic port.
Both shores of the proposed cut therefore support at least two
of the three types. Their supports intersect, giving a flow of
$`F`$, a contradiction.

Choose ordinary legs $`ux,vy`$ with $`x\ne y`$ such that
the other two neighbors at each of $`u,v`$ are distinct.
Such choices exist. A repeated neighbor forces the unused leg
to be one of its two copies; with three distinct neighbors there
are at least two ordinary choices. If both forced choices had
the same endpoint $`x`$, the six edges consisting of the
$`uv,ux,vx`$ double pairs would give the forbidden three-cut
around the ordinary triple $`\{u,v,x\}`$ in $`R`$.

Deleting $`ux,vy`$ from $`F`$ leaves three edge-disjoint
$`w`$--$`r`$ paths. A separating cut of size at most two
would otherwise come from a cubic-star three-cut or a four-cut
containing both deleted legs; neither is possible. Suppress the
now degree-two vertices $`u,v`$, calling the resulting edges
$`A,B`$, and add $`g=xy`$. Call the resulting graph $`G`$.
It is loopless, has just the two cubic vertices $`w,r`$, and
the three paths survive while avoiding $`g`$. Its measure is

```math
\mu(G)=\mu(R)-7.
```

Here and below the six old incidences at $`u,v`$ retain their
$`U,V`$ labels. For a shore of $`G`$, let $`a`$ count those
incidences and $`j`$ its crossing edges among $`A,B,g`$.
The cut size is $`\delta_R(D)-a+j`$. Complementing the shore
makes $`a\le3`$, so the decrease is at most two. An old cubic
star cannot decrease: pairing its two possible tip incidences
would require the ordinary-to-ordinary cross edge to be a loop
at that cubic. The possible old four-cut around $`w,r`$ cannot
decrease either, since neither same-kind pair joins the two
cubics and the cross edge avoids them. Hence $`G`$ is
3-edge-connected.

Consider a three-cut shore $`D`$ containing neither $`w`$ nor
$`r`$. For $`a=0,1`$ it would be an old cubic star. For
$`(a,j)=(2,0),(3,1),(4,2)`$ it would be an ordinary
five-shore of $`R`$ avoiding $`e`$, hence a singleton; the
internal wire would then be a loop, which was excluded.
All other cases with $`a\le4`$ either give the same old-star
contradiction or have $`a=4,j=0`$. Cases $`a=5,6`$ would
make the complementary old shore a three-cut containing both
cubics, also impossible. In the remaining case $`D`$ contains
two whole new edges and excludes the third. If it contained
$`A,g`$, adjoining $`u`$ would give a four-shore of $`F`$
containing just that one cubic, which has already been excluded.
The case $`B,g`$ is symmetric. Thus every such bad shore
contains both whole edges $`A,B`$ and excludes $`g`$.

Mark $`w,r`$ and one endpoint of $`A`$. This makes $`G`$
admissible, so it is flowable. Every nowhere-zero flow lifts to
$`L=F/(u=v)`$. In every nowhere-zero flow of $`L`$ the split
$`u`$-charge $`a_u`$ is nonzero: charge zero would allow
opposite values on $`e,h`$ in $`R`$. Restoring equal values
on those edges gives $`b_w=\kappa a_u`$. In the chosen
pairing the two $`U`$-legs of $`A`$ cancel, so $`a_u`$
is a fixed signed value of $`g`$. The rigid relation therefore
holds in $`G`$ as well.

There can be no bad shore. If one exists, choose an
inclusion-minimal such $`D`$ and cap its three ports by a cubic
$`c`$, obtaining $`C`$. It has only the $`c`$-star three-cut:
any other three-cut would give a smaller bad shore in $`G`$.
Its edges $`A,B`$ have ordinary endpoints. Cross-switch them
into two $`U`$--$`V`$ edges $`A',B'`$, choosing a switch
without loops. Of the two switches at least one is loopless,
since both original edges have distinct endpoints.

In the switched graph $`C'`$, every new two- or three-cut
comes from a cut of size four or five losing two edges. Such
a cut crossed both old edges and contains the two new edges
wholly on opposite shores. The old cubic-star three-cut is
unchanged, since it meets neither edge. In particular $`C'`$
is connected and bridgeless, and marking $`c`$ and one endpoint
of each new edge is admissible. Its measure is below $`H`$,
so it has a flow.

Fix a nowhere-zero flow of $`G`$ and retain its restriction
outside $`D`$. Every $`C'`$-flow can be scaled to match its
three boundary values, and hence gives
a flow of $`L`$ after the all-cross pairing. Orient $`A',B'`$
from their $`U`$ ends to their $`V`$ ends. The fixed exterior
keeps both $`b_w`$ and the cross-edge value unchanged. Comparing
the split-charge identity with the original $`G`$-flow gives

```math
f(A')+f(B')=0
```

for every nowhere-zero flow of $`C'`$.

Apply the forbidden four-port edge-pair conversion to $`A',B'`$,
retaining the old cubic $`c`$. The possible two-cuts cause no
problem here. In the contracted quartic cap, every such cut
gains two edges because it separates the two whole deleted
edges, and so has size at least four. Every nonstar three-cut
gains two for the same reason. Only the old $`c`$-star remains
as a three-cut. Expanding the new cap into its two cubics is
therefore admissible with three marks, exactly as in the
generalized conversion above. Its boundary type makes the graph
nonflow. Its measure is $`\mu(C')+5\lt\mu(H)`$: indeed
$`\mu(C')=\mu(C)\lt\mu(G)\le\mu(H)-20`$. This is a
contradiction.

Consequently every three-cut of $`G`$ separates $`w,r`$.
The three avoiding paths ensure that $`g`$ is in none of them.
The earlier two-mark localization now gives a clean relational
core with measure at most $`\mu(R)-7`$, contradicting the
first minimum. Thus the chosen distinguished edge is simple.
This leaves other ordinary double edges possible and supplies
neither an order bound nor a contradiction for the remaining
simple distinguished-edge core.

**Neither cubic completes a triangle on the distinguished edge.**
Continue with the minimum core and orient $`e=xy`$ from $`x`$
to $`y`$. Suppose first that $`w`$ is adjacent to both
endpoints, and let $`z`$ be its third neighbor. These three
neighbors are distinct, since no parallel pair meets a cubic.
Delete $`w,e`$ and add a new distinguished edge $`zx`$;
an existing edge with the same endpoints is retained separately.
The resulting graph has cubics $`y,r`$, a quartic $`x`$,
and measure $`\mu(R)-4`$. This includes the case $`z=r`$.

For a cut shore $`U`$ in this graph, complement within the
surviving vertices so that $`z\notin U`$. Relative to its
cut in $`R`$, the decrements for the membership patterns
$`xyz=000,100,010,110`$ are respectively $`0,1,2,1`$.
An old cubic-star three-cut can only give the new $`r`$ star.
The only old four-cut that can appear in these representatives
is $`U=V(R)\setminus\{w,r\}`$ when $`z=r`$; its new
three-cut also isolates $`r`$. Every other new three-cut comes
from a five-cut in pattern $`010`$, so it separates $`y`$
from $`x`$. In particular the graph is 3-edge-connected and
admissible with marks $`x,y,r`$. Its measure is below $`H`$,
so it has a nowhere-zero flow. The same proof applies to the
cap obtained by adding $`zy`$ instead.

If the new edge is oriented $`z\to x`$ with value $`t`$,
restore $`w`$ with all three outward values equal to $`-t`$
and give $`e`$ value $`t`$. This is a nowhere-zero flow of
$`R`$, with $`f(e)=-b_w`$. The $`zy`$ cap analogously
lifts with $`f(e)=b_w`$. One of these signs contradicts the
universal relation $`b_w=\kappa f(e)`$. Thus $`w`$ cannot
be a common neighbor of $`x,y`$.

Suppose instead that $`r`$ is adjacent to both $`x,y`$, with
third neighbor $`z`$. If $`z=w`$, the edge between the
cubics gives $`b_r=-b_w`$, so the preceding argument applies
after exchanging the cubic labels. We may therefore assume
that $`z`$ is ordinary. Delete $`r,e`$ and add $`g=zx`$,
obtaining $`T`$. The same cut calculation makes $`T`$
3-edge-connected and admissible with marks $`w,y,x`$.
Its measure is $`\mu(R)-4\le\mu(H)-17`$, so it is
flowable. Its two cubics are $`w,y`$, its only quartic is
$`x`$, and every flow lifts to $`R`$. Consequently every
nowhere-zero flow satisfies a fixed signed relation between
$`b_w`$ and $`f(g)`$.

Every three-cut of $`T`$ avoids $`g`$. Apart from the old
$`w`$ star, it has a representative in pattern $`010`$,
which contains $`y`$ and excludes both endpoints of $`g`$.
Thus any three-cut failing to separate $`w,y`$ has a shore
$`B`$ containing the whole edge $`g`$ and neither cubic.
Cap both shores by cubic vertices. The $`B`$-cap $`C`$
has one cubic $`c`$, retains the quartic $`x`$, and every
three-cut separates $`c`$ from the whole edge $`g`$.
It is admissible with $`c`$ and one endpoint of $`g`$.
The opposite cap is admissible with its three cubics: any
mark-free three-shore there would have to contain $`g`$,
which lies on the other side. Both caps are smaller than
$`H`$ and have flows.

Fix a flow of the opposite cap. Scaling each $`C`$-flow to
match its uniform three-port boundary and gluing transfers the
relation to $`f(g)=\sigma b_c`$ in every $`C`$-flow.
The one-cubic forbidden-minority conversion still applies even
if $`C`$ has nontrivial three-cuts. Indeed, after deleting
$`c,g`$ and contracting the inserted three-cubic path to its
quintic root, every old shore excluding $`c`$ has cut size

```math
\delta_C(U)+2\,\mathbf 1[g\text{ is internal to }U].
```

Every such old three-shore contains the whole edge $`g`$,
so the contracted cap is 4-edge-connected. Its path expansion
is therefore an admissible three-mark nonflow graph; the
quartic $`x`$ causes no change to this cut argument. The cost
is again five in measure, and

```math
\mu(C)+5\le\mu(T)+4=\mu(R)\lt\mu(H),
```

since the opposite shore contains at least its two cubics.
This contradiction excludes all nonseparating three-cuts of
$`T`$.

Now all three-cuts of $`T`$ separate its two cubics and avoid
$`g`$, so deleting $`g`$ leaves three paths between them.
The earlier two-mark localization retains its quartic endpoint,
and the remaining-quartic elimination applies with the same
$`\mu(H)-17`$ slack as in crossed-four-cut pruning. It gives
a clean relational core strictly smaller than $`R`$, another
contradiction.

Neither cubic is therefore a common neighbor of the endpoints
of the distinguished edge. This excludes only those triangles;
other triangles and unbounded core order remain possible.

**All three ordinary-triangle caps are flowable.** Continue with the
least-measure loopless clean relational core above.

Suppose $`xyzx`$ is an ordinary triangle containing $`e=xy`$. Choose
one copy of each of its three edges, and orient them
$`x\to y\to z\to x`$. There is no flow of $`R`$ in which the
three selected edges form a directed cycle: reversing that cycle
would change $`f(e)`$ while fixing $`b_w`$.

For $`i\in\{x,y,z\}`$, form $`T_i`$ by deleting the three
selected triangle edges and adding two parallel edges between its
other two vertices. Its cubics are $`w,r,i`$, all other vertices
are quintic, and $`\mu(T_i)=\mu(R)-1`$. A cut decreases by two
exactly when it separates $`i`$ from the other two triangle
vertices; otherwise its size is unchanged. Old cubic stars and
the possible old four-cut do not decrease. Hence $`T_i`$ is
3-edge-connected.

Every new three-cut comes from an old five-cut. The only failure
of admissibility with marks $`w,r,i`$ would have an ordinary shore
containing the other two triangle vertices and excluding $`i,w,r`$.
For $`i=x`$ or $`y`$, this is a nontrivial ordinary five-shore
crossed by $`e`$, and is excluded by pruning. Thus $`T_x,T_y`$
are admissible and flowable by the minimum property of $`H`$.
The only remaining obstruction for $`T_z`$ is an ordinary shore
$`B`$ with

```math
x,y\in B,\qquad z,w,r\notin B,\qquad \delta_R(B)=5.
```

In every nowhere-zero flow of any $`T_i`$, its two new parallel
values are equal after common orientation. Opposite values would
leave a flow conserved at all three vertices after those edges
were removed, and the deleted triangle could then be restored with
either circulating sign, contradicting the rigid relation in $`R`$.

For $`T_x`$, orient its new pair $`y\to z`$ and call their
common value $`a`$. The lift to $`R`$ has triangle values

```math
\bigl(f(xy),f(yz),f(zx)\bigr)=(-a,a,-a).
```

For $`T_y`$, orient its new pair $`x\to z`$ with common value
$`a`$. Its lift has values

```math
\bigl(f(xy),f(yz),f(zx)\bigr)=(a,a,-a).
```

These statements remain valid if an unselected parallel mate of
one triangle edge is present: that edge is left untouched.

**A two-type exterior replacement.**

Suppose that the bad shore $`B`$ exists, and let
$`A=V(R)\setminus B`$. Label the selected boundary edges
$`xz,yz`$ as ports 1 and 2. Their $`A`$ endpoints coincide at
$`z`$. There are three other ports. Orient boundary values outward
from $`B`$ and describe a type by its unique minority position
relative to its majority sign.

The flows lifted from $`T_x,T_y`$ above give actual $`R`$-flows
in which ports 1 and 2 both have majority value $`a`$, and the
internal edge $`e`$ has value $`-a`$ and $`a`$, respectively.
Thus their minority positions $`i,j`$ lie among ports 3, 4, 5.
They are different. If they were the same, after global scaling
the boundary tuples would agree; combining the exterior of one
flow with the interior of the other would reverse $`e`$ without
changing $`b_w`$.

More generally, on each of these two boundary types every
$`B`$-flow has that fixed value of $`e`$. Fix an actual compatible
$`A`$-flow of the type and glue it to any $`B`$-flow to see this.
Therefore type $`i`$ forces $`e=-a`$ and type $`j`$ forces
$`e=a`$ in the entire $`B`$-fragment. No full-support assertion
for $`B`$ is needed here.

Replace $`A`$ by a triangle with two cubic vertices $`p,q`$ and
one quintic vertex $`t`$. Attach port $`i`$ at $`p`$, port
$`j`$ at $`q`$, and the other three ports at $`t`$. The edge
$`pq`$ makes their cubic phases opposite. Their contributions at
$`t`$ cancel, so the three remaining $`B`$-boundary values at
$`t`$ have a common value $`a`$. Boundary values are outward from
$`B`$, hence opposite the outward phases at their new cubic
endpoints. The exact table is

```math
\begin{array}{c|c|c|c}
\text{minority type}&b_p&b_q&\text{three }B\text{-values at }t
\\ \hline
i&a&-a&(a,a,a)
\\ j&-a&a&(a,a,a)
\end{array}
```

Thus this gadget supports exactly $`\{i,j\}`$. Every resulting
nowhere-zero flow satisfies $`f(e)=-b_p`$, and the replacement is
flowable because either of the actual $`B`$-flows above extends.

The quintic cap on $`B`$ is 5-edge-connected: a cap-free cut is
an old ordinary cut, so it is neither a cubic star nor the old
four-cut around $`w,r`$. For cuts in the triangle expansion,
complement so that only one new triangle vertex is in the shore.
With a new cubic, at most one port enters the old shore, giving
the bound $`5+3-2\ge6`$ for a proper nonempty old shore. With
the new quintic, at most three ports enter it, giving
$`5+5-6\ge4`$. The extreme cuts are the cubic stars, the
quintic star, and the four-cut around the two cubics. Consequently
the replacement has exactly its two cubic-star three-cuts.
The edge $`e`$ remains ordinary-to-ordinary, and deleting it
leaves three paths between the new cubics. It is a clean
relational core.

Write $`m(A)=|A|+|E_R(A)|`$. The measure change is $`6-m(A)`$.
If $`A`$ contains $`k`$ ordinary vertices, its two cubic vertices
and five-edge boundary give

```math
m(A)=\frac{5+7k}{2}.
```

Here $`k\ge1`$ because $`z\in A`$, and $`k`$ is odd.
For $`k\ge3`$ the clean replacement is strictly smaller than
$`R`$, contrary to the chosen minimum. If $`k=1`$, then
$`A=\{w,r,z\}`$ and it has three internal edges. Since no
parallel pair meets a cubic, those edges form exactly the triangle
$`wrz`$. It remains to exclude this equality case.

**The equality case has an admissible forbidden-pair conversion.**

Write $`wa,rb`$ for the external edges at the two cubics of the
triangle $`wrz`$. Their endpoints belong to $`B`$. Delete $`w,r`$
and their five incident edges, and add a new edge $`g=ab`$;
call the result $`S`$. Its measure is $`\mu(R)-6`$.

This operation is flow-equivalent, with signed edge values.
If $`b_w=s`$, the edge $`wr`$ gives $`b_r=-s`$, and the
two contributions at $`z`$ cancel. Orienting $`g`$ from $`a`$
to $`b`$ gives $`f(g)=-s`$. Conversely any $`S`$-flow expands
by these formulas to a unique flow of $`R`$. In particular $`S`$
is flowable and has a universal relation $`f(e)=\sigma f(g)`$.
If $`a=b`$, the new edge is a freely variable loop: varying its
value while fixing all other edges contradicts that relation.
Hence $`a\ne b`$.

The graph $`S`$ has one cubic $`z`$, with all other vertices
quintic. For a cut shore $`U`$ excluding $`z`$,

```math
\delta_S(U)=\delta_R(U)-2\,\mathbf 1[a,b\in U].
```

Such a nonempty shore is ordinary in $`R`$ and has old cut size
at least five. Hence $`S`$ is 3-edge-connected. A three-shore
$`U`$ excluding $`z`$ must contain both distinct vertices
$`a,b`$ and have old boundary five. Pruning in $`R`$ forces it
to contain the whole distinguished edge $`e`$: it is neither
a singleton nor an allowed ordinary five-shore avoiding or
crossed by $`e`$. Thus every three-cut of $`S`$ separates its
cubic from both whole rigid edges $`e,g`$; neither edge crosses
any three-cut.

Delete $`e,g`$ and attach the two-cubic four-pole selecting the
wire-compatible boundary type forbidden by $`f(e)=\sigma f(g)`$.
The result is nonflow and has measure $`\mu(S)+5=\mu(R)-1`$.
To check its marked class, first contract the new cubic pair to a
quartic cap. For an old shore $`U`$ its cut is

```math
\delta_S(U)+2\,\mathbf 1[e\text{ internal to }U]
             +2\,\mathbf 1[g\text{ internal to }U].
```

The contracted graph is 3-edge-connected. Every old three-shore
omitting $`z`$ contains both edges and gains four; a three-shore
containing $`z`$ can remain, but separates $`z`$ from the cap.
Expanding the quartic cap into its two cubics cannot create a
bridge, since a separating cut has lower bound $`3+3-4=2`$.
A shore containing none of the old cubic and the two new cubics
has cut size at least four by the preceding formula; the same
holds for its complement. Thus every three-cut separates the
three marks. This is an admissible nonflow graph of measure
$`\mu(R)-1\lt\mu(H)`$, a contradiction.

The bad shore $`B`$ is therefore impossible. The third cap
$`T_z`$ is admissible and flowable as well as $`T_x,T_y`$.
All three have exactly three cubic marks, but they may have
nontrivial three-cuts separating those marks. This establishes
three positive rigid-pair sections; it does not yet eliminate
the ordinary triangle or return one of these three-cubic sections
to a smaller two-cubic relational core.

**The triangle is simple and has a uniform-charge section.**
The two edges other than $`e`$ are also simple. If $`yz`$ had
an unselected parallel mate, $`T_x`$ would contain that mate and
its two new parallel edges. In any flow, the two new values are
equal. The mate cannot have the opposite value: reversing the
two-edge directed cycle formed by it and one new edge would
make the new pair opposite, contrary to the property of $`T_x`$.
Thus all three values agree. Reversing all three preserves the
flow equation, because their total at either endpoint is zero
in $`\mathbb F_3`$. It changes the common new-pair value while
fixing $`b_w`$, contradicting the lifted relation
$`b_w=-\kappa a`$. The same argument in $`T_y`$, where
$`b_w=\kappa a`$, excludes a mate of $`xz`$. Together with
the already simple distinguished edge, this makes all three
triangle edges simple.

Let $`J=R-E(xyzx)`$, and add a new cubic vertex $`t`$ joined
to $`x,y,z`$; call the resulting graph $`F`$. Its cubics are
$`w,r,t`$, the three triangle vertices are quartic, and all
other vertices are quintic. For a shore $`U`$ omitting $`t`$,
put $`a=|U\cap\{x,y,z\}|`$. Then

```math
\delta_F(U)=\delta_R(U)+a-c(a),\qquad
c(0)=c(3)=0,\quad c(1)=c(2)=2.
```

For a proper nonempty old shore, the only decrease is by one
when $`a=1`$. Such a shore is neither an old cubic star nor
one side of the possible four-cut around $`w,r`$, since those
have $`a=0`$ or $`3`$. Its old boundary is therefore at least
five. The other port counts do not decrease the cut, and the
extreme shore $`U=V(R)`$ is the new $`t`$-star. Consequently
the only three-cuts of $`F`$ are its three cubic stars. It is
admissible with these three marks, and
$`\mu(F)=\mu(R)+1<\mu(H)`$ makes it flowable.

If the common outward value at $`t`$ is $`c\ne0`$, deleting
its star leaves a nowhere-zero assignment on $`J`$ whose
outward charge at each of $`x,y,z`$ is $`c`$. All other
vertices remain conserved. After normalizing $`b_w=1`$, this
supplies at least one of the two uniform-charge sections
$`(1,1,1)`$ and $`(-1,-1,-1)`$. It does not show that both
relative phases occur, or connect either section to a
zero-charge assignment on $`J`$.

**The relational core can be chosen simple.**
Suppose two parallel edges join ordinary vertices $`u,v`$,
neither of which is an endpoint of $`e`$. Delete those two
edges and identify $`u,v`$ to a degree-six vertex $`s`$,
forming $`L`$. Every nowhere-zero flow of $`L`$ lifts to
$`R`$. Indeed, the split charges at $`u,v`$ are opposite,
and any element of $`\mathbb F_3`$ is a sum of two nonzero
elements: use an opposite pair for zero and an equal pair for
a nonzero sum. Assigning these two values to the deleted edges
restores conservation. Consequently every flow of $`L`$
retains the untouched relation $`b_w=\kappa f(e)`$.

Every cut of $`L`$ pulls back to a cut of $`R`$ putting
$`u,v`$ on the same shore. Thus any two ordinary vertices
of $`L`$ have local edge connectivity at least five: neither
a cubic-star three-cut nor the possible four-cut around
$`w,r`$ separates them. Every pair of distinct vertices has
local edge connectivity at least three. Completely split
$`s`$ using Mader's theorem, preserving these connectivities
between surviving vertices. The even-degree intermediate cannot
have an incident bridge: a bridge separating surviving vertices
violates their preserved connectivity, while one isolating only
the intermediate vertex contradicts its even cut degree.

There are at least two surviving ordinary vertices, the endpoints
of $`e`$. No loop can arise at a surviving quintic, since it
would leave cut degree at most three, below its connectivity to
another ordinary vertex. A loop at a cubic would similarly
contradict connectivity at least three. The resulting graph
$`R'`$ therefore still has exactly two cubics and quintics
elsewhere. Any three-cut puts all ordinary vertices on one
shore; its other shore is a subset of $`\{w,r\}`$, and
the two-vertex subset has even boundary. Hence the only
three-cuts are the cubic stars.

The graph $`R'`$ is admissible with marks $`w,r`$ and has
$`\mu(R')=\mu(R)-7<\mu(H)`$, so marked minimality makes
it flowable. Every such flow lifts through $`L`$ and retains
the rigid relation. The edge $`e`$ is still ordinary-to-ordinary
and crosses no three-cut; deleting it leaves a 3-edge-connected
graph and supplies the three avoiding paths. Thus $`R'`$ is
a strictly smaller clean relational core, a contradiction.

It remains to treat a double $`uv`$ incident with the
distinguished edge $`e=ux`$. Make the same degree-six quotient
$`L`$. Besides the leg corresponding to $`e`$, its five other
legs have at most four incidences at cubic vertices: neither
$`u`$ nor $`v`$ has a parallel edge to either cubic. Hence
some other leg ends at an ordinary vertex $`y`$. This endpoint
is different from $`x`$. An additional $`ux`$ edge would
contradict simplicity of $`e`$, while an edge $`vx`$ would
make a triangle through $`e`$ containing the doubled edge
$`uv`$, contrary to the preceding triangle-simplicity proof.

Pair the $`e`$-leg with this ordinary leg first. The resulting
graph $`P`$ has a quartic tip and a new ordinary-to-ordinary
edge $`g=xy`$, and $`\mu(P)=\mu(R)-4`$. Every flow lifts
through $`L`$ to $`R`$, retaining $`b_w=\kappa' f(g)`$
for a fixed sign $`\kappa'`$ determined by orientation.
For a shore $`U`$ excluding the tip, the cut is unchanged
unless it contains both $`x,y`$, in which case it decreases
by two. In $`R`$ such a shore excludes both $`u,v`$.
No old cubic star or old four-cut can decrease: its tip-free
shore contains neither $`x`$ nor $`y`$. Consequently $`P`$
is 3-edge-connected.

A new three-cut would come from an old five-shore $`U`$
containing $`x,y`$ and crossed by $`e`$. If $`U`$ contains
neither cubic, it is a nontrivial ordinary five-shore crossed
by $`e`$, excluded by pruning. If it contains both cubics,
its ordinary complement contains the distinct vertices $`u,v`$
and is another excluded nontrivial five-shore crossed by $`e`$.
Thus every new three-cut separates $`w,r`$. The new edge
$`g`$ crosses none of these decreased cuts, and it avoids
the unchanged cubic stars. The graph $`P`$ is admissible
with marks $`w,r`$, so it is flowable by marked minimality.
Moreover $`P-g`$ is 3-edge-connected.

Apply the earlier three-cut localization while retaining $`g`$.
It preserves the rigid relation and the avoiding-path witness,
and leaves two cubic stars, quintics, and at most one quartic.
If the quartic tip is discarded, a discarded three-shore
contains that quartic and one cubic, so its measure $`m`$
is at least four. Capping the opposite shore therefore lowers
measure by at least three, yielding a clean core of measure
at most $`\mu(R)-7`$.

If the quartic remains, it is not an endpoint of $`g`$.
Every pair of ordinary vertices now has local edge connectivity
at least four, and every pair has connectivity at least three.
Completely split this quartic by Mader's theorem. The same
even-degree intermediate argument applies. A loop at a surviving
quintic would leave cut degree three, violating its preserved
connectivity to another ordinary vertex; the two endpoints of
$`g`$ supply such vertices. Cubic loops are also impossible.
The resulting three-cuts are again only cubic stars, the
untouched edge $`g`$ retains the relation, and deleting it
supplies three avoiding paths. This split lowers measure by
three, again giving a clean core of measure at most
$`\mu(R)-7`$.

Both cases contradict the minimum choice of $`R`$. Since
parallel edges at cubics and ordinary multiplicities above two
were already excluded, the minimum clean relational core is
simple. This removes all parallel edges; it does not exclude
ordinary triangles or bound the order of the core.

**Every ordinary five-shore is a singleton.**
The previous pruning handled ordinary five-shores avoiding or
crossed by $`e`$. Suppose now that an ordinary five-shore $`B`$
contains the whole edge, and put $`A=V(R)\setminus B`$.
If $`A`$ contains $`k`$ ordinary vertices, then

```math
m(A)=\frac{5+7k}{2},\qquad k\ge1\text{ odd},\qquad m(A)\ge6,
\qquad \mu(R)=m(A)+m(B)+5.
```

The quintic cap $`Q_B`$ is 5-edge-connected. A cap-free
cut is an old ordinary cut, so cannot be a cubic star or the
four-cut around $`w,r`$; its shore cannot be the complement
of $`\{w,r\}`$, since $`A`$ contains an ordinary vertex.
For any specified minority position, expand the cap into the
three-cubic path realizing it. This is admissible with its three
new cubics as marks: complement a cut separating them to put
at most one new cubic in its shore; a proper nonempty old shore
then gives the bound $`5+3-2a\ge4`$, with $`a\le2`$.
Extreme shores are also bridgeless, and mark-free cuts inherit
the cap's connectivity. The expansion has measure
$`m(B)+10\le\mu(R)-1<\mu(H)`$. Thus $`B`$ supports
all five minority types.

Orient boundary values outward from $`B`$, with majority
value $`a`$. For $`\sigma\in\{1,-1\}`$, let
$`D_\sigma`$ be the types on which every nowhere-zero
$`B`$-flow satisfies $`f(e)=\sigma a`$. These two sets
are disjoint because every type is supported.

**A deterministic sign occupies at most two types.**
If three types $`S`$ belonged to one $`D_\sigma`$,
split the cap of $`Q_B`$ into a cubic $`c`$ receiving
the two complementary ports and a quartic $`d`$ receiving
$`S`$, joined by an edge. This cap permits exactly the
minority positions in $`S`$: the two ports at $`c`$
must have a common value and hence are both majority positions.
Its cubic phase is a fixed signed majority value. Consequently
every flow has a fixed signed relation between $`f(e)`$
and that one cubic phase.

This expansion has only its cubic-star three-cut. For a cut
separating the new roots, complement to put $`c`$ inside
and $`d`$ outside. With a proper nonempty old shore $`U`$,
its size is

```math
\delta_{Q_B}(U)+3-2a_C\ge5+3-4=4,
\qquad a_C\le2.
```

The extreme cuts are the cubic and quartic stars. The graph
is flowable since $`B`$ supports $`S`$. The saved one-cubic
phase conversion, which allows the retained quartic, gives an
admissible nonflow graph at cost five. Its measure is

```math
m(B)+13\le\mu(R)+2\le\mu(H)-11.
```

This is impossible. Hence $`|D_\sigma|\le2`$ for each sign.

**The exterior cannot use only one deterministic sign.**
Let $`T`$ be the nonempty set of types supported by $`A`$.
Fixing an $`A`$-flow and gluing it to every compatible
$`B`$-flow shows that $`T\subseteq D_1\cup D_{-1}`$.
On a type in $`D_\sigma`$, every compatible exterior has
$`b_w=\kappa\sigma a`$. The boundary values still point
outward from $`B`$; they are the values outward from the
cap vertex $`q`$ in the quintic cap $`Q_A`$.

Suppose all types of $`T`$ use one sign $`\sigma`$.
Then $`|T|\le2`$. Choose three ports $`S`$ disjoint from
$`T`$ and split $`q`$ into a cubic $`c`$ on the other
two ports and a quartic $`d`$ on $`S`$. The resulting
graph is nonflow, since its cap permits precisely $`S`$.
It has measure $`m(A)+8<\mu(H)`$ and is bridgeless:
on the cubic side of a separating cut the lower bound is
$`3+3-4=2`$; extreme cuts have size three or four.

Mark $`w,r,c`$. A three-cut failing admissibility must have
a mark-free shore consisting of $`d`$ and an ordinary set
$`D\subset A`$. A shore containing neither new root
would instead be an impossible old ordinary three-shore.
For the former shore the exact equation is

```math
\delta_R(D)+4-2a_S=3,\qquad a_S\le3.
```

Every nonempty such $`D`$ has old boundary at least five,
so $`\delta_R(D)=5`$ and $`a_S=3`$. Since $`D`$
avoids the whole distinguished edge, earlier pruning forces
$`D=\{v\}`$ for an ordinary vertex $`v`$. All three
chosen ports therefore attach to this same vertex. Without
this coincidence, the split would already be an admissible
nonflow graph smaller than $`H`$.

Take any flow of $`Q_A`$. Its type is in $`T`$ and outside
$`S`$, so the three parallel edges from $`q`$ to $`v`$
all have majority value $`a`$. Reverse all three. Conservation
is preserved because $`3a=0`$ in $`\mathbb F_3`$, and
$`b_w`$ is unchanged. The new cap majority is $`-a`$;
its minority moves to the other of the two ports outside $`S`$.
This is another actual $`A`$-type, hence still belongs to
$`T`$. Full support of $`B`$ permits gluing it back, but
the common deterministic sign would require both
$`b_w=\kappa\sigma a`$ and $`b_w=-\kappa\sigma a`$.
This contradiction proves that $`T`$ realizes both signs.

Choose $`i\in T\cap D_{-1}`$ and $`j\in T\cap D_1`$.
Replace $`A`$ by the earlier triangle with cubic vertices
$`p,q`$ and quintic vertex $`t`$, attaching port $`i`$
at $`p`$, port $`j`$ at $`q`$, and the other three at
$`t`$. It supports exactly $`\{i,j\}`$. With the same
outward-from-$`B`$ convention, type $`i`$ has
$`b_p=a,f(e)=-a`$, while type $`j`$ has
$`b_p=-a,f(e)=a`$. Thus $`f(e)=-b_p`$ in every flow.
The graph is flowable, and the saved 5-connected-cap cut proof
makes it a clean relational core with only two cubic stars.
Its measure change is $`6-m(A)`$, strictly negative if
$`k\ge3`$.

If $`k=1`$, then $`A=\{w,r,z\}`$ has exactly three
internal edges. The absence of parallel edges at cubics forces
the triangle $`wrz`$. This is precisely the saved equality
cleanup above: delete $`w,r`$ and their five incident edges,
add the wire between their external neighbors, and transfer
the relation to an edge-pair relation. A loop contradicts
free variation. Otherwise every three-shore omitting the one
remaining cubic contains both whole rigid edges, by the earlier
ordinary-shore pruning. The forbidden-pair conversion is then
admissible at measure $`\mu(R)-1<\mu(H)`$. Its proof
does not require a triangle through $`e`$, only this exterior
triangle and the retained rigid relation.

Both cases are impossible. There is no ordinary five-shore
containing the whole edge $`e`$. Combining all three placements
of $`e`$, every ordinary five-shore is a singleton. Equivalently,
every nontrivial five-cut separates the two cubic vertices.
Their three-cuts and possible adjacent-pair four-cut remain;
no order bound or nonvanishing conclusion follows yet.

**A separating five-cut has at least four types on each shore.**
Let a nontrivial five-cut have shores $`A,B`$, with
$`w\in A`$ and $`r\in B`$. The quintic cap on either
shore has only its old cubic-star three-cut and no four-cut:
neither side of the possible old four-cut around $`w,r`$
is contained in either shore. Its cubic has at most one boundary
port. Two such ports would give a four-cut after removing the
cubic from the shore, and three would give a two-cut.
If a shore has $`k`$ ordinary vertices, the degree count gives
$`k\ge2`$ even and $`m=7k/2\ge7`$.

Replace its cap by the triangle with two new cubics receiving
one port each and a quintic receiving the other three. This
permits any prescribed pair of minority types. It has only the
three cubic-star three-cuts. To check a cut separating the
new triangle, complement to put one new vertex in its shore.
At a new cubic the bound is $`\delta(U)+3-2a`$, with
$`a\le1`$. At the new quintic it is
$`\delta(U)+5-2a`$, with $`a\le3`$. An old cut of size
at least five gives a bound at least four; an old cubic-star
three-cut receives at most one port and also gives a bound
at least four. There is no old four-cut. The extreme cuts
give only the new cubic stars as three-cuts.
This is admissible with its old cubic and two new cubics as
marks. Its measure is $`m(A)+11\le\mu(R)-1`$, or the
corresponding bound with $`A,B`$ exchanged. Marked minimality
therefore makes it flowable for every chosen pair of types.
Each shore support hits every pair of the five types, so

```math
|T_A|\ge4,\qquad |T_B|\ge4.
```

We also use the cubic/quartic cap on a chosen three-element
set $`S`$, with the cubic receiving the other two ports.
On either one-cubic shore this expansion is 3-edge-connected
and has only its two cubic-star three-cuts. A nontrivial
three-cut separating the new roots, complemented to the
new cubic side, would satisfy $`\delta(U)=2a_C\le4`$,
which is impossible. A new two-cut would require the old
cubic star to receive both cubic-side ports, also impossible.
This observation keeps the full phase relation when a supported
three-type cap is used as a replacement.

**A nontrivial five-cut must cross the distinguished edge.**
First suppose $`e`$ lies wholly in $`A`$, its distinguished
cubic's shore. Choose three supported $`B`$-types $`S`$
including a type from an actual flow of $`R`$. Replace
$`B`$ by the cubic/quartic cap supporting $`S`$. The result
is flowable, and every flow extends through $`B`$, retaining
$`b_w=\kappa f(e)`$. It has two cubic-star three-cuts and
one quartic vertex away from $`e`$. Its measure is

```math
m(A)+8=\mu(R)+3-m(B)\le\mu(R)-4.
```

Completely split that quartic by Mader's theorem, preserving
local connectivity at least four between ordinary vertices and
at least three between all vertices. The two untouched ordinary
endpoints of $`e`$ exclude degree-consuming loops, exactly as
in the previous quartic-away-from-the-edge reductions. The
result is a smaller clean relational core, of measure at most
$`\mu(R)-7`$, a contradiction.

Now suppose $`e`$ lies wholly in $`B`$. Put
$`I=T_A\cap T_B`$, so $`|I|\ge3`$, and describe its
boundary tuples by their majority value $`a`$ outward from
$`A`$. Independence of the two shore choices and the universal
relation show that on each $`i\in I`$, both $`b_w/a`$
and $`f(e)/a`$ are fixed signs. Write $`\varepsilon_i`$
for the first sign. There is at most one port incident with
$`w`$.

Suppose both signs occur on types in $`I`$ other than that
possible cubic port. Choose such opposite-sign types $`i,j`$.
Close their two ports in $`A`$ by a wire $`g`$, and attach
the other three ports to a new cubic $`t`$. This cap supports
exactly $`\{i,j\}`$: the three values at $`t`$ are equal,
and the wire supplies an opposite pair. The ratio $`f(g)/a`$
changes sign between the two types, as does $`b_w/a`$.
Hence every resulting flow satisfies $`b_w=\eta f(g)`$
for one fixed sign $`\eta`$. The graph is flowable. A loop
$`g`$ would have a freely variable nonzero value, contradicting
this relation, so its ordinary endpoints are distinct.

For a shore $`U\subseteq A`$ omitting $`t`$, the exact
cut formula is

```math
\delta(U)=\delta_R(U)
 -2\,\mathbf 1[\text{both selected port endpoints lie in }U].
```

The old cubic star cannot decrease, and there is no old
four-cut inside $`A`$. Thus the graph is 3-edge-connected.
A new three-cut comes from an old five-shore containing both
distinct ordinary endpoints of $`g`$. Such a shore cannot be
ordinary, since every ordinary five-shore is now a singleton.
It therefore contains $`w`$ and separates the two cubics
$`w,t`$. The edge $`g`$ crosses no three-cut. Its avoiding
paths and the earlier two-mark localization give a clean
relational core of measure at most
$`m(A)+5=\mu(R)-m(B)<\mu(R)`$, a contradiction.

In the remaining case, all types of $`I`$ away from the
possible cubic port have one sign $`\varepsilon`$. Choose
three types $`S\subseteq T_A`$ avoiding that port; this is
possible because $`|T_A|\ge4`$. If there is no cubic port,
choose any three supported types. All types in
$`S\cap T_B`$ have sign $`\varepsilon`$, and this
intersection is nonempty. Replace $`A`$ by the cubic/quartic
cap supporting $`S`$. Its new cubic phase is a fixed signed
majority value. Thus every flow satisfies a fixed signed
relation between this new cubic phase and $`f(e)`$ in
$`B`$. The graph is flowable, has only its two cubic-star
three-cuts, and its quartic avoids $`e`$. Its measure is
$`m(B)+8\le\mu(R)-4`$. The same complete split therefore
gives another strictly smaller clean core.

Neither whole-edge placement is possible. Every nontrivial
five-cut must separate $`w,r`$ and cross $`e`$.

**The crossed cut has a specified missing minority type.**
For such a cut, keep $`A`$ as the $`w`$-shore and $`B`$
as the $`r`$-shore, and let $`p`$ denote the port of $`e`$.
If $`p\in T_B`$, choose three supported $`B`$-types
$`S`$ containing $`p`$ and a type from an actual $`R`$-flow.
Replace $`B`$ by the cubic/quartic cap on $`S`$. Every
flow extends through $`B`$ and retains the relation. Because
$`p\in S`$, the distinguished edge now joins an ordinary
vertex of $`A`$ to the quartic, rather than to the new
cubic. The only three-cuts are the two cubic stars, so this
edge has three avoiding paths between the cubics.

The capped graph has measure at most
$`\mu(R)-4\le\mu(H)-17`$. These are precisely the
endpoint and measure hypotheses of the saved remaining-quartic
elimination: the distinguished edge has its quartic endpoint
and its other endpoint is quintic. That elimination and its
low-cut cleanup give a smaller clean relational core, another
contradiction. Hence

```math
T_B=\{\text{all five minority types}\}\setminus\{p\}.
```

On every compatible type, the value at port $`p`$ is therefore
the boundary majority, so the distinguished cubic's phase is
a fixed signed majority value on $`T_A\cap T_B`$.
This does not determine the phase at $`r`$ or prove that
$`T_A`$ also omits $`p`$. The next replacement avoids needing
either assertion and excludes the crossed case as well.

**A wire cap eliminates the last five-cut case.**
Choose a supported type $`i\ne p`$ whose port in $`B`$
has an ordinary endpoint; at most one of the four supported
ports is incident with $`r`$. Close ports $`p,i`$ by a
wire $`g`$, and attach the other three ports to a new cubic
$`t`$. This cap supports exactly $`\{p,i\}`$. Since
$`B`$ omits $`p`$, every resulting flow has type $`i`$,
so the value of $`g`$ is a fixed signed value of $`b_t`$.
The graph is flowable because $`i`$ is supported. A loop
$`g`$ would have a freely variable nonzero value, switching
the boundary type from $`i`$ to the forbidden $`p`$ while
leaving everything else unchanged. Hence its two ordinary
endpoints are distinct.

For a shore $`U\subseteq B`$ omitting $`t`$, the same
exact wire-cap formula gives

```math
\delta(U)=\delta_R(U)
 -2\,\mathbf 1[\text{both selected port endpoints lie in }U].
```

The old $`r`$-star cannot decrease, and no old four-cut
has a shore contained in $`B`$. The graph is therefore
3-edge-connected. A new three-cut comes from an old five-shore
containing both distinct ordinary endpoints. It cannot be an
ordinary singleton, so it contains $`r`$ and separates
$`r,t`$. The edge $`g`$ crosses none of these cuts or
the old cubic star. Three paths between the cubics avoid it,
and the two-mark localization gives a clean relational core
of measure at most

```math
m(B)+5=\mu(R)-m(A)<\mu(R).
```

This contradicts minimality. The replacement uses only the
missing $`B`$-type, not a transfer of the original $`w`$
phase. Thus no nontrivial five-cut remains. In the minimum
simple relational core, every cut of size at most five is a
vertex star, except possibly the four-cut around the adjacent
cubic pair. This is not a bound on core order or a proof of
nonvanishing.

**A full-support majority extractor.**
The following related local tensor is also explicit, although
the preceding wire proof does not require it.
Use four new vertices $`c,a,b,d`$ with internal edges

```math
ca,\ cb,\ cd,\ ab,\ bd.
```

Put two ports at $`a`$, one at $`b`$, and two at $`d`$.
Then $`c`$ is cubic and $`a,b,d`$ are quartic. Let
$`\beta`$ be the common outward cubic value, let
$`s_1,s_2`$ be the sums of the two port pairs, and let
$`z_p`$ be the middle port value, all outward from this cap.
Orient the two remaining internal edges $`a\to b,d\to b`$.
Their values must be

```math
\beta-s_1,\qquad \beta-s_2.
```

The equation at $`b`$ is exactly
$`s_1+s_2+z_p=0`$. For a five-port tuple with majority
$`\varepsilon`$, each pair sum is either $`0`$ or
$`-\varepsilon`$, and at least one is $`-\varepsilon`$.
Nonzero internal values therefore force
$`\beta=\varepsilon`$, and this choice always works.
The cap supports all five types and extracts their majority
as its cubic phase. For each fixed nonzero zero-sum boundary
tuple this extension is unique, since the cubic phase and all
five internal values are determined. Its boundary-count tensor
on nonzero ports is therefore exactly the quintic conservation
tensor.

**Ordinary six-shores have at most one missing balanced type.**
Continue with the least-measure simple relational core $`R`$,
after the five-cut pruning. Let $`B`$ contain neither cubic and
have $`\delta_R(B)=6`$, and put $`A=V(R)\setminus B`$.
A balanced six-port type is a partition into two triples, up to
global sign; there are ten such types, besides the uniform type.
Write $`m(B)=|B|+|E_R(B)|`$ as before.
Every nonempty shore $`U\subseteq B`$ has cut size at
least five, and a five-cut isolates an ordinary vertex.
Indeed, the exceptional ordinary four-shore
$`V(R)\setminus\{w,r\}`$ cannot lie in the ordinary
six-shore $`B`$.

Every vertex of $`B`$ has at most two boundary ports. If $`v`$
had $`h\ge3`$, then

```math
\delta_R(B\setminus\{v\})=11-2h\le5.
```

The remaining shore is nonempty and ordinary. A three-cut is
impossible, and a five-cut would make that shore one ordinary
vertex. Then $`B`$ would have two vertices, whose boundary in a
simple quintic graph is at least eight, not six.

Close any two ports with distinct internal endpoints by an edge,
and join the other four to a quartic cap. A cap-free shore
$`U\subseteq B`$ has cut

```math
\delta_R(U)-2\mathbf1[
  \text{both closed-port endpoints lie in }U].
```

For proper nonempty $`U`$, a decrease to three would require an
old ordinary five-shore containing both distinct endpoints.
That cannot be a singleton. The full shore $`B`$ has new
boundary four, so the cap is 4-edge-connected. Replace its
quartic vertex by the two-cubic four-pole selecting any prescribed
balanced four-port type. For a cut separating the new cubics,
the usual bound is $`4+3-2a\ge3`$, with $`a\le2`$; cuts
keeping them together are unchanged. Hence the graph is
admissible with two marks. Its measure is $`m(B)+8`$, at most
$`\mu(R)`$ because $`m(A)\ge2`$ and
$`\mu(R)=m(A)+m(B)+6`$. It is smaller than $`H`$, so the
prescribed four-port type is positive.

If the two closed ports share an endpoint $`v`$, first delete
the resulting loop. The same cut formula now reads
$`\delta_R(U)-2\mathbf1[v\in U]`$. Its only three-cut is
the $`v`$-star; all other cuts of the quartic cap have size
at least four. The vertex $`v`$ has become cubic and has no
remaining boundary port. Expanding the cap into two cubics
therefore remains bridgeless: the old $`v`$-star cannot decrease
when a new cap cubic is included, and every other separating
cut has the preceding lower bound three. Every three-cut
separates the three marks. The measure is $`m(B)+7<\mu(H)`$,
so this graph also has a flow for the prescribed four-port type.
Restoring the freely variable loop gives both opposite assignments
on the closed pair.

Any two distinct balanced six-port types $`P,Q`$ have a unique
closing pair that makes their remaining four-port types agree.
Indeed, choose their positive triples to meet in two positions;
their two-element symmetric difference is that pair. Conversely,
a fixed balanced four-port tuple has exactly these two balanced
lifts through the opposite pair. If its endpoints are distinct,
the positive cap supplies at least one lift; if they coincide,
both lifts occur. Thus two balanced types cannot both be missing.
Every ordinary six-shore supports at least nine balanced types.
In particular, if its ports form three coincident-endpoint pairs,
all ten occur: every balanced triple splits at least one such pair.

There are at least ten supported types among all eleven.
To see the additional assertion, cap any partition of the six
ports by two disjoint cubic stars. This cap supports precisely
the uniform type and that balanced partition. For a proper
old shore and one new cubic, the cut is
$`\delta_R(U)+3-2a`$, where $`a\le3`$.
The only nominal decrease below three would require a quintic
singleton carrying three ports, which was excluded above.
All three-cuts separate the two cap marks. Its measure is again
$`m(B)+8<\mu(H)`$, so at least one of the two types occurs.
Consequently a missing balanced type forces the uniform type,
and a missing uniform type forces all ten balanced types.

**Every ordinary six-shore contains the distinguished edge.**
Suppose that at least one endpoint of $`e`$ lies in the
exterior $`A`$. Each exterior cubic has at most one boundary
port: two would give a forbidden five-cut around $`B`$ together
with that cubic, and three would give a cubic-star three-cut
forcing $`A=\{w,r\}`$. The latter is impossible because
$`A`$ contains an ordinary endpoint of $`e`$. Each ordinary
exterior vertex has at most two ports. Otherwise adjoining it
to $`B`$ gives a cut of size five, three, or one, whose other
shore contains both cubics.

Replace $`B`$ by two quartic vertices $`a,b`$ joined by an
edge, attaching three ports to each. For a fixed six-port
boundary, its internal edge is determined by the sum of either
triple and must be nonzero. Consequently this cap supports all
nine balanced types other than the chosen triple partition,
and does not support the uniform type. Choose its partition
to be the possible missing balanced type of $`B`$; if none
is missing, use any partition. Every cap flow then extends
through $`B`$.

Call the replacement $`P`$. To check its cuts, complement
until at most one new quartic is in the shore. A cut with
neither new quartic is an old cut of $`R`$. For a proper
nonempty old shore $`U\subset A`$ and one new quartic,
the cut is

```math
\delta_R(U)+4-2h,\qquad 0\le h\le3,
```

where $`h`$ counts that quartic's ports entering $`U`$.
An old cubic-star cut has $`h\le1`$; the possible old
four-cut around $`w,r`$ has $`h\le2`$; and an old
quintic-star cut has $`h\le2`$. Every other old cut has
size at least six. Thus every such mixed cut has size at
least four. The extreme old shores give quartic stars.
It follows that $`P`$ is loopless and 3-edge-connected,
with only the original two cubic-star three-cuts. It is
admissible with marks $`w,r`$.

There is substantial measure slack. The shore $`B`$ has
even order and

```math
|E_R(B)|=\frac{5|B|-6}{2}.
```

Simplicity excludes orders two and four, whose required internal
edge counts would exceed those of complete graphs. Hence
$`|B|\ge6`$ and $`m(B)\ge18`$. The replacement satisfies

```math
\mu(P)=m(A)+9=\mu(R)+3-m(B)\le\mu(H)-28.
```

Marked minimality therefore makes $`P`$ flowable. Every flow
lifts to $`R`$, retaining the cubic phase and the distinguished
edge value. If $`e`$ stays wholly in $`A`$, it is unchanged;
if it crosses the six-cut, its replacement $`g`$ joins its
old ordinary endpoint to one of the new quartics, with the
induced orientation. In either case the relation is inherited.

Any two noncubic vertices of $`P`$ have local edge connectivity
at least four, and all vertex pairs have local connectivity at
least three. If $`e`$ stays outside, completely split both
quartics by Mader's theorem, preserving these connectivities.
If $`e`$ crosses, first split only the quartic not incident
with $`g`$. The degree-two intermediate stage has no incident
bridge, by the same retained-connectivity argument used earlier.
No loop is created: a quintic endpoint would have cut degree
at most three, a quartic endpoint at most two, and a cubic
endpoint at most one. These contradict the preserved local
bounds. In the outside case the two ordinary endpoints of
$`e`$ survive; in the crossed case the surviving quartic
and the old ordinary endpoint of $`g`$ do so.

After these splits a three-cut cannot separate ordinary vertices.
Its shore containing no ordinary vertex consists of one or both
cubics; the two-cubic shore has even cut size. Thus the only
three-cuts are still the cubic stars, and marked minimality
supplies flowability. All flows lift through the splits and
the cap, so the rigid relation survives.

In the outside case the resulting graph is already a clean
relational core: all noncubic vertices are quintic, the untouched
ordinary edge lies in no three-cut, and deleting it leaves three
paths between the cubics. Its measure is

```math
\mu(P)-6=\mu(R)-m(B)-3<\mu(R).
```

In the crossed case there is one quartic at the distinguished
edge, and the other endpoint is quintic. Deleting this edge
likewise leaves a 3-edge-connected graph and three avoiding
paths. Its measure is

```math
\mu(P)-3=\mu(R)-m(B)\le\mu(H)-31.
```

The proved remaining-quartic elimination and low-cut cleanup
apply with ample room for their five-unit reconversions. They
give a still smaller clean relational core with an ordinary
distinguished edge. Either case contradicts the minimum
choice of $`R`$.

Consequently every ordinary six-shore of the minimum core
contains both endpoints of its distinguished edge. Shores
containing the whole edge, six-cuts separating the cubics,
and unbounded core order remain possible.

**Uniform absence gives a further descent.**
Let $`B`$ be an ordinary six-shore and put
$`A=V(R)\setminus B`$. If the uniform boundary state is absent
on $`B`$, then $`A=\{w,r\}`$ and the cubics are nonadjacent.
Thus every other ordinary six-shore of the minimum core has a
positive uniform state.

To prove this, fix a nowhere-zero flow of $`R`$. Its boundary
on $`B`$ has a balanced type $`P=\{P^+,P^-\}`$, with values
$`a_0`$ on $`P^+`$ and $`-a_0`$ on $`P^-`$. Replace $`A`$
by two disjoint cubic stars $`c_+,c_-`$ on those triples, obtaining
$`S`$. The cap supports exactly $`P`$ and the uniform type.
The latter is absent on $`B`$, so every flow of $`S`$ has type
$`P`$, and the fixed flow supplies at least one such flow.

For every flow of $`B`$ with values $`a,-a`$ on these triples,
glue the fixed exterior flow scaled by $`a/a_0`$. The original
rigid relation then gives a fixed sign $`\tau`$ such that

```math
f(e)=\tau a.
```

The boundary is oriented outward from $`B`$, so the new cubic
phases are $`b_{c_+}=-a`$ and $`b_{c_-}=a`$. Consequently every
flow of $`S`$ satisfies $`b_{c_+}=-\tau f(e)`$. The edge $`e`$
remains ordinary-to-ordinary. This transfer uses the absence of
the uniform state; it does not presume rigidity on a newly
admitted boundary type.

For a proper nonempty $`U\subset B`$ and a cut containing
exactly one new cubic, let $`h\le3`$ count its ports entering
$`U`$. The cut size is

```math
|\delta_R(U)|+3-2h.
```

An old five-cut isolates an ordinary vertex, which has at most
two ports, so this size is at least four. Every other such old
cut has size at least six, giving size at least three, with
equality only when $`|\delta_R(U)|=6`$ and $`h=3`$. Cuts
containing neither new cubic are old ordinary cuts; those
containing both are handled by complementation. The extreme
old shores give the new cubic stars. Hence $`S`$ is
three-edge-connected and every three-cut separates its cubics.
For a nonstar three-cut the old shore $`U`$ is an ordinary
six-shore, so the preceding pruning puts the whole edge $`e`$
inside $`U`$. Thus $`e`$ crosses no three-cut of $`S`$.

It follows that $`S-e`$ is three-edge-connected. Three
edge-disjoint paths between the new cubics avoid $`e`$ and
provide the ordinary witness with cubic phases $`1,-1`$ and
$`e`$-value zero. Apply the earlier two-mark three-cut
localization, always retaining the shore containing $`e`$.
Both cubic caps are smaller admissible graphs. If the old
distinguished cubic is discarded, fixing and scaling a flow on
that cap transfers the rigid relation to the retained cap's
cubic phase. Each avoiding path crosses the three-cut exactly
once, so the witness survives. Iteration gives a clean
relational core of measure at most $`\mu(S)`$.

The exact comparison is

```math
\mu(S)=m(B)+8=\mu(R)+2-m(A)\le\mu(R)<\mu(H).
```

Only $`m(A)\ge2`$ is used; the exterior need not be connected.
If $`m(A)>2`$, this contradicts the minimum choice of $`R`$.
Equality forces $`A=\{w,r\}`$ with no internal edge. In that
case the cap reproduces the original two stars, and uniform
absence says precisely that every flow of $`R`$ has
$`b_w=-b_r`$. This equality case, positive uniform states,
cubic-separating six-cuts and unbounded core order remain.

**Safe exterior pairings give additional supported types.**
Let $`B`$ be an ordinary six-shore and
$`A=V(R)\setminus B`$, with $`A\ne\{w,r\}`$.
Every ordinary vertex of $`A`$ has at most two ports:
three or more would give a cut of size $`11-2h\le5`$
around $`B`$ together with that vertex, whose complement
contains both cubics. Each cubic has at most one port:
two give a forbidden five-cut, while three force the excluded
exterior $`\{w,r\}`$ by the cubic-star three-cut classification.

Let $`Q`$ be a perfect matching of the six ports that contains
no coincident-endpoint pair in $`A`$ and does not pair the
ports at $`w,r`$ when those vertices are adjacent. Closing
$`A`$ by $`Q`$ gives a loopless graph $`G_Q`$ with the same
vertex degrees. It is three-edge-connected and has only its
two cubic-star three-cuts, as the following full cut audit shows.
This uses the port-count method of
[the earlier safe-pairing argument](TENSOR-SECTIONS.md#a-six-port-support-bound-gives-a-four-port-reduction);
the connectivity claim here is for the present marked core.

For a nonempty proper $`D\subset A`$, write $`a`$ for its
number of ports, $`d=|\delta_{R[A]}(D)|`$, and $`j`$ for
the number of matching edges crossing it. Then

```math
|\delta_{G_Q}(D)|=d+j,\qquad
|\delta_R(D)|=d+a,\qquad
|\delta_R(A\setminus D)|=d+6-a.
```

Complement within $`A`$ so that $`a\le3`$. Suppose
$`d+j\le3`$.

- If $`a=0`$, then $`j=0`$ and the old cut forces
  $`d=3`$ and a cubic singleton.
- If $`a=1`$, then $`j=1`$ and the old cut forces
  $`d=2`$ and a cubic singleton.
- If $`a=2,j=2`$, then $`d\le1`$ would give a cubic
  singleton carrying two ports, or a cut smaller than three.
- If $`a=2,j=0`$, then $`d\le3`$. Values $`d\le1`$
  are excluded as above. For $`d=2`$, the old four-cut
  forces $`D=\{w,r\}`$, and the paired ports are the
  excluded adjacent-cubic pair. For $`d=3`$, the old
  five-cut isolates an ordinary vertex carrying both paired
  ports, contrary to the distinct-endpoint condition.
- If $`a=3,j=3`$, then $`d=0`$ would make both old
  shores cubic singletons carrying three ports.
- If $`a=3,j=1`$, then $`d\le2`$ and both disjoint old
  shores have cut size $`d+3`$. At $`d=0`$ they would
  be cubic singletons carrying three ports; at $`d=1`$
  both would be the unique four-shore $`\{w,r\}`$;
  at $`d=2`$ both would be ordinary singletons although
  $`A`$ contains the two cubics.

Neither old shore can be the complement of a vertex star or
the full ordinary complement of $`\{w,r\}`$: both omit
the ordinary six-shore $`B`$. Thus these are all small-cut
cases. The only surviving three-cuts are cubic stars.

The graph $`G_Q`$ is admissible with marks $`w,r`$, and

```math
\mu(G_Q)=m(A)+3=\mu(R)-m(B)-3<\mu(H).
```

It therefore has a flow. Equivalently, $`A`$ supports a
balanced type opposite on every pair of $`Q`$.
Coincident pairs in $`A`$ are disjoint; the optional
adjacent-cubic pair is disjoint from them. There are at most
three such forbidden pairs, so they spoil at most
$`3\cdot3-3+1=7`$ of the fifteen matchings. At least eight
safe matchings remain. A single balanced type is compatible
with exactly $`3!=6`$ matchings, so $`A`$ supports at least
two balanced types. Since $`B`$ misses at most one, the
shores have a common supported balanced type.

**Three coincident boundary pairs are impossible.**
Suppose the ports of an ordinary six-shore $`B`$ form three
coincident pairs at three distinct vertices, and let $`M`$
be that matching. The saved support lemma gives all ten
balanced types on $`B`$.

There can be no $`A`$-flow opposite on every $`M`$-pair.
Otherwise extend it through $`B`$, then reverse every
internal $`A`$-edge and all six cut edges while fixing
the internal $`B`$-flow. Each paired contribution at a
$`B`$-vertex remains zero. This preserves a nowhere-zero
flow of $`R`$, fixes $`f(e)`$, and negates $`b_w`$,
contradicting the rigid relation.

If $`A=\{w,r\}`$, the cubics are nonadjacent. Simplicity
makes every $`M`$-pair join a port from each cubic, so
opposite cubic phases supply the forbidden state directly.
Otherwise the preceding exterior port bounds apply.
No pair of $`M`$ can also coincide in $`A`$, since that
would give parallel edges of $`R`$. The safe-pairing lemma
therefore supplies the forbidden state unless $`M`$ contains
the boundary-port pair of adjacent $`w,r`$.

In that last case call this pair $`M_0`$ and the other two
pairs $`M_1,M_2`$. Adjacent cubics have opposite phases,
so every $`A`$-flow is opposite on $`M_0`$. Conservation
says the other pairs are either both opposite, which was
excluded, or both uniform with opposite values. Choose
$`i\in M_1`$ and $`j\in M_2`$; they are opposite in
every $`A`$-flow.

Attach a cubic $`c`$ at ports $`i,j`$, a quintic $`q`$
at the other four ports, and the edge $`cq`$. This cap
supports exactly the zero-sum six-tuples with $`x_i=x_j`$,
so the resulting graph $`J`$ has no flow. It is nevertheless
admissible with marks $`w,r,c`$. Indeed, a cut with exactly
$`c`$ on its new side has size

```math
|\delta_R(U)|+3-2h,\qquad
h=|\{i,j\}\cap\{\text{ports entering }U\}|\le2.
```

For proper nonempty $`U\subset A`$, $`h\le1`$ gives
at least four. With $`h=2`$, an old cubic-star cut cannot
occur because each cubic has at most one port. An old
four-cut would give three only for $`U=\{w,r\}`$,
requiring $`\{i,j\}=M_0`$, contrary to the choice.
All other old cuts have size at least five. The extreme
shores give the new cubic and quintic stars; the other
cuts are old cuts or complements. Thus the only
three-cuts of $`J`$ are the three cubic stars. Finally,

```math
\mu(J)=m(A)+9=\mu(R)+3-m(B)<\mu(H),
```

using $`m(B)\ge18`$. Marked minimality contradicts its
nonflowability. Hence an ordinary six-shore has at most
two coincident-endpoint port pairs. This does not yet
exclude the remaining six-shores or bound core order.

**The uniform state occurs on exactly one side of a proper shore.**
Suppose $`m(A)>2`$. The preceding uniform-absent descent already
forces the uniform state on $`B`$. If it also occurred on $`A`$,
choose a common supported balanced type $`P`$ using the safe
pairings above. A fixed exterior flow for each of the two types
$`U,P`$ forces a unique homogeneous $`e`$-value on the
corresponding $`B`$-boundary, by the original rigid relation.

Cap $`B`$ by two disjoint cubic stars selecting exactly $`U,P`$.
Their phases agree on $`U`$ and are opposite on $`P`$.
Therefore any homogeneous choice of the two $`e`$-signs
equals a fixed sign times one of those cubic phases: the
four possibilities are $`\pm b_{c_+},\pm b_{c_-}`$.
This supplies a rigid cubic-to-$`e`$ relation on every flow
of the cap graph. Both types extend, so the graph is flowable.

The mixed-cut analysis and three-cut localization in the
uniform-absent descent apply verbatim: every nonstar
three-cut comes from an ordinary six-subshore and retains
the whole edge $`e`$ on one side. Its measure is again
$`m(B)+8=\mu(R)+2-m(A)<\mu(R)`$, a contradiction.
Consequently every ordinary six-shore with exterior larger
than the two nonadjacent cubics has a positive uniform state,
while its exterior has no uniform state. It also has at most
two coincident-endpoint port pairs. Neither this sign
separation nor the pairing restrictions bound core order.

**A larger exterior also forces a coincident pair.**
Continue with $`m(A)>2`$, so the exterior uniform state is
absent. Suppose all six port endpoints in $`B`$ are distinct.

For any port pair $`i,j`$, the cubic--quintic cap used above
selects exactly the states with $`x_i=x_j`$. Its cut audit
makes it admissible with marks $`w,r,c`$, except possibly
when $`i,j`$ are the boundary ports of adjacent $`w,r`$.
Its measure $`m(A)+9<\mu(H)`$ then forces a supported
balanced $`A`$-type with that equality. Thus at least fourteen
of the fifteen port pairs are covered by equality in some
supported balanced type.

One balanced type covers six pairs. Two distinct types share
exactly two pairs. Three distinct types share at most one:
two common intersecting pairs would fix a whole triple,
while two common disjoint pairs permit only two
$`3+3`$ partitions. Hence three types cover at most
$`18-6+1=13`$ pairs. The exterior supports at least four
balanced types.

Let $`C`$ be the types supported on both shores. Then
$`|C|\ge3`$, and $`A`$ has at most one type outside $`C`$.
Normalize its cubic phase to $`b_w=1`$. On each type
$`P\in C`$ exactly one oriented balanced vector
$`x_P\in\{\pm1\}^6`$ occurs: both orientations with this
same cubic phase would, after gluing a fixed $`B`$-flow
and its negative, violate the rigid relation.

Suppose $`x_P,x_Q`$ differ in two coordinates $`i,j`$.
They have opposite, swapped values there and the same
balanced tuple on the other four ports. Close $`i,j`$
on $`B`$ by a wire and attach the two-cubic four-pole
selecting that common four-port type. Its two lifts are
precisely $`P,Q`$. The two normalized exterior flows
force the same $`e`$-value on those lifts. Consequently
every flow of the cap graph satisfies a fixed relation
between $`e`$ and one of its new cubic phases.

The closing endpoints are distinct, so its intermediate
quartic cap is four-edge-connected by the earlier pair
closure proof. On expanding that cap, a nonstar three-cut
can only come from an old ordinary six-shore containing
both closed endpoints. Such a shore contains the whole
edge $`e`$. The two-mark localization therefore applies
and preserves the three avoiding paths. The cap is
flowable and has measure

```math
m(B)+8=\mu(R)+2-m(A)<\mu(R),
```

contradicting the minimum. Thus distinct vectors in
$`\{x_P:P\in C\}`$ have Hamming distance four; distance
six would give the same unoriented type.

If $`k=|C|`$, their real Gram matrix is $`8I-2J`$,
so positive semidefiniteness gives $`k\le4`$.
The sum of any three vectors has squared norm six.
Each coordinate is therefore $`1`$ or $`-1`$, rather
than $`3`$ or $`-3`$: no coordinate is fixed across
the three vectors. In particular, the exceptional
adjacent-cubic pair cannot exist, because its $`w`$-port
would have a fixed coordinate. Equality coverage is
therefore required on all fifteen pairs.

Those three vectors have three pairs of opposite coordinate
columns. Indeed, classify a coordinate by which row differs
from the other two. If $`c_i`$ is the number in class $`i`$,
the distances give $`c_i+c_j=4`$, hence $`c_i=2`$.
Let $`d_i`$ be the sum of the majority signs in that
class. The three balanced row sums give

```math
(d_1+d_2+d_3)-2d_i=0\qquad(i=1,2,3),
```

so all $`d_i=0`$. The two columns in each class are
opposites. If a fourth vector occurs, the four-vector
Gram matrix has the all-ones null vector, so it is
the negative sum of the first three and has the
same opposite-column pairs.

No type in $`C`$ has equal values on any of these
three disjoint pairs. The at most one additional
$`A`$-type cannot cover all three: a balanced positive
triple has odd size and cannot be a union of whole
pairs. This contradicts equality coverage. Therefore
a six-shore with $`m(A)>2`$ has at least one coincident
pair. Together with the preceding exclusion, it has
exactly one or two. The exterior $`A=\{w,r\}`$ with
nonadjacent cubics remains outside this assertion.

**Every ordinary six-shore is the full ordinary set.**
The preceding restrictions can be combined to exclude the remaining
proper shores without a finite sign-family enumeration. Suppose again
that $`m(A)>2`$. Write $`M`$ for the coincident-pair matching
on $`B`$ and $`N`$ for that on $`A`$. We have
$`|M|\le2`$, and simplicity gives $`M\cap N=\varnothing`$.
The uniform state is absent on $`A`$. If a balanced type
$`j`$ is missing on $`B`$, it is equal on every $`M`$-pair:
the earlier free-loop lift proves every type opposite on a
coincident pair positive.

First, the adjacent-cubic exception $`E`$ is absent. If $`w,r`$
were adjacent and each had a port to $`B`$, the nonempty ordinary
set $`D=A\setminus\{w,r\}`$ would have four edges to $`B`$
and two to $`\{w,r\}`$. Thus $`\delta_R(D)=6`$, although
$`D`$ omits the edge $`e`$ in $`B`$, contradicting the
whole-edge containment theorem. All fifteen equality caps are
therefore admissible. Their cut proof depends only on the exterior
port bounds, so it still applies when some endpoints in $`B`$
coincide. Equality coverage again gives at least four balanced
$`A`$-types.

A stronger exterior pairing test permits one loop. Let $`Q`$
contain at most one $`N`$-pair, close $`A`$ by $`Q`$,
and delete its possible loop. Its endpoint $`v`$ was ordinary,
had exactly two ports, and becomes a third cubic. The full cut
audit above is unchanged: loop deletion changes no cut, and
$`d+j`$ remains its size. The only newly permitted case is
$`a=2,j=0,d=3`$, which is precisely the new $`v`$-star.
The case $`a=2,j=0,d=2`$ would require the now excluded
pair $`E`$; all other cases are already excluded or are the
old cubic stars. Hence the graph is three-edge-connected with
only the stars of $`w,r`$ and possibly $`v`$ as three-cuts.
It is admissible with these at most three marks and has measure
at most $`m(A)+3<\mu(H)`$. Restoring the free loop when
necessary shows that $`A`$ meets every complete pairing
containing at most one $`N`$-pair.

Let $`C`$ be the balanced types common to both shores, and
let $`F=\{x_P:P\in C\}`$ be their vectors normalized
by $`b_w=1`$, as above. There are at least three;
each common type has exactly one orientation, and $`A`$ has
at most one type outside $`C`$. The distance-two descent also
applies whenever its particular closing pair has distinct
$`B`$-endpoints, even if other ports coincide. The intermediate
quartic cap remains four-edge-connected, because an ordinary
five-shore containing those two distinct endpoints cannot be a
singleton. After expansion, a nonstar three-cut still comes
from an ordinary six-shore containing both closing endpoints,
and hence contains whole $`e`$. The same rigid relation,
avoiding paths and localization give measure
$`m(B)+8<\mu(R)`$. Consequently two vectors in $`F`$
have Hamming distance four, except that distance two is
permitted only on a pair in $`M`$.

We next prove $`N=\varnothing`$. If $`ab\in N`$, swapping
opposite values on these two ports preserves every internal
$`A`$-edge value and the normalization $`b_w=1`$. Both
resulting types cannot be common: their distance-two pair
$`ab`$ does not belong to $`M`$. Thus one must be the
unique missing $`B`$-type $`j`$. Whenever an $`A`$-state
is opposite on $`ab`$, its type is therefore $`j`$ or
the $`ab`$-swap of $`j`$. Those two types have identical
compatibility with every complete pairing containing $`ab`$.

There exists a complete pairing containing $`ab`$ and no
other $`N`$-pair: among the three pairings of the remaining
four ports, at most one contains another pair of $`N`$.
The one-loop test supplies an opposite state. Hence $`j`$
exists and is opposite on $`ab`$. Repetition shows that
$`j`$ is opposite on every $`N`$-pair.

Fix $`ab\in N`$ and pair the remaining two positive entries
of $`j`$ together and its two negative entries together.
Together with $`ab`$ these give a complete pairing $`Q_*`$.
Its equal-sign pairs do not belong to $`N`$, so it passes
the one-loop test. But neither $`j`$ nor its $`ab`$-swap
is opposite on every $`Q_*`$-pair. The preceding classification
therefore forbids every $`A`$-flow of this pairing, a
contradiction. Thus $`N`$ is empty, and $`A`$ meets
all fifteen complete pairings as well as covering equality
on all fifteen coordinate pairs.

If $`F`$ has no distance-two pair, the preceding
$`8I-2J`$ Gram argument applies verbatim. Its three
opposite-column pairs cannot all be covered by equality
using the at most one extra $`A`$-type. This already
contradicts equality coverage.

Otherwise choose $`x,y\in F`$ differing on a pair
$`M_1\in M`$. They are opposite there and agree on the
other four coordinates. They meet the same two of the three
complete pairings containing $`M_1`$. The possible extra
type $`j`$ is equal on $`M_1`$, so it meets none.
Full pairing coverage forces a third vector $`z\in F`$,
opposite on $`M_1`$ and distinct from $`x,y`$.
If its distances to both were four, then

```math
z\cdot x=z\cdot y=-2,\qquad z\cdot(x-y)=0,
```

which would make $`z`$ equal on $`M_1`$. Thus $`z`$
has distance two from one of them. It cannot be another
swap on $`M_1`$, so $`M`$ has a second pair $`M_2`$
and $`z`$ is obtained by swapping that pair.

The vectors $`x,y,z`$ are therefore three corners of the
four-state rectangle obtained by independently swapping
$`M_1,M_2`$. Both pairs are opposite, and balance makes
the remaining coordinate pair $`\{s,t\}`$ opposite too.
Any vector of $`F`$ outside this rectangle must be equal
on $`M_1`$: otherwise its distances to $`x,y`$ force
another rectangle corner. Applying the same argument to
the $`M_2`$-adjacent pair among $`x,y,z`$ makes it
equal on $`M_2`$. Balance then forces it opposite on
$`\{s,t\}`$. The possible extra type $`j`$ is likewise
equal on both $`M`$-pairs, and hence opposite on
$`\{s,t\}`$. Every supported $`A`$-type is thus
opposite on that pair, contradicting its equality cap.

This proves the exact conclusion: every ordinary six-shore
is $`V(R)\setminus\{w,r\}`$, and then the two cubics are
nonadjacent. The full ordinary shore in that case, six-cuts
separating the cubics, larger cuts and unbounded core order
remain. This is not a proof of the original conjecture or
a finite-order theorem.

**A nontrivial separating six-cut places the edge opposite the
distinguished cubic.** Suppose $`\delta_R(A)=\delta_R(B)=6`$,
with $`w\in A,r\in B`$, and neither shore consists of a
cubic and one ordinary neighbour. We prove that $`e`$ lies
wholly in $`B`$. This excludes the whole-edge $`w`$-side
and crossed cases, not every separating six-cut.

A one-cubic six-shore with $`k`$ ordinary vertices has
$`k`$ odd and

```math
m=\frac{7k-1}{2}.
```

The case $`k=1`$ is precisely the excluded adjacent pair.
Thus both shores have $`m\ge10`$. Each cubic has at most
one port and each ordinary vertex at most two. Deleting an
ordinary vertex with $`h\ge3`$ ports would give a cut
$`11-2h\le5`$ on a shore containing its cubic; the only
possible case is a cubic-star three-cut and the excluded
two-vertex shore. Deleting the cubic with $`h\ge2`$
ports gives an ordinary cut $`9-2h\le5`$ and the same
two-vertex exception. Within either shore, the only old cut
below five is its cubic star; the exceptional four-cut
cannot occur. An old five-cut is an ordinary singleton.

Close any pair of distinct-endpoint ports on $`B`$ and
cap its other four ports by a quartic. Its cap-free cut is
$`\delta_R(U)-2`$ when both closed ends lie in $`U`$,
unchanged otherwise. The $`r`$-star cannot decrease,
and an ordinary singleton cannot contain both ends. Thus
only the old cubic-star three-cut remains, and every other
cut has size at least four. Expanding the quartic into the
two-cubic four-pole selecting any prescribed four-port type
is admissible with three marks. Indeed, a mixed cut is
bounded by $`\delta_{\mathrm{old}}+3-2a`$, $`a\le2`$;
the old cubic star has at most one cap incidence, and every
new three-cut separates the new marks. Its measure is

```math
m(B)+8=\mu(R)+2-m(A)\lt\mu(H).
```

Therefore two missing balanced six-port types must have a
coincident closing pair. The coincident pairs form a partial
matching $`M`$. For a fixed port pair, its closing
relation is a matching on the ten types: swapping its two
opposite signs gives a unique partner. A triangle of missing
types consequently has three distinct labels. These must
be three disjoint pairs covering all six ports. Every vertex
of that triangle is opposite on all three pairs, since
balance forces the last pair once the other two are opposite.
Any further missing type retains this property by adjacency
to a triangle vertex.

Whenever balanced types are missing, some pair is therefore
opposite in every missing type. This is immediate for one
type, is their closing pair for two, and is any of the three
coincident pairs for three or more. Moreover, such a common
opposite pair can avoid any prescribed port $`p`$. For two
types, orient them to differ only on their closing pair:
their remaining four entries agree and are balanced, so
contain an opposite pair avoiding $`p`$. The one-type
case is immediate; for three or more, use a coincident pair
not containing $`p`$.

The two-disjoint-star cap is also admissible here with the
old cubic and two new cubics marked. Its mixed cut is
$`\delta_R(U)+3-2h`$, $`h\le3`$. The old cubic star
has $`h\le1`$, an ordinary five-star has $`h\le2`$,
and every other old cut has size at least six. Every
three-cut separates marks. Its measure is again $`m(B)+8`$.
Thus a missing balanced type forces the uniform type
positive; uniform absence forces all ten balanced types.

Suppose first that the uniform type is positive on $`B`$.
Choose a pair $`i,j`$ opposite in every missing type,
avoiding the $`e`$-port if $`e`$ crosses the cut.
If no type is missing, choose any pair with this avoidance.
Replace $`B`$ by a cubic $`c`$ attached at $`i,j`$
and a quintic $`q`$ at the remaining four ports, joined
by $`cq`$. Its support is exactly the uniform type and
the four balanced types with $`x_i=x_j`$, all supported
on $`B`$. Every replacement flow therefore extends
through $`B`$ and retains the rigid relation.

For a proper nonempty $`U\subset A`$, a mixed cut with
$`c`$ has size $`\delta_R(U)+3-2h`$, $`h\le2`$.
It is at least four on either an old cubic or ordinary
vertex star, and at least five otherwise. Extreme shores
give the new vertex stars. The replacement is consequently
a flowable clean two-cubic core, with an ordinary--ordinary
distinguished edge even in the crossed case: its cap end
is $`q`$, not $`c`$. Its measure is

```math
m(A)+9=\mu(R)+3-m(B)\le\mu(R)-7,
```

contradicting the global minimum. The avoiding-path witness
is automatic because the distinguished edge crosses no
three-cut.

If instead the uniform type is absent, all ten balanced
types occur on $`B`$. Replace it by two quartics joined
by an edge, with three ports each. This cap supports nine
balanced types and no uniform type, so every replacement
flow again extends through $`B`$. Its mixed cut is
$`\delta_R(U)+4-2h`$, $`h\le3`$, at least five on
an old vertex star and at least four otherwise. It has
only the $`w`$-star three-cut and is admissible by marking
$`w`$ and any other vertex.

Its rigid edge avoids $`w`$, including when one endpoint
is a new quartic. Apply the earlier generalized one-cubic
phase conversion directly, retaining both quartics. This
produces a nonflow graph admissible with three new cubic
marks, of measure

```math
\mu(R)+8-m(B)\le\mu(R)-2\lt\mu(H),
```

a contradiction. No Mader splitting is required in this
branch. Thus the whole distinguished edge lies on the
$`r`$-side of every separating six-cut whose shores are
not cubic--ordinary adjacent pairs. That opposite-side case,
the adjacent-pair shores and unbounded core order remain.

**The distinguished cubic is internal to a remaining six-shore.**
Continue with a six-cut $`(A,B)`$ separating $`w,r`$,
neither shore a cubic with one ordinary neighbour. The preceding
reduction puts whole $`e`$ in $`B`$. Suppose $`w`$ has
its one boundary port $`p`$. In every $`A`$-flow the
value on that port is the cubic phase $`b_w`$, up to its
fixed orientation.

The coincident-pair matching $`M_A`$ has size at most two,
because $`p`$ belongs to no coincident pair. The missing-type
clique argument therefore leaves at most two missing balanced
$`A`$-types. If two are missing, orient them to differ only
on their coincident closing pair $`ab`$. This pair avoids
$`p`$, and the remaining common balanced four-tuple supplies
a port $`j`$ opposite to $`p`$ in both missing types.
For one missing type choose any opposite partner; for none,
choose any $`j\ne p`$. All balanced types with
$`x_p=x_j`$ are consequently supported on $`A`$.

If the uniform type is positive on $`A`$, replace that shore
by a cubic $`c`$ at $`p,j`$ and a quintic $`d`$ at the
other four ports, joined by $`cd`$. Its full support lies
in that of $`A`$. Its cubic phase is the $`p`$-value,
so extending through $`A`$ transfers the old relation to
a fixed signed relation between $`b_c`$ and $`f(e)`$.
The distinguished edge stays ordinary--ordinary inside $`B`$.

The cap cut audit is unchanged: for proper nonempty
$`U\subset B`$, its mixed cut is
$`\delta_R(U)+3-2h`$, $`h\le2`$.
The old $`r`$-star has $`h\le1`$, an ordinary five-star
has $`h\le2`$, and every other old cut has size at least
six. Thus only the two cubic-star three-cuts remain. Marked
minimality supplies a flow, and the avoiding paths are automatic.
Its measure

```math
m(B)+9=\mu(R)+3-m(A)\le\mu(R)-7
```

contradicts the full clean-core minimum.

If the uniform type is absent, all ten balanced $`A`$-types
occur. Replace $`A`$ by two quartics joined by an edge.
Every resulting flow extends through $`A`$. Let $`g`$
be the new spoke at $`p`$, with its induced orientation.
Since the old cubic phase was that boundary value, the
replacement satisfies $`f(e)=\sigma f(g)`$ for one fixed
sign $`\sigma`$. These edges are distinct: $`e`$ is
internal to $`B`$ and $`g`$ is a cap spoke.

The mixed-cut bound $`\delta_R(U)+4-2h`$, $`h\le3`$,
again leaves only the old $`r`$-star three-cut. If $`g`$
meets $`r`$, the relation is a cubic-phase relation, and
the generalized one-cubic conversion applies. Otherwise both
$`e,g`$ avoid $`r`$, so use the edge-pair conversion
with that one old cubic retained. Both conversions permit
the two quartics to remain, use at most three marked cubics,
and give an admissible nonflow graph of measure

```math
\mu(R)+8-m(A)\le\mu(R)-2\lt\mu(H).
```

This is impossible. Neither case uses an edge-pair conversion
retaining two old cubics. Therefore every remaining separating
six-cut, apart from cubic--ordinary adjacent-pair shores,
puts whole $`e`$ on the $`r`$-side and has $`w`$
entirely internal to its shore. The $`r`$-side phase and
the case with no boundary incidence at $`w`$ remain unresolved.

### The distinguished-cubic shore has six distinct endpoints

Keep a separating six-cut $`(A,B)`$ from the preceding
subsection: $`w\in A`$, $`r,e\subseteq B`$, neither shore
is a cubic with one ordinary neighbour, and $`w`$ has no
boundary incidence. Both shores have measure at least ten.
Each ordinary vertex has at most two ports. The only old cut
below five contained in $`A`$ is the $`w`$-star, and an old
five-shore contained there is an ordinary singleton.

Suppose two ports $`i,j`$ coincide at an ordinary vertex
$`v\in A`$. Close them as a loop and delete the loop. Pair the
other four ports by two wires, choosing a pairing with no other
coincident pair. This is possible: the remaining coincident
pairs are disjoint, and at most one of the three pairings
contains any of them. Neither new wire is a loop or meets
$`w`$ or $`v`$, whose only two ports were $`i,j`$.

The resulting graph $`G`$ has cubics $`w,v`$ and all other
vertices quintic. To check its cuts, take a proper nonempty
$`D\subset A`$, with $`a`$ ports, internal cut size $`d`$
and $`j_Q`$ crossing pairing wires. Complement within $`A`$
to arrange $`a\le3`$. The new and old cut sizes are
$`d+j_Q`$ and $`d+a`$; deleting the loop changes neither.
The full list of possible new cuts of size at most three is:

- $`a=0,j_Q=0`$: only the old $`w`$-star has size three.
- $`a=1,j_Q=1`$: the old cubic star would carry a port,
  contradicting the absence of ports at $`w`$.
- $`a=2,j_Q=2`$: an old cubic star would carry two ports,
  or the old cut would be smaller than three.
- $`a=2,j_Q=0`$: $`d\le2`$ is impossible. At $`d=3`$
  the old five-shore is an ordinary singleton carrying a
  closed coincident pair. By the pairing choice this is
  exactly $`v`$, now a cubic star.
- $`a=3,j_Q=3`$: $`d=0`$ would give an old cubic star
  carrying three ports.
- $`a=3,j_Q=1`$: $`d\le2`$ would give an old cut of
  size at most five with three ports. It is neither the
  zero-port cubic star nor an ordinary singleton, and
  there is no four-cut in this shore.

The old shore cannot be the complement of a vertex star or
of the exceptional adjacent-cubic four-shore, since it omits
all of the nontrivial shore $`B`$. Thus $`G`$ is
three-edge-connected with just its two cubic-star three-cuts.
Mark $`w,v`$. The graph is admissible and

```math
\mu(G)=m(A)+2=\mu(R)-m(B)-4\lt\mu(H),
```

so marked minimality makes it flowable.

Orient the two new ordinary wires and denote their values
by $`a,b\in\mathbb F_3^*`$. Fix any realized pair
$`(a,b)`$. Every $`G`$-flow with these values lifts to an
$`A`$-flow in both ways at the deleted loop: its two boundary
values are $`(t,-t)`$ for either nonzero $`t`$. The two
resulting balanced types are distinct and have closing pair
$`i,j`$. Simplicity of $`R`$ makes their $`B`$-endpoints
distinct. The one-cubic distinct-endpoint support cap proved
above therefore makes at least one of these two types
positive on $`B`$.

Fix a compatible $`B`$-flow of that type. Every $`G`$-flow
with the specified wire values lifts and glues to this same
complement. The original relation $`b_w=\kappa f(e)`$
therefore fixes $`b_w`$ uniquely. It is a deterministic
nonzero odd function of the two wire values on their realized
support. There are only two ratios $`b/a=\pm1`$. After
normalizing $`a=1`$, equal output signs give a fixed signed
$`a`$ coordinate, and opposite signs give a fixed signed
$`b`$ coordinate. If only one ratio occurs, a suitable signed
coordinate still suffices; global flow negation gives oddness.

Consequently one new ordinary wire has a fixed signed relation
to $`b_w`$ in every nowhere-zero flow of $`G`$. It crosses
neither cubic-star three-cut, so deleting it leaves
three-edge-connectivity and supplies three avoiding paths.
This is a clean relational core in the full minimum class,
with $`\mu(G)=\mu(R)-m(B)-4\lt\mu(R)`$, a contradiction.
Parallel new wires are permitted in that class; neither is
a loop. Thus a remaining nontrivial separating six-cut has
$`w`$ wholly internal and six distinct boundary endpoints
on its side. The response on the other shore and the full
nonvanishing obligation remain unresolved.

### The opposite shore has either zero or three coincident pairs

Keep the remaining nontrivial separating six-cut $`(A,B)`$.
Thus $`w\in A`$, $`r,e\subseteq B`$, $`w`$ has no
port, all six $`A`$-endpoints are distinct, and
$`m(A),m(B)\ge10`$. Let $`M`$ be the partial matching
of coincident $`B`$-port pairs and $`J`$ the missing
balanced $`B`$-types, modulo global sign.

**A fully supported matching through a coincidence gives a
descent.** Suppose a complete pairing $`Q`$ contains
$`c\in M`$ and all four $`Q`$-compatible types occur on
$`B`$. Close $`A`$ by the three $`Q`$ wires. The graph
$`G`$ has only one cubic, $`w`$; its wires are nonloops
with ordinary endpoints. The preceding full-pairing cut audit
now has no coincident pair: for $`a\le3`$ ports the old
and new cuts are $`d+a`$ and $`d+j_Q`$. The only reduced
size-three possibility at $`a=2,j_Q=0`$ would be an old
five-star containing two distinct ends, impossible. At
$`a=3,j_Q=1`$ an old cut of size at most five would have
three ports, also impossible. The unchanged cases retain only
the zero-port $`w`$-star. Consequently $`G`$ is
three-edge-connected with only that three-cut. Marking
$`w`$ and any ordinary vertex makes it admissible, and

```math
\mu(G)=m(A)+3=\mu(R)-m(B)-3\lt\mu(H).
```

It is flowable by marked minimality.

Call the $`c`$-wire value $`t`$ and the other two values
$`a,b`$. Fix any realized $`(a,b)`$. Choose a compatible
$`B`$-flow for either nonzero $`t`$. Swapping the two
opposite boundary values at the coincident pair $`c`$
provides the other $`t`$ with every internal $`B`$ value,
including $`f(e)`$, unchanged. Thus every $`G`$-flow
with this $`(a,b)`$ glues to a complement having the same
$`e`$ value. The relation in $`R`$ fixes $`b_w`$.
The same odd two-ratio argument makes $`b_w`$ a fixed
signed coordinate of $`a,b`$. Apply the generalized
one-cubic phase conversion to that ordinary wire. It gives
an admissible nonflow graph with three cubic marks and measure

```math
\mu(G)+5=\mu(R)+2-m(B)\le\mu(R)-8\lt\mu(H),
```

a contradiction.

**The missing-type orbit is forced.** The distinct-endpoint
support cap makes every two elements of $`J`$ adjacent
with closing label in $`M`$. The earlier labelled-clique
argument says that three or more missing types lie among the
four types opposite on all three pairs of a perfect matching
$`M`$. Also, swapping the signs at a coincident pair preserves
presence or absence: it changes no internal $`B`$ value.

If $`J`$ is empty and $`M`$ is nonempty, any complete
pairing containing a member of $`M`$ contradicts the first
part. If $`J`$ has one element, every pair of $`M`$
is equal on that type; a split pair would generate another
missing type. Again any pairing containing such a pair avoids
$`J`$ and contradicts the first part.

If $`J`$ has two elements, let $`c\in M`$ be their
closing pair. Any other $`d\in M`$ is equal on both:
otherwise its swap would generate their sole partner with
closing label $`d`$ rather than $`c`$. A pairing containing
$`d`$ therefore avoids both missing types. If $`M=\{c\}`$,
orient the two missing types to differ on $`c`$. Their other
four entries agree and have two signs of each kind. Close
those four entries into the two equal-sign pairs, along with
$`c`$. This pairing also avoids both types. Both cases
contradict the first part.

For $`|J|\ge3`$, the clique argument gives three coincident
pairs and places $`J`$ among their four all-opposite types.
Swapping these pairs acts transitively on the four types,
so all four are missing. Therefore either $`M`$ is empty,
or it has three pairs and exactly these four balanced types
are missing. In the latter case the other six balanced types
occur, and the two-star support cap makes the uniform type
positive. This does not yet specify the marked-edge response.

**The marked edge avoids those three vertices.** In the second
case write the coincident vertices as $`v_1,v_2,v_3`$.
Suppose $`e`$ meets $`v_1`$. Close its two ports as a
loop and delete the loop; cross-close the other four ports
as two wires $`g,h`$ from $`v_2`$ to $`v_3`$. The
one-loop cut audit gives a graph with exactly the cubic-star
three-cuts at $`r,v_1`$ and quintic vertices elsewhere.
Here $`r`$ has no port because the three ordinary pairs
use all six. Marked minimality makes this graph flowable.
Both new wires are ordinary nonloops, and its measure is

```math
m(B)+2=\mu(R)-m(A)-4\lt\mu(R).
```

Orient the wires consistently. Opposite values would lift to
a missing all-opposite type, so every flow has
$`f(g)=f(h)=a`$. The two loop lifts are the two positive
types with the $`v_1`$ pair split. Since $`A`$ has
six distinct endpoints, it misses at most one balanced type;
at least one lift has an $`A`$ extension. Fix that extension.
Gluing every flow with this $`a`$ fixes $`f(e)`$ by
the relation in $`R`$. Global negation therefore gives
$`f(e)=\sigma f(g)`$ for a fixed sign. As $`e`$ is
now incident to cubic $`v_1`$, this is a cubic-phase/
ordinary-edge relation. The wire $`g`$ avoids both
three-cuts and has the avoiding-path witness. The graph is a
smaller clean relational core, even though $`g,h`$ are
parallel. This contradiction excludes $`e`$ at every
$`v_i`$.

### Distinct opposite endpoints force full balanced support

Suppose instead that $`M`$ is empty. Then $`B`$ misses
at most one balanced type. We prove that $`A`$ misses
none. Otherwise let $`j_0`$ be its sole missing type.
Choose its sign representative $`x_0`$ with plus ports
$`I=\{1,2,3\}`$ and minus ports $`I'=\{1',2',3'\}`$.
Every other type has a unique representative $`y_{ij}`$
obtained by swapping the signs at $`i,j'`$. These form a
$`3\times3`$ grid.

Each common type has a unique representative with $`b_w=1`$:
a fixed compatible $`B`$-flow fixes the cubic phase through
the original relation. Write this representative as
$`s_{ij}y_{ij}`$, $`s_{ij}\in\{1,-1\}`$. At most one
grid cell is undefined, namely a different type missing on
$`B`$. No phase is assigned to such a cell.

A pairing between $`I`$ and $`I'`$ is a perfect matching
of $`K_{3,3}`$. Its four compatible types are $`j_0`$
and the three cells in that matching. If those cells are
common, their three signs $`s_{ij}`$ must agree. Indeed,
close $`A`$ by this pairing. The resulting one-cubic graph
has only the $`w`$-star three-cut. Its supported types are
exactly those three cells. At the $`I`$-ends of the wires,
the canonical row for each cell is negative on its own
matching edge and positive on the other two. If one row sign
differs, its own wire coordinate is constant on all three
normalized rows. Global negation treats two negative row signs.
This produces the forbidden one-cubic phase/wire relation
and its five-unit conversion.

The matching triples connect all nine cells. If one cell is
undefined, relabel it $`(1,1)`$. The four matchings avoiding
it are

```math
(12,21,33),\quad(12,23,31),\quad
(13,21,32),\quad(13,22,31).
```

Their union is the other eight cells and their intersection
graph is connected. Hence every defined $`s_{ij}`$ has
one common sign. With no undefined cell, use all six matchings.

Choose a $`2\times2`$ rectangle of common cells, avoiding
the undefined cell if present. Pair its two $`I`$ ports
together, its two $`I'`$ ports together, and the remaining
$`I,I'`$ ports together. Its four compatible types are
exactly the rectangle. Their normalized rows have a fixed
sign at the untouched $`I`$ port. The corresponding closure
again gives the forbidden one-cubic phase/wire relation.
Thus $`A`$ supports all ten balanced types when $`M`$
is empty. This does not force full $`B`$ support or a
unique $`A`$ phase on a type missing from $`B`$.

### Zero and partially charged sections have phase freedom

Keep a remaining nontrivial separating six-cut $`(A,B)`$,
with $`w\in A`$, $`r,e\subseteq B`$, no boundary port
at $`w`$, and six distinct $`A`$-endpoints
$`v_1,\ldots,v_6`$. Delete the six ports and write
$`A_0`$ for the internal graph. Its six terminals are
quartic, $`w`$ is cubic, and every other vertex is
quintic. Its measure is $`m(A)`$, where
$`\mu(R)=m(A)+m(B)+6`$ and $`m(B)\ge10`$.
A terminal charge below means an outward boundary value;
unmentioned terminals have charge zero.

**The zero section and a local incidence statement.** The only
cut of $`A_0`$ of size at most three is the $`w`$-star.
To see this, take an internal cut of size $`t\le3`$ and
let $`D`$ be its side without $`w`$, containing $`s`$
ports. Its two old $`R`$-cut sizes are $`t+s`$ and
$`t+6-s`$. The ordinary shore $`D`$ has neither a cut
of size at most four nor a proper ordinary six-cut. A five-cut
would make it a singleton with at most one port, impossible
when $`t\le3`$. Thus $`t+s\ge7`$. If $`t\le2`$,
the other old cut has size at most three; its only possible
form would be the zero-port $`w`$-star, requiring
$`s=6,t=3`$. If $`t=3`$, then $`s\ge4`$: the
cases $`s=4,5`$ give an old five-cut containing $`w`$
or a forbidden four-cut, while $`s=6`$ gives exactly
its star. No complementary old vertex star is contained in
$`A`$, since it omits the whole nontrivial shore $`B`$.

Marking $`w`$ and another vertex makes $`A_0`$
admissible. Marked minimality gives a nowhere-zero flow,
and negation gives both cubic phases in the zero section.

There is also local phase freedom at any terminal $`v`$
not adjacent to $`w`$; at least three terminals qualify.
Completely split its degree four by Mader's theorem, retaining
local connectivity at least four between noncubic survivors
and at least three between all survivors. After the first split,
its degree-two intermediate vertex has no incident bridge:
such a bridge would separate surviving vertices, or require a
degree-one shore consisting only of that vertex. Smooth it.

No replacement loop occurs. A loop at a surviving quartic or
quintic would lower its cut degree to at most two or three,
contrary to its local connectivity at least four to another
noncubic survivor. A loop at $`w`$ contradicts its retained
connectivity three. The two new wires $`g,h`$ are therefore
nonloops with ordinary endpoints. The result $`G`$ has
only the $`w`$-star three-cut: any other three-cut would
separate noncubic vertices. It is admissible and flowable,
with measure $`m(A)-3`$.

After normalizing $`b_w=1`$, at least three of the four
ordered signs $`(f(g),f(h))`$ occur. Otherwise one coordinate
is fixed, or the two occurring sign pairs are antipodal and
$`f(g)=\pm f(h)`$ is universal. The first gives the
one-cubic phase conversion, and the second gives the edge-pair
conversion retaining one old cubic. Both permit the remaining
quartics and cost five, contradicting marked minimality at
measure $`m(A)+2\lt\mu(H)`$.

Three sign pairs contain an antipodal pair. Negate one of the
corresponding flows and lift both through the split. The two
zero-boundary flows of $`A_0`$ then have opposite $`w`$
phases and identical values on all four incidences of $`v`$.
This does not assert a switch valid in every charged section.

**Every two-charge section has both phases.** Add a wire
$`z`$ between any two distinct terminals. The resulting
graph has only the old $`w`$-star three-cut and degree
four or five elsewhere; its measure is $`m(A)+1`$.
It is flowable by marked minimality. Its two nonzero wire
values give the two opposite charges at those terminals.
For each wire value both cubic phases occur. Otherwise global
negation gives a universal $`b_w=\pm f(z)`$, and the
one-cubic phase conversion contradicts minimality at measure
$`m(A)+6`$. An old parallel edge causes no difficulty.
Deleting $`z`$ proves the claim with the other four
terminal charges zero.

**Four charged terminals have at least two flexible types.**
Choose four terminals. All three balanced nonzero four-port
types occur, with the other two charges zero. For a prescribed
type, attach its two-cubic four-pole and mark its two cubics
along with $`w`$. For a mixed cut containing one new
cubic, let $`k`$ count all four cap ports entering an old
shore $`U`$, and $`h`$ those entering from that cubic.
The exact cut size is

```math
\delta_{A_0}(U)+k+3-2h,\qquad k\ge h,\quad h\le2.
```

For proper nonempty $`U`$ it is at least
$`3+3-h\ge4`$. The extreme old shores give the two new
cubic stars. A shore with no mark has old cut size at least
four, as does the complement of a shore with all marks.
Hence the cap is bridgeless and every three-cut separates
marks. Its measure is $`m(A)+7`$, so it is flowable.

For any pairing of these four terminals, instead add its two
ordinary wires $`z_1,z_2`$. This graph again has only the
$`w`$-star three-cut. The same two conversions force at
least three normalized sign pairs
$`(f(z_1),f(z_2))`$. An antipodal pair, followed by
negating one flow, gives a compatible four-port type with
both cubic phases. Each pairing supports two of the three
types, and any two types occur together for one pairing.
Thus at most one type lacks phase freedom. This holds for
every chosen set of four terminals, without asserting a
common exceptional type across those choices.

All cap and conversion budgets above are bounded by

```math
m(A)+7=\mu(R)+1-m(B)
\le\mu(R)-9\le\mu(H)-22.
```

The six-nonzero-charge coupling remains unproved. In particular,
these arguments do not hold a charged wire fixed while also
fixing all four incidences at another terminal; that would
require a three-wire phase assertion beyond the two-ratio
argument used here.

### Three coincident pairs force a cyclic charge response

Consider the remaining three-pair case on $`B`$. Its cubic is
$`r`$, and its coincident port pairs lie at ordinary vertices
$`v_1,v_2,v_3`$. The distinguished edge $`e`$ avoids these
four vertices. The other shore $`A`$ has six distinct endpoints,
with $`w`$ wholly internal, and $`m(A),m(B)\ge10`$.
Exactly the four balanced types opposite on all three pairs
are missing on $`B`$; its other six balanced types and uniform
type occur.

Delete the six ports to obtain the internal graph $`F`$.
Its cubics are $`r,v_1,v_2,v_3`$ and its other vertices
are quintic. Write $`q_i`$ for the outward terminal charge
at $`v_i`$, so its internal divergence is $`-q_i`$.
All eight nonzero zero-sum charge triples occur. The zero
triple is impossible: it would permit opposite values at all
three port pairs, a missing balanced type.

For a pair-charge triple, the zero-charge pair can take either
opposite assignment without changing any internal value.
The resulting two balanced types cannot both be absent on
$`A`$, whose endpoints are distinct. Fix one compatible
$`A`$-flow. The relation in $`R`$ then fixes $`f(e)`$
for every $`F`$ extension of that charge. Global negation
makes this response odd. Set

```math
d_1=(1,-1,0),\qquad d_2=(0,1,-1),\qquad d_3=(-1,0,1),
\qquad \rho_i=f(e)\text{ on charge }d_i.
```

Each $`\rho_i`$ is $`\pm1`$. No determinacy on uniform
charges is assumed.

**The triangle response is cyclic.** The graph $`F`$ is
three-edge-connected with only its four cubic-star three-cuts.
Indeed, for an internal cut of size $`t\le3`$, choose its
shore $`D`$ omitting $`r`$. Its port count
$`s\in\{0,2,4,6\}`$ gives old cut sizes $`t+s`$ and
$`t+6-s`$ in $`R`$. For $`s=0`$ the ordinary old
cut is too small. For $`s=2`$ only $`t=3`$ and an
ordinary five-star are possible, isolating one $`v_i`$.
For $`s=4`$, the cases $`t\le1`$ would require an
impossible ordinary cut of size at most four or a singleton
with four ports; $`t=2`$ gives a forbidden proper ordinary
six-shore; and $`t=3`$ gives an old five-cut on the other
shore containing $`r`$, impossible. For $`s=6`$ the
other old cut must be the $`r`$-star and $`t=3`$.
Complementary old vertex stars cannot be contained in $`B`$,
which omits the nontrivial shore $`A`$.

Add a cyclically oriented triangle on $`v_1,v_2,v_3`$,
with values $`a_1`$ on $`v_1v_2`$, $`a_2`$ on
$`v_2v_3`$, and $`a_3`$ on $`v_3v_1`$. The resulting
$`K`$ has only cubic $`r`$, quintics elsewhere, and only
the $`r`$-star three-cut. Its induced charges are

```math
q=(a_1-a_3,\ a_2-a_1,\ a_3-a_2).
```

All three triangle values cannot be equal, since $`q=0`$
is impossible. If $`a_i`$ is the minority value $`-t`$
and the other two equal $`t`$, then $`q=t d_i`$ and
$`f(e)=\rho_i t`$. If the three $`\rho_i`$ are not
equal, let $`k`$ be the exceptional index and $`\sigma`$
their common value at the other two indices. Then every
nowhere-zero $`K`$-flow satisfies $`f(e)=\sigma a_k`$.
These are distinct edges avoiding the sole cubic $`r`$.
The one-old-cubic edge-pair conversion gives an admissible
nonflow graph with three marks and measure

```math
\mu(K)+5=m(B)+8=\mu(R)+2-m(A)
\le\mu(R)-8\lt\mu(H),
```

a contradiction. The new triangle may have parallel old
mates, but has no loops and the same cut argument applies.
Thus $`\rho_1=\rho_2=\rho_3=\sigma`$. In particular,
every nowhere-zero $`K`$-flow satisfies

```math
f(e)=\sigma(a_1+a_2+a_3).
```

This relation is only asserted on nowhere-zero flows, not
on the ordinary flow space or on a contraction. Equivalently,
on the six pair-charge vectors the response is
$`L(q)=\sigma(q_2-q_1)`$, since $`L(d_i)=\sigma`$.
Although $`L`$ vanishes on the uniform charge line, it
does not describe the marked-edge response there.

**Every uniform charge has both marked-edge values.** Delete
the new edge $`a_1`$ from $`K`$. A cut crossing it
crosses exactly two triangle edges, so its size in $`K`$
is at least $`3+2=5`$. The deletion remains
three-edge-connected with only the $`r`$-star three-cut;
$`v_1,v_2`$ are now quartic. Put $`b=a_2,c=a_3`$.
If $`b=c=t`$, the charge is $`-t d_1`$ and
$`f(e)=-\sigma t`$. If $`b=-c=t`$, the charge is
$`(t,t,t)`$, which occurs for both signs $`t`$.

Suppose one uniform charge allowed only one value of $`e`$.
Global negation makes the response either
$`f(e)=-\sigma t`$ for both signs $`t`$, or
$`f(e)=\sigma t`$ for both. The first alternative gives
$`e=-\sigma b`$ on every flow of this path cap; the
second gives $`e=-\sigma c`$. The generalized edge-pair
conversion retains both quartics and the sole old cubic,
giving three marks and measure $`m(B)+7\lt\mu(H)`$,
again a contradiction. Both marked-edge values therefore
occur on each uniform charge.

For charge $`(t,t,t)`$, the original $`B`$ port values
are all $`-t`$. A fixed compatible uniform $`A`$-flow
would glue to the two opposite marked-edge values, violating
$`b_w=\kappa f(e)`$ in $`R`$. Thus the uniform type
is absent on $`A`$. Its previously proved two-star support
cap consequently supplies all ten balanced types.

The three-pair case remains possible: it now has a cyclic
pair-charge response, both marked-edge signs on uniform
charges, and full balanced support but no uniform section
on $`A`$. No numerical enumeration is used.

### A fixed star-cap phase reduces to a nonadjacent two-cubic core

Keep the three-pair graph $`F`$ from the preceding subsection.
Add a new cubic vertex $`t`$ with edges $`tv_1,tv_2,tv_3`$,
obtaining $`J`$. Its nowhere-zero flows are the nonzero uniform
charge fibres of $`F`$ with the corresponding star values, so
they exist. Suppose, conditionally, that all these flows satisfy
$`b_r=\tau b_t`$ for a fixed $`\tau\in\mathbb F_3^*`$.
Then there is a smaller flowable graph $`P`$ with two
nonadjacent cubics, quintics elsewhere, only its cubic-star
three-cuts, no four-cuts, and a universal fixed phase ratio
between its cubics. Its measure satisfies

```math
\mu(P)\le m(B)-5=\mu(R)-m(A)-11\le\mu(H)-34.
```

This phase--phase relation is not yet an ordinary-edge/phase
relation and is not excluded by the minimum class used above.

**The star cap has no other four-cut.** For a shore $`D`$
omitting $`t`$, let $`k=|D\cap\{v_1,v_2,v_3\}|`$.
Its cut in $`J`$ has size $`|\delta_F(D)|+k`$.
For proper nonempty $`D\subset V(F)`$, the first term is
at least three. Thus a three-cut must be the $`r`$-star;
the extreme $`D=V(F)`$ gives the $`t`$-star.
A four-cut with $`k\ge2`$ is impossible, and $`k=1`$
forces an old $`v_i`$-star. With $`k=0`$ it would be an
old $`R`$ four-cut contained in $`B`$, neither the possible
$`\{w,r\}`$ shore nor its complement. Complementary old
cubic stars have $`k=2`$ or three and give no further case.
Consequently the only four-cuts of $`J`$ are the three
quartic stars.

**Complete all three splittings together.** Add two temporary
parallel $`rt`$ edges to form $`Q`$, and let
$`V_0=V(Q)\setminus\{v_1,v_2,v_3\}`$. Every two distinct
vertices of $`V_0`$ have local edge connectivity at least
five in $`Q`$. A former cubic-star three-cut gains the two
temporary edges; a quartic-star four-cut separates no two
vertices of $`V_0`$; all other cuts already have size at
least five. The whole graph is four-edge-connected.

Apply complete Mader splitting successively at the three
quartics, preserving every local connectivity between vertices
other than the current split vertex. At an intermediate
degree-two stage, an incident bridge would separate two
remaining vertices, contrary to their retained connectivity,
or isolate a degree-two vertex by one edge. Thus completion
is permitted. A loop at a surviving quartic would lower its
cut degree to at most two, contradicting retained connectivity
at least four. A loop at a vertex of $`V_0`$ would lower
its cut degree to at most three, contradicting retained
connectivity at least five. There are at least four vertices
in $`V_0`$: $`r,t`$ and the two ordinary endpoints of
the untouched edge $`e`$.

The result $`Q'`$ is loopless, quintic and five-edge-connected.
Both temporary edges remain identifiable. No additional $`rt`$
edge can have been created: three parallel copies would give
$`|\delta_{Q'}(\{r,t\})|\le4`$, a proper cut because
the endpoints of $`e`$ survive. Delete exactly the two
temporary edges. The result $`S`$ has nonadjacent cubics
$`r,t`$, quintics elsewhere, and is three-edge-connected.
Every three-cut separates its cubics, and every ordinary
shore has cut at least five, unchanged from $`Q'`$.
It is admissible with these two marks, and

```math
\mu(S)=\mu(J)-9=m(B)-5\le\mu(H)-34.
```

Marked minimality gives a flow. Every nowhere-zero $`S`$-flow
lifts to a nowhere-zero $`J`$-flow: give the unchanged
temporary edges value zero in $`Q'`$, lift through the
splittings, then delete those zero edges. Every original
$`J`$ edge stays nonzero. Thus the universal cubic phase
relation survives.

**Three-cut localization preserves nonadjacency.** A nontrivial
three-cut of $`S`$ has one cubic on each shore. Neither
cubic is incident to it: if its incidence count were
$`h\ge1`$, deleting it from its shore would leave an
ordinary cut of size $`3+3-2h\le4`$. Cap both shores
by new cubic vertices. Each cap is three-edge-connected,
every three-cut separates its old and new cubics, and every
ordinary shore still has cut at least five by pulling it
back to $`S`$. Its two cubics are nonadjacent.

Both caps are admissible, strictly smaller and flowable.
Indeed, retaining $`X`$ and discarding $`Y`$ gives
$`\mu(X\text{-cap})=m(X)+4`$ whereas
$`\mu(S)=m(X)+m(Y)+3`$, with $`m(Y)>1`$.
Fix a flow on one cap. Its boundary triple is uniform;
scaling to match any flow on the other cap and gluing shows
that the other's old cubic phase is a fixed signed multiple
of its new cap phase. This works for either retained shore.
Iteration yields a graph $`P`$ with only its two
cubic-star three-cuts, preserving nonadjacency, the ordinary
cut bound, the phase relation and the stated measure bound.

**A four-cut would give an ordinary-edge relation.** Any
four-cut of $`P`$ separates its cubics, because ordinary
shores have cut at least five. Cap each shore by one
quartic vertex. Each cap graph has only its old cubic-star
three-cut. The old cubic has at most one boundary incidence:
two or more would leave an ordinary cut of size
$`4+3-2h\le3`$ after its deletion.

Every balanced four-port type extends on each shore. Expand
its quartic cap into two adjacent cubics to force that type.
There are three marks in total. A mixed cut containing one
new cubic has size $`|\delta_{\mathrm{cap}}(U)|+3-2a`$,
where $`a\le2`$ counts that cubic's ports into $`U`$.
An old cubic-star has $`a\le1`$ and gives at least four;
every other proper old cut has size at least four and
gives at least three. The extreme shores give the new
cubic stars. Cuts omitting all marks, and their complements,
have size at least four. This is an admissible graph of
measure $`m(X)+7\le\mu(P)+2\lt\mu(H)`$.

Independent shore choices now force each old cubic phase
to be a unique odd function of the common four-port tuple.
On $`(++--),(+-+-),(+--+)`$, the eight sign triples are
precisely the four coordinates and their negatives. The
fixed global phase ratio forces the same coordinate index
on both shores. If that port met the old cubic on both
sides, it would be an edge between the two cubics, contrary
to nonadjacency. On at least one side the selected cap
edge has two noncubic endpoints and its value is universally
proportional to the sole old cubic phase. The generalized
one-cubic conversion, retaining the quartic, gives an
admissible nonflow graph with three marks and measure

```math
m(X)+10=\mu(P)+6-m(Y)\le\mu(P)+5\lt\mu(H).
```

This contradiction excludes every four-cut of $`P`$.
The cleanup does not exclude the final phase--phase core:
a phase switch or a valid conversion to an ordinary-edge
relation is still required. No finite diagnostic is used.

### A least phase--phase core has no nontrivial five-cut

**Two different minimum classes.**

Keep the original marked counterexample $`H`$ and the least ordinary-edge core
$`R`$ defined earlier in this note. Its minimum is over all loopless, flowable,
three-edge-connected graphs with two cubics, quintics elsewhere, only the
two cubic-star three-cuts, and a universal cubic-phase/ordinary-edge
relation, subject to $`\mu\le\mu(H)-13`$. The distinguished edge and cubic may
be reselected. No absence of four- or five-cuts is required of a candidate
returned to this original minimum class.

Under the conditional fixed star-cap phase hypothesis, the preceding
reviewed cleanup supplies a graph in the following different class:

* two nonadjacent cubics $`r,t`$ and quintics elsewhere;
* loopless, flowable and three-edge-connected;
* only the two cubic-star three-cuts, and no four-cuts;
* $`b_r=\tau b_t`$ in every nowhere-zero $`\mathbb F_3`$-flow, for a fixed $`\tau`$ in $`\mathbb F_3^*`$.

Fix the upper bound $`C=m(B_0)-5`$ supplied by that construction, so

```math
C\le\mu(R)-21\le\mu(H)-34,
```

where $`B_0`$ is its original three-pair shore and $`m(X)=|X|+|E(X)|`$.
Choose $`P`$ of least measure among all graphs in this phase--phase class
with $`\mu(P)\le C`$. Either cubic may be relabelled and either sign is allowed.
The class is nonempty by the saved cleanup. Below, a smaller graph in
this class contradicts minimality of $`P`$; a smaller ordinary-edge/phase
core instead contradicts the earlier minimum $`R`$. These are separate uses
of minimality.

We use two reviewed cleanup facts. First, a graph with two nonadjacent
cubics, quintics elsewhere, every three-cut separating the cubics, all
ordinary shores of cut at least five, and a universal phase ratio can be
localized along three-cuts; its resulting four-cuts are excluded by the
saved one-cubic conversion. This returns a graph in the phase--phase
class without increasing measure. The conversion costs at most five,
within the present $`H`$ budget. Second, if a two-cubic graph is
three-edge-connected, every three-cut separates its cubics, and an
ordinary edge $`g`$ avoids every three-cut and satisfies a universal
cubic-phase/$`g`$ relation, then the earlier edge-retaining three-cut
localization returns an ordinary-edge core of no larger measure.
Its cubics need not remain nonadjacent. Both facts are proved in the
saved note; no general phase-to-edge conversion is assumed here.

Then $`P`$ is simple and every cut of size at most five is a
vertex star: size three at a cubic or size five at an ordinary
vertex. The proof first gives full support and a constant normalized
phase on any proposed separating five-shore, then uses the majority
extractor to remove that shore. The phase--phase core itself remains
unexcluded.

**$`P`$ is simple.**

Two parallel edges between a cubic and a quintic would give a four-cut
on their two vertices; three or more give a cut of size at most two.
Parallel cubic--cubic edges are excluded by nonadjacency. At ordinary
vertices multiplicity at least three gives a cut of size at most four.
Thus the only possible multiplicity is an ordinary double $`uv`$.

Add two temporary $`rt`$ edges to $`P`$, making a quintic five-edge-connected
graph $`Q`$. Delete both $`uv`$ edges and identify $`u,v`$ into a degree-six vertex.
Every cut of the identified graph pulls back to a cut of $`Q`$ with $`u,v`$
together, so its local connectivities between surviving vertices are
at least five. Completely split the degree-six vertex by Mader splitting,
preserving these connectivities. Intermediate even-degree stages have
no incident bridge: such a bridge would separate surviving vertices,
or isolate a positive even-degree vertex by one edge. A loop at a
surviving degree-five vertex would reduce its cut degree below five.

There are at least two ordinary survivors. Indeed each original cubic
has three distinct ordinary neighbours, the number of ordinary vertices
is even, and consequently $`P`$ has at least four ordinary vertices before
$`u,v`$ are removed. The resulting graph $`Q'`$ is loopless, quintic and
five-edge-connected. It has no new $`rt`$ edge: together with the two
temporary copies, a third would make the proper cut $`\{r,t\}`$ have size
at most four.

Delete just the two temporary edges. The graph $`S`$ has nonadjacent cubics
$`r,t`$, quintics elsewhere, is three-edge-connected, and every three-cut
separates $`r,t`$. Every ordinary shore has cut at least five. Also

```math
\mu(S)=\mu(P)-7.
```

Here removing $`u,v`$ removes eight incident edges and two vertices, and
the full split adds three edges. The marked minimum of $`H`$ makes $`S`$
flowable. Every $`S`$-flow lifts to a $`P`$-flow: first give the temporary
edges value zero and lift through the splittings, then split the merged
vertex back into $`u,v`$. Their opposite split charges can always be
cancelled by the two deleted $`uv`$ edges, because every element of $`\mathbb F_3`$ is
a sum of two nonzero elements. Delete the unchanged temporary zero
edges. All original $`P`$ edges are nonzero and the cubic phases are
unchanged, so $`S`$ retains the universal phase ratio.

Apply the reviewed phase--phase cleanup. It produces a graph in the
minimum class with measure at most $`\mu(P)-7`$, a contradiction. Thus $`P`$
is simple. In particular, this argument did not require the two deleted
parallel values to agree in every flow.

**Every ordinary five-shore is a singleton.**

Let $`B`$ contain neither cubic and have boundary five, and put $`A=V(P)\setminus B`$.
The graph obtained by capping $`B`$ with a quintic vertex is five-edge-
connected: all its proper cuts pull back to $`P`$-cuts with no cubic on
the $`B`$ side, and $`P`$ has only cubic-star three-cuts and no four-cuts.

It has full nonzero balanced five-port support. For any selected
minority port, replace its cap by a path of three cubics, putting that
port at the middle vertex. The two end vertices receive the other four
ports. The cubic conservation equations give exactly that minority
type. For a mixed cut, complement so that at most one new cubic is
on the selected shore. If its old part $`U`$ is proper and nonempty, the
cut size is $`|\delta_{\mathrm{cap}}(U)|+3-2a`$, with $`a\le2`$, hence at least four.
Extreme old shores give the new cubic stars or cuts of size at least
four. Thus this graph is admissible with its three new cubics marked.
Its measure is

```math
m(B)+10=\mu(P)+5-m(A)\le\mu(P)+3\lt\mu(H).
```

Marked minimality supplies the required flow, for every minority port.

Now replace $`B`$ in $`P`$ by its quintic cap. The resulting graph has the
same two nonadjacent cubics, only their star three-cuts, and no
four-cuts. Every one of its flows extends through $`B`$ by full support,
so the phase relation survives. It is flowable, for example by
restricting a $`P`$-flow. Its measure is

```math
m(A)+6=\mu(P)+1-m(B).
```

If $`B`$ is not a singleton this is strictly smaller than $`\mu(P)`$, contrary
to the phase minimum. Hence every ordinary five-shore is a singleton.
Every nontrivial five-cut therefore separates $`r`$ and $`t`$.

**Each separating five-shore supports at least four types.**

Let a nontrivial five-cut have shores $`A,B`$, with $`r`$ in $`A`$ and $`t`$ in $`B`$.
Each cubic has at most one boundary incidence: deleting it otherwise
leaves a nonempty ordinary shore of cut $`5+3-2h\le4`$. Each ordinary
vertex has at most two incidences, since deleting a vertex with $`h\ge3`$
leaves a nonempty shore of cut $`5+5-2h\le4`$, an even cut. These cases
contradict three-edge-connectivity and the absence of four-cuts.

A one-cubic five-shore with $`k`$ ordinary vertices has $`k`$ even, $`k\ge2`$,
and $`m=7k/2\ge7`$. Thus both $`m(A),m(B)\ge7`$. Its quintic cap has only
its old cubic-star three-cut and no four-cut.

Fix any two minority positions on $`A`$'s five ports. Replace the cap by
a triangle with two cubics, each receiving one of these selected ports,
and one quintic receiving the other three. Its support consists exactly
of those two minority types. It has three marked cubics including $`r`$.
For a mixed cut, complement to at most one new vertex. A new cubic
has at most one port, so $`|\delta_{\mathrm{cap}}(U)|+3-2a\ge4`$. For the new quintic,
the expression is $`|\delta_{\mathrm{cap}}(U)|+5-2a`$ with $`a\le3`$. A nonstar old cut is
at least five, giving at least four; the old cubic star has $`a\le1`$,
giving at least six. Extreme old shores yield just the cubic stars
and cuts of size at least four. This is an admissible graph with

```math
\mu=m(A)+11\le\mu(P)-1\lt\mu(H).
```

Consequently $`A`$ supports at least one of every pair of minority types,
so it misses at most one. The same holds on $`B`$.

For later use, orient all five boundary ports outward from $`A`$ and let
$`a`$ be their majority value. The type indexed by $`j`$ has value $`-a`$ at $`j`$
and $`a`$ at the other four positions. Global negation changes $`a`$ but not
$`j`$. Closing ports $`i,j`$ by an oriented wire $`g`$ from $`i`$'s endpoint to $`j`$'s
endpoint, and attaching the other three ports to a new cubic $`c`$,
supports exactly types $`i`$ and $`j`$. At both, $`b_c=-a`$; at type $`i`$, $`f(g)=-a`$,
and at type $`j`$, $`f(g)=a`$.

**No five-port type can be missing.**

First suppose $`A`$ misses a type $`p`$ whose endpoint is ordinary. Choose a
supported ordinary port $`j`$ different from $`p`$; such a $`j`$ exists since at
most one port meets $`r`$ and at least four types are supported. Form the
wire-and-cubic closure just described. Only type $`j`$ occurs. If the
wire were a loop, its freely variable nonzero value would switch the
two opposite $`p,j`$ values while leaving all internal $`A`$ values and the
other three ports unchanged. This would realize the missing type $`p`$.
Thus $`g`$ has distinct ordinary endpoints. The graph $`S`$ is flowable from
the supported type $`j`$, and all its flows satisfy $`b_c=-f(g)`$.

For any shore $`U`$ contained in $`A`$, its new cut is exactly

```math
|\delta_S(U)|=|\delta_P(U)|
-2\,1[\text{both selected endpoints lie in }U].
```

All cuts may be represented this way by omitting the new cubic $`c`$.
The old $`r`$-star does not decrease. No old four-cut exists. A new
three-cut must come from an old five-cut containing both distinct
ordinary endpoints. If its shore omitted $`r`$, ordinary-five-shore
pruning would make it a singleton, which is impossible. Hence every
three-cut separates $`r,c`$. There are no one- or two-cuts, and $`g`$ crosses
no three-cut: a cut crossing $`g`$ is unchanged and could only be the old
$`r`$-star. Therefore $`S`$-$`g`$ is three-edge-connected and provides three
$`r`$-to-$`c`$ paths avoiding $`g`$. The edge-retaining localization gives a
clean ordinary-edge core of measure at most

```math
\mu(S)=m(A)+5=\mu(P)-m(B)\lt\mu(R),
```

within the original $`\mu(H)-13`$ budget. This contradicts the original core
minimum $`R`$, not the phase minimum $`P`$.

It remains to exclude a missing type at the sole cubic port $`p`$. Choose
any supported ordinary $`j`$ and use the same closure, orienting $`g`$ from
$`r`$ to the endpoint of $`j`$. Its only type is $`j`$, so $`b_r=a`$ and $`b_c=-a`$.
The wire is not a loop and $`r,c`$ are nonadjacent: the sole boundary
incidence at $`r`$ is consumed by $`g`$. The same cut formula shows that $`S`$
is three-edge-connected and every three-cut separates $`r,c`$. Every
ordinary shore of $`S`$ omits $`r`$, so it cannot contain both selected wire
endpoints; its cut is unchanged from $`P`$ and is at least five. Thus
the phase--phase cleanup applies and yields a smaller graph in the
phase minimum class, at measure at most $`m(A)+5\lt\mu(P)`$. This is again
a contradiction. Both shores consequently support all five types.

**No cubic incidence, and a constant normalized phase response.**

Full support on both shores and their independent choices force the
old cubic phase on either shore to be a unique odd function of its
five-port boundary tuple. Indeed, fix any extension on the opposite
shore and apply the universal relation in $`P`$ to every extension on
the chosen shore. Define $`s_A(j)`$ in $`\{1,-1\}`$ by $`b_r=s_A(j)a`$, with $`a`$
the majority outward from $`A`$. Similarly define $`s_B(j)`$ using the majority $`-a`$ outward from $`B`$. Then

```math
s_A(j)=-\tau s_B(j)\qquad\text{for all five }j.
```

Suppose first that $`A`$ has no cubic port. If its function $`s_A`$ were
nonconstant, choose $`i,j`$ with opposite signs. Their ordinary endpoints
must be distinct: if they coincided, interchanging their opposite
values at that vertex would realize the other type with the same
majority and the same internal flow, contradicting the two different
phase signs. Form the wire-and-cubic closure on $`i,j`$. The displayed
wire signs show that every one of its flows obeys

```math
b_r=s_A(j)f(g).
```

The same cut proof as in the missing-type argument gives only mark-separating
three-cuts, with $`g`$ outside all of them. Localizing returns an
ordinary-edge core smaller than $`R`$, a contradiction. Therefore the
normalized phase function of every zero-cubic-port shore is constant.

If $`A`$ has a cubic port $`p`$, its phase function is exactly the coordinate
function $`s_A(p)=-1`$ and $`s_A(j)=1`$ for $`j`$ different from $`p`$. It cannot be
proportional to the constant function on a zero-port opposite shore.
If both shores have cubic ports $`p,q`$, then $`p`$ and $`q`$ are distinct:
otherwise the corresponding boundary edge would join $`r`$ to $`t`$. Their
two coordinate functions are not proportional on all five types.
This also contradicts the displayed universal proportionality.

Thus no edge of any nontrivial five-cut is incident with either cubic.
Both shores have a constant normalized phase response, as claimed.

**Any chosen pair at an ordinary vertex can be equal.**

Let $`v`$ be an ordinary vertex of the pruned simple $`P`$. Replace it by
adjacent vertices $`c,d`$, assigning any chosen two of its old legs to
the cubic $`c`$ and the other three to the quartic $`d`$. Mark $`r,t,c`$.
The new graph has measure $`\mu(P)+2\lt\mu(H)`$.

For a cut containing exactly one new vertex, let $`U`$ be its old
vertices, a proper nonempty subset of $`V(P)\setminus\{v\}`$. On the $`c`$
side its size is $`|\delta_P(U)|+3-2a`$, where $`a\le2`$. If $`U=\{r\}`$ or $`\{t\}`$,
simplicity gives $`a\le1`$ and the cut is at least four. Every other
old cut has size at least five, again giving at least four.
On the $`d`$ side it is $`|\delta_P(U)|+4-2a`$ with $`a\le3`$. The old cubic
stars give at least five. The only remaining way to obtain a
three-cut is $`|\delta_P(U)|=5`$ and $`a=3`$. $`U`$ cannot be an ordinary
singleton by simplicity. If it contained no old cubic, or both,
ordinary-five-shore pruning would make $`U`$ or its complement a
singleton; in the latter case the complement contains $`v`$, which
would force the excluded extreme $`U=V(P)\setminus\{v\}`$. Thus $`U`$
contains exactly one old cubic, and the new three-cut separates
the marked vertices. Cuts containing neither or both new vertices
inherit the old cut bounds. The extreme old shores give only the
new cubic star or quartic star. In particular the graph is bridgeless
and every three-cut separates its three marks.

Marked minimality supplies a nowhere-zero flow. Contracting $`cd`$
lifts it to $`P`$, with the chosen two old legs at $`v`$ equal by cubic
conservation. This proves an existence statement for every chosen
pair; it does not assert that all such local choices can be imposed
in one flow.

In particular, fix an edge $`tv`$ with $`t`$ cubic and choose the pair at
$`v`$ to contain $`tv`$ and any other leg. The two outward values at $`v`$
are equal, so $`tv`$ is a majority edge at $`v`$. Contracting $`tv`$ gives a
degree-six vertex whose six outward values are three plus and
three minus: if $`b_t=b`$, the two remaining $`t`$-legs have value $`b`$,
and the four remaining $`v`$-legs have one $`b`$ and three $`-b`$. A complete
pairing compatible with this flow would pair opposite values and
therefore avoid pairing the two original $`t`$-legs together. Existence
of such a pairing preserving the required local connectivities is
not asserted.

**The majority extractor removes the remaining five-cut.**
A wire closure on a constant-response shore can create an ordinary
four-cut from an old ordinary six-shore containing both wire endpoints.
The full-support majority extractor avoids that loss of connectivity.

Suppose a nontrivial five-cut has shores $`A,B`$. Each contains
one cubic, supports all five types and has a constant normalized
cubic phase, and neither cubic meets the cut. Replace $`B`$ by
the saved four-vertex extractor: cubic $`c`$, quartics $`a,b,d`$,
internal edges $`ca,cb,cd,ab,bd`$, and respectively two, one and
two ports at $`a,b,d`$. The five ports may be assigned arbitrarily.
For every nonzero balanced five-tuple its unique extension has
$`b_c`$ equal to the majority outward from the new cap. Since the
removed cubic's phase is a fixed signed majority, every flow of
the replacement graph $`J`$ retains a fixed ratio between $`c`$
and the surviving old cubic. Conversely a flow of $`P`$ extends
through the extractor, so $`J`$ is flowable. Its measure is

```math
\mu(J)=\mu(P)+9-m(B)\le\mu(P)+2\lt\mu(H).
```

There are only two cubic-star three-cuts and three quartic-star
four-cuts in $`J`$. To see this, represent a cut by its old part
$`U\subseteq A`$ and gadget part $`T`$. Complement so that
$`T`$ contains at most two of the five external ports. The
nonempty possibilities, their port counts $`h(T)`$ and total
cut sizes $`d(T)`$ in the gadget with ports, are

| $`T`$ | $`c`$ | $`a`$ | $`b`$ | $`d`$ | $`ca`$ | $`cb`$ | $`cd`$ |
|---|---|---|---|---|---|---|---|
| $`h(T)`$ | 0 | 2 | 1 | 2 | 2 | 1 | 2 |
| $`d(T)`$ | 3 | 4 | 4 | 4 | 5 | 5 | 5 |

Thus $`d(T)-2h(T)\ge0`$. For proper nonempty $`U`$, the
exact cut size is

```math
|\delta_J(U\cup T)|
 =|\delta_P(U)|+d(T)-2h(U,T),
\qquad h(U,T)\le h(T),
```

where $`h(U,T)`$ counts ports joining $`U`$ to $`T`$.
An old nonstar cut has size at least five and stays at least five.
The only old three-cut is the surviving cubic star, which has no
port in the five-cut. For nonempty $`T`$ this gives size at least
six; for empty $`T`$ the old star remains. The extreme cases
$`U=\varnothing,A`$ give $`d(T)`$ or $`d(T^c)`$.
Among all gadget shores these have only the $`c`$-star at size
three and the three quartic stars at size four.

Add two temporary edges between the two cubics. The result is
four-edge-connected, with local connectivity at least five between
any two vertices outside $`\{a,b,d\}`$. The three quartic stars
are the only smaller cuts and separate no two such survivors.
There are at least four survivors: the two cubics and at least
two ordinary vertices of $`A`$. Complete all three quartic
splittings as in the preceding star-cap cleanup. Retained local
connectivity four at a quartic and five between survivors excludes
loops; the even intermediate split degree and retained connectivity
exclude an incident bridge. No extra edge between the cubics can
appear, because it and the two temporary edges would give a proper
four-cut in the final quintic five-edge-connected graph.

Delete the two temporary edges. The result $`S`$ has nonadjacent
cubics, quintics elsewhere, is three-edge-connected, every
three-cut separates its cubics, and every ordinary shore has cut
at least five. Marked minimality gives a flow. Giving the two
temporary edges value zero and undoing the splittings lifts every
$`S`$-flow to $`J`$, retaining the universal phase ratio. The
measure is

```math
\mu(S)=\mu(J)-9=\mu(P)-m(B)\lt\mu(P).
```

Phase-preserving three-cut localization and the saved four-cut
exclusion now return a smaller member of the phase minimum class,
a contradiction. Hence $`P`$ has no nontrivial five-cut. Its
remaining cut and degree restrictions still give neither a phase
switch nor an order bound. No finite diagnostic is used.

## Remaining nonvanishing obligation

A two-cubic cap on two triples, with ports 1 and 2 in the same
triple, avoids every state of $`U`$: its only types are the
uniform type and that triple partition. However, attaching it
to $`F`$ creates four cubic vertices, since two cubic marks
already remain in $`F`$. It is outside the marked class.
Likewise, every zero-vertex wire pairing meets $`U`$, so the
full six-type case cannot be removed by choosing a disjoint
wire section.

The unresolved step is to eliminate this degree-restricted
all-flow rigidity, or to absorb the fourth cubic defect by a
flow-preserving reduction that remains in the marked class.
The argument supplies neither a bound on atom size nor a proof
of Tutte's conjecture.

## Verification scope

This is a written supporting argument using the cited external
equivalence, regularity, cyclic-connectivity and splitting-off
results. No finite census, numerical verification or Lean proof
is claimed. On November 29, 2026, the coordinating agent and the
independent five-flow agent both audited this saved note and its
README summary. Their reviews covered the exact-three-mark
splitting argument, contraction rigidity, cyclic-seven inheritance,
all paired-closure cut and loop cases, and the support classification.
Both checked the cited thesis arguments and the splitting-off
statement against the primary texts. Both subsequently audited the
saved three-terminal star construction: its low-cut classification,
retained local connectivities, complete degree-four splitting,
absence of degree-consuming loops, size decrease by five, and the
terminal-charge signs. Both also audited the saved all-pair 3+5
re-split proof and universal-pair noncoincidence. Both subsequently
audited the saved strengthened lexicographic transport argument,
including preservation of an existing marked edge, and the connected
marked-path formulation: simplicity and connectivity of the
contraction, the exact minority-edge lifting condition, and the
directed-cycle reversal obstruction. This is internal mathematical
review, not
external refereeing or kernel verification. No numerical test was
needed or run for these symbolic arguments.

Both agents also reviewed the subsequent any-pair splitting and
four-position support argument: the cut proof and marked-class
membership of each smaller graph, the size decrease by five, and
the sign of its rigid new-edge value. No numerical test was needed
or run for this extension.

On November 29, 2026, both agents also audited the saved
triangle-exclusion paragraph: the cut classification, marked-class
membership, size decrease by seven, and disjoint-support circulation
with the prescribed minority sign. No numerical test was needed or run.

On November 29, 2026, both agents also audited the saved four-cycle
reduction: the cut classification, admissibility and size of both
caps, opposite-vertex identification, cycle-value signs, and the
three-path witness showing that the additional linear relation is
independent of the cubic equalities. No numerical test was needed
or run for this symbolic extension.

On November 29, 2026, both agents also audited the saved
alternating-four-cut transfer and its README summary. Their
reviews covered the relative cap's cuts and size, full three-type
support, the signed-coordinate classification, internal bridges
and port multiplicities, every safe-pairing cut and loop case,
and the precise singleton-support scope. No numerical test was
needed or run for this symbolic extension.

On November 29, 2026, both agents also audited the saved
singleton-shore quartic elimination and its README summary.
They checked internal three-connectivity, every split-port cut
case, the five- and six-cut conversions, the free-loop exclusion,
the nonincident replacement edge and exact size decrease, and
the separation of the cubic vertices by every resulting two-cut.
No numerical test was needed or run for this symbolic extension.

On November 29, 2026, both agents also audited the saved
three-path choice, three-cut localization and final README
scope. They checked preservation of the paths, exclusion of
two-cuts, the distinguished edge's absence from three-cuts,
cap admissibility and size, both cases of relation transfer,
and preservation of the ordinary violating witness throughout
iteration. The retained quartic endpoint and the absence of a
finite-core bound are explicit. No numerical test was needed
or run for this symbolic extension.

On November 29, 2026, both agents audited the final saved
remaining-quartic elimination and README summary. They checked
both splitting cases, the replacement-edge cut calculation and
Menger witness, the discarded-shore sign reversal, both forbidden
boundary-cap conversions and their measure increases by five,
all wire-cap cut and loop cases, mark placement, fixed-flow
scaling, cubic-cap transfer, the explicit nineteen-unit size
slack, and localization to the two-cubic/quintic relational
core. The absence of a finite core bound or four-cycle exclusion
is explicit. No numerical test was needed or run for this
symbolic extension.

On November 29, 2026, the coordinating agent and independent
five-flow agent both audited the saved complementary no-four-cut
tip elimination and README summary. They checked all seven port
counts, the loop-free restriction, the bad-shore classification,
the odd-minimum-five-cut nesting proof, incidence uniqueness and
the existence of at least five good choices. They also checked
the measure decrease by thirteen from the original minimum,
transfer of the rigid charge relation, avoidance of three-cuts
by replacement edges, and the three-path localization. No
numerical test was needed or run. The conclusion remains a
smaller relational core, not a finite core bound or a
four-cycle exclusion.

On November 29, 2026, the coordinating agent and both independent
research agents audited the saved low-cut pruning and README
summary. They checked the full-support caps and original minimum
budget, crossed-five-cut transfer, both generalized conversions
with their five-unit measure increases, every position of the
distinguished edge at a separating four-cut, the signed-coordinate
classification, and replacement using an actual compatible flow.
They also checked the exclusion of new three-cuts crossing the
distinguished edge, localization, the expanded descendant minimum,
and strict descent except for the adjacent-cubic shore. No
numerical test was needed or run. This prunes the stated low-cut
regions without bounding the order of the remaining core.

On November 29, 2026, the coordinating agent and independent
five-flow agent audited the saved distinguished-double-edge
reduction and README summary. They checked the enlarged loopless
minimum class and multiplicity tie-break, the cubic-neighbor phase
algebra, all three- and four-cut classifications of the four-cubic
fragment, the reused support argument and its pruning hypothesis,
ordinary-leg selection, every bad-shore port count, and the fixed
exterior flow in the switched-cap identity. They also checked the
direct two-cut reconversion and both exact measure bounds. No
numerical test was needed or run. The conclusion permits other
ordinary double edges and does not bound core order.

On November 29, 2026, the coordinating agent and independent
five-flow agent audited both saved cubic-triangle exclusions and
their README summary. They checked all cut decrements and extreme
shores, the case where the third neighbor is the other cubic,
admissibility with the quartic marked, both reconstruction signs,
and the generalized one-cubic conversion with nontrivial three-cuts
and a retained quartic. Both measure bounds and the subsequent
quartic-elimination scope were checked. No numerical test was
needed or run. Other triangles and unbounded core order remain
possible.

On November 29, 2026, the coordinating agent and independent
five-flow agent audited the final saved ordinary-triangle cap
sections and README summary. They checked all cap cuts and lifts,
independence of the two boundary types, the corrected incidence
signs in the triangle table, clean-cap connectivity and measure,
the equality-case triangle, its flow-equivalent wire replacement,
the loop exception, and the forbidden-pair conversion retaining
one old cubic. No numerical test was needed or run. The conclusion
retains three marked vertices in each section and does not exclude
the ordinary triangle or bound core order.

On 2026-11-29, the root agent and the independent five-flow
agent also audited the saved triangle-simplicity and uniform-charge
paragraph and its README summary. They checked both parallel-edge
reversals, the lifted signs, every cut in the star replacement,
its marked measure, and the outward-charge convention. The result
supplies at least one normalized uniform phase, not both. No
numerical test was needed or run for this written proof.

On 2026-11-30 UTC, the root agent and the independent five-flow
agent audited the complete saved simple-core reduction and its
README summary. They checked arbitrary split-charge lifting,
local connectivity and loop exclusions, the incident-double
pairing partner, both sides of the five-shore exclusion,
three-cut localization, and the measure loss when the quartic
is either retained or discarded. Both actual-file reviews passed.
No numerical test was needed or run; the conclusion is simplicity,
not a bound on core order or a nonvanishing theorem.

On 2026-11-30 UTC, the root agent and the independent Mahler
agent audited the saved general ordinary-five-shore proof and
its README summary. The five-flow agent separately audited the
complete temporary draft before integration. The reviews covered
full boundary support, both deterministic-sign bounds, the
mark-free cut equation and triple reversal, the exterior
replacement, its equality cleanup, and all measure comparisons.
Both final actual-repository-file reviews passed. No numerical
test was needed or run; nontrivial five-cuts separating the two
cubics and unbounded core order are still allowed.

On 2026-11-30 UTC, the root agent and the independent five-flow
agent audited the saved separating-five-cut package and README.
They checked the pair-test support bound, both whole-edge
placements, the boundary-phase dichotomy, the wire-cap cut
formula and loop case, and the crossed-edge quartic-endpoint
conversion with its measure budget. Both actual-file reviews
passed. No numerical test was needed or run. The crossed-cut
missing-type condition was the restriction at that checkpoint.

On 2026-11-30 UTC, the root agent and the independent five-flow
agent audited the final shortened wire-cap closure, the compact
majority-extractor algebra, and the README. They checked supported
type selection, the free-loop toggle, the ordinary-endpoint cut
formula, avoiding paths and localization, strict measure decrease,
and the extractor's exact phase equation. Both final actual-file
reviews passed. No numerical test was needed or run. The conclusion
excludes nontrivial five-cuts, while retaining the possible
adjacent-cubic four-cut and unbounded core order.

On 2026-11-30 UTC, the root agent and the independent five-flow
agent audited the complete saved ordinary-six-shore package and
its README summary. They checked the distinct- and coincident-pair
closures, the two-star cap, the nine-type two-quartic replacement,
all exterior port and mixed-cut bounds, both Mader completions,
loop exclusions, the crossed-edge endpoint cleanup, and every
measure comparison. Both actual-file reviews passed. The proofs
are symbolic; no numerical test or graph census was needed or
run. The remaining ordinary six-shores contain the whole
distinguished edge; cubic-separating six-cuts and unbounded
core order are not excluded.

On 2026-11-30 UTC, the coordinating agent and independent
five-flow agent audited the complete uniform-absent descent
proof and its README summary, first in the temporary draft
and then in the integrated repository files. They checked the
fixed-exterior phase transfer, all cuts, whole-edge containment
in the new three-shores, localization and the exact equality
case. Both final actual-file reviews passed. No numerical test
or graph census was needed or run.
The bounded eligibility refresh is recorded separately in
[venue-refresh-20261130.json](venue-refresh-20261130.json);
it found no full resolution in the checked venues and records
the access and coverage limits.

On 2026-11-30 UTC, the coordinating agent and independent
five-flow agent audited the integrated safe-pairing,
coincident-pair and uniform-state proofs and their README
summary. They checked every port-count cut case, safe-matching
coverage, exterior reversal, the two-cubic exterior, the
adjacent-cubic equality cap, both homogeneous phase choices,
localization and all strict measure bounds. Both final
actual-file reviews passed. No numerical test or graph census
was used.

The coordinating agent and independent five-flow agent also
audited the complete temporary proof excluding six distinct
endpoints when the exterior is larger than the two cubics.
They checked equality-pair coverage, the distance-two descent,
the Gram matrix and opposite-column argument, the exceptional
fixed coordinate, and the one-extra-type parity contradiction.
Both actual-draft and final integrated-file reviews passed.

The coordinating agent and independent five-flow agent then
audited the complete temporary proof excluding every proper
ordinary six-shore. They checked the complementary-six-shore
exclusion of the adjacent-cubic exception, the one-loop pairing
cut audit, normalized local swaps and the unique missing type,
the generalized distance-two descent, and the final rectangle
argument. They then reviewed the final integrated proof and
README, including its exact residual case and scope. Both
actual-draft and final repository-file reviews passed on
2026-11-30 UTC.
No numerical test, graph census or finite sign-family enumeration
is used in these proofs.

On 2026-11-30 UTC, the coordinating and independent five-flow
agents audited the complete temporary separating-six-cut proof.
They checked the one-cubic shore bounds, all three-mark support
caps, the labelled missing-type clique and prescribed-port
avoidance, both replacement cut formulas, and the generalized
one-cubic conversion with two quartics retained. Both actual-draft
reviews passed. They then audited the integrated proof, global
minimum-class clarification, multiplicity tie-break and README.
Both final repository-file reviews passed on 2026-11-30 UTC.
No numerical test or graph enumeration is used.

On 2026-11-30 UTC, the coordinating and independent five-flow
agents audited the complete temporary cubic-boundary-port
reduction. They checked the two-missing-type partner choice,
actual cubic-coordinate phase transfer, every cap cut, the
distinct edge-pair case and its cubic-incidence alternative,
and both five-unit conversion budgets with the quartics retained.
Both actual-draft reviews passed. The coordinating and independent
five-flow agents then audited the integrated subsection and README;
both final repository-file reviews passed on 2026-11-30 UTC.
No numerical test is used.

On 2026-11-30 UTC, the coordinating and independent five-flow
agents audited the complete temporary distinct-endpoint proof.
They checked the one-loop pairing choice, every cut case,
compatible fixed-complement phase determinacy, the two-ratio
coordinate classification and the strict clean-core descent.
Both actual-draft reviews passed. Both agents then audited the
integrated subsection and README; both final repository-file
reviews passed on 2026-11-30 UTC. No numerical diagnostic is used.

On 2026-11-30 UTC, the coordinating and independent five-flow
agents audited the complete temporary opposite-shore package.
They checked the fully supported matching closure, fixed-edge
gluing and two-ratio reduction, all missing-type orbit cases,
the marked-edge incidence descent, and the grid/rectangle
argument with an undefined boundary phase. Both actual-draft
reviews passed. Both agents then audited the integrated opposite-shore
subsections and README; both final repository-file reviews passed
on 2026-11-30 UTC. No numerical enumeration is used in these proofs.

On 2026-11-30 UTC, the coordinating and independent five-flow
agents audited the complete temporary mixed-section proof.
They checked the internal-cut classification, Mader completion
and loops, the normalized two-wire support, two-charge phase
freedom, the exact four-port cap cut, all three four-port types,
and the strict conversion budgets. Both actual-draft reviews
passed. Both agents then audited the integrated mixed-section
subsection and README; both final repository-file reviews passed
on 2026-11-30 UTC. No numerical enumeration is used in these proofs.

On 2026-11-30 UTC, the coordinating and independent five-flow
agents audited the complete temporary three-pair charge proof.
They checked the four-cubic cut classification, triangle charge
signs, the cyclic response, both uniform path-cap alternatives,
fixed-exterior gluing and all conversion budgets. Both actual-draft
reviews passed. Both agents then audited the integrated subsection
and README; both final repository-file reviews passed on
2026-11-30 UTC. No numerical enumeration is used.

On 2026-11-30 UTC, the coordinating and independent five-flow
agents audited the complete temporary star-cap phase cleanup.
They checked the star-cut classification, temporary-edge local
connectivities, all complete splittings and loop exclusions,
zero-edge lifting, phase-preserving three-cut localization,
nonadjacency, the four-port coordinate argument and every
measure bound. Both actual-draft reviews passed. Both agents then
audited the integrated subsection and README; both final
repository-file reviews passed on 2026-11-30 UTC. The result
is conditional phase--phase cleanup, not a contradiction or a
finite-core theorem; no finite diagnostic is used in its proof.

On 2026-11-30 UTC, the coordinating and independent five-flow agents
audited the complete temporary least-phase-core pruning proof, including
the two distinct minima, arbitrary-charge lifting, support-cap cuts and
measures, missing-port reductions and normalized phase functions. Both
actual-draft reviews passed. Both agents then audited the integrated pruning proof,
local pair-expansion corollary and README, and independently passed the
supplemental actual-draft majority-extractor closure. Both final actual
repository-file reviews of the strengthened proof and README passed on
2026-11-30 UTC, including the extractor cut table, temporary-edge
splitting, exact measure decrease and return to the phase minimum.
The local corollary establishes a supported balanced six-port flow,
without asserting a connectivity-preserving compatible pairing. No
numerical diagnostic is used.
