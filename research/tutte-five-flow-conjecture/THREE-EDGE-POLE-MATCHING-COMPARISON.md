# Exact matching comparison for a three-edge pole reversal

A three-edge pole transport preserves both original minimum
objectives but replaces two physical leaf vertices. Its matching
deficiency changes by twice the difference between the deletion loss
and the matching rank of an explicit component-incidence graph. At the
refined minimum this rank must fall short of the deletion loss.
The proof gives a complete comparison for this move, without forcing
the incidences needed for an improvement.

Retain the [full variable-pole minimum GI12](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum),
[PT1–PT2](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#1-moving-a-correction-preserves-the-bisection),
and the [physical leaf graph](PHYSICAL-LEAF-DEFICIENCY.md#2-the-exact-matching-deficiency).
The selected bisection is $`A`$, the endpoint allocation is $`x`$,
and its totals are $`d_A+1_p-1_q`$. Write $`F`$ for the flexible
edges and $`Z`$ for their pole-free leaves. This is a separate move
from the [PL two-edge reversal](LEAF-DEFICIENCY-EXCHANGES.md#1-a-zero-cost-pole-reversal);
its one-leaf matching argument is not imported.

## 1. A zero-cost three-edge reversal

Suppose the positive pole $`p`$ is selected and isolated in $`F`$.
Its tail-three edge leads to an ordinary selected **flexible-leaf**
vertex $`b`$. The other endpoint $`c`$ of $`b`$'s flexible edge
is ordinary, selected and **flexible-internal**. Suppose $`c`$'s
other flexible neighbor $`d`$ is ordinary, unselected and
**flexible-internal**. The physical path $`p,b,c,d`$ has endpoint
allocations $`(3,0),(2,1),(1,2)`$.

Transport the positive correction along this path, subtracting one
at each tail and adding one at each head. The pairs become

```math
 (3,0),\ (2,1),\ (1,2)
 \quad\longmapsto\quad(2,1),\ (1,2),\ (0,3).
 \tag{TE1}
```

The bisection $`A`$ and its entire negative family are unchanged.
The edge $`pb`$ enters $`F`$, $`cd`$ leaves $`F`$, and $`bc`$
stays flexible. Thus $`|F|`$ is unchanged, with corrected demands
$`d_A+1_d-1_q`$. This is another full GI12 minimizer, before applying
PT or any matching objective. The new pole $`d`$ was ordinary, so
it differs from $`q`$.

PT2 forces $`d`$'s new flexible component to be a two-vertex
unselected edge $`de`$. Thus its other old flexible neighbor $`e`$
is an ordinary unselected leaf. The entire old component is the
four-vertex path $`b-c-d-e`$: $`b`$ is a leaf, $`c,d`$ are internal,
and $`e`$ is now forced to be a leaf. This component was pole-free,
since neither normalized old pole component contains the ordinary
unselected internal vertex $`d`$.

The new pole-free component is the selected path $`p-b-c`$, and
$`de`$ is the new positive-pole component. Hence, writing $`f_p'`$
for the flexible degree of the new positive pole,

```math
 Z'=(Z\setminus\{b,e\})\cup\{p,c\},\qquad
 f_p'=1,\quad f_q'=f_q,\quad f_p=0.
 \tag{TE2}
```

No other leaf membership changes. Let $`E`$ be the old physical
leaf graph and $`D=E-\{b,e\}`$ its induced remaining graph. The
new physical leaf graph $`E'`$ is obtained from $`D`$ by adding
selected vertices $`p,c`$ and their saturated incidences to retained
unselected leaves. The vertex $`p`$ has at most two such incidences,
and $`c`$ has at most one: its other saturated edge is the new
$`cd`$, whose endpoint $`d`$ is a pole. The old $`pb`$ was not in
$`E`$, and the new $`cd`$ is not in $`E'`$. Every other physical
edge between retained leaves is unchanged.

All new incidences reach unselected endpoints of path components of
$`D`$. Their unselected endpoint is an ordinary flexible leaf with
exactly two saturated incidences. At least one originally went to
$`p`$ or $`c`$ outside $`Z`$, so that endpoint had degree at most
one in $`E`$ and still does in $`D`$. An isolated vertex is included
as a path endpoint. Repeated owners or two incidences into the same
component are retained for the matching comparison.

## 2. An exact component matching formula

Let $`D`$ be any bipartite graph of maximum degree two. Add a set
$`X`$ of selected vertices, with no edges among them, and connect
them only to unselected path endpoints of $`D`$. Denote the resulting
graph by $`D^+`$. Let $`\mathcal U(D)`$ consist of the odd-order
path components of $`D`$ with unselected surplus, including isolated
unselected vertices. Form the bipartite incidence graph $`J`$ between
$`X`$ and $`\mathcal U(D)`$: adjacency means that an actual added
edge joins the vertex to an endpoint of that component. Multiple
physical incidences give one adjacency for this cardinality computation
but remain available to realize the matching. Then

```math
 \nu(D^+)=\nu(D)+\nu(J).
 \tag{TE3}
```

For the lower bound, take a matching of $`J`$ of size $`\nu(J)`$.
For each matched pair choose one physical endpoint edge. In its odd
unselected-surplus path, deleting that endpoint leaves an even path
with a perfect matching. Use a maximum matching in every other
component of $`D`$. Together these give $`\nu(D)+\nu(J)`$ edges.

For the upper bound, inspect any matching of $`D^+`$. An even path
of $`D`$ has only one unselected endpoint. If that endpoint is
matched to $`X`$, the remaining path has matching number one less
than before, so the contribution including the added edge is at most
the old matching number. An odd selected-surplus path and an even
cycle have no eligible unselected endpoint. An odd unselected-surplus
path may have one or two endpoints matched to $`X`$. Its total
contribution is at most its old matching number plus one, even when
both endpoints are used. An isolated unselected vertex has the same
bound and can be used only once.

Any increase is therefore at most the number of used components in
$`\mathcal U(D)`$. Select one used added edge from each such
component. These edges have distinct endpoints in $`X`$, since the
original edges were a matching, and define a matching of $`J`$.
This proves TE3. No general two-colour matching relaxation or arbitrary
pairing of boundary owners is invoked.

## 3. Deficiency change and the fourth-objective obstruction

Apply TE3 with $`X=\{p,c\}`$ and the actual new incidences from
Section 1. Set

```math
 \Delta=\nu(E)-\nu(D),\qquad r=\nu(J).
```

Deleting two vertices gives $`0\le\Delta\le2`$, and
$`0\le r\le2`$. Since $`|Z'|=|Z|`$, the exact deficiency change is

```math
 u(E')-u(E)=2(\Delta-r).
 \tag{TE4}
```

Now impose the [PX refinement](POLE-REVERSAL-SURPLUS-EXCLUSION.md#1-refine-the-minimum-while-retaining-both-original-objectives):
minimize $`u`$ third among all GI12 minimizers, then maximize
$`f_p+f_q`$ fourth. TE1 preserves both GI12 objectives, and TE2
raises the fourth count by one. Thus $`u(E')`$ must be strictly
greater than $`u(E)`$. Otherwise third-objective minimality and
then the fourth objective give a contradiction. Consequently

```math
 r\le\Delta-1.
 \tag{TE5}
```

In particular $`\Delta`$ cannot be zero. This is a deficiency test
in the changed physical graph; it does not assume that the old
matching survives.

There is an exact same-component consequence. The old $`b`$ has
degree at most one in $`E`$, since one of its saturated incidences
goes to the old pole $`p`$. If $`b,e`$ lie in the same old component,
it is a path with selected endpoint $`b`$. Index its vertices from
$`b`$ as $`1,\ldots,t`$. The unselected $`e`$ has even index $`j`$.
Deleting $`b,e`$ leaves an even path on $`2,\ldots,j-1`$ and the
suffix on $`j+1,\ldots,t`$. Their matching numbers give

```math
 \nu(E)-\nu(E-\{b,e\})=1.
```

TE5 therefore forces $`r=0`$: neither $`p`$ nor $`c`$ can reach an
unselected-surplus odd component of $`D`$ through a new physical leaf
edge. This concerns the graph after both deletions.

If $`b,e`$ lie in different components, the deletion losses add.
Deleting a vertex from a path has zero loss exactly at a surplus-colour
vertex of an odd path; otherwise it has loss one. Deletion from an
even cycle also has loss one. Thus $`\Delta`$ is the sum of the two
individual zero-or-one losses. This evaluates TE5 without asserting
that any particular surplus component occurs.

## 4. The remaining global question

The three-edge hypothesis is substantive. It covers the
selected-leaf/selected-internal continuation of a standard positive
pole, but not a whole two-vertex opposite-colour flexible relay.
The negative-pole statement follows by colour complementation,
$`x\mapsto3-x`$ and swapping $`p,q`$.

TE3 is a complete matching comparison for this move, and TE5 is a
necessary condition at the refined minimum. Neither proves an
incidence violating TE5, bounds the number of surplus paths or
controls their lengths. The global problem remains to force an
exchange whose component-incidence rank pays its deletion loss, or
to turn the obstructions into a finite response-preserving core.

## Written-proof review

Two independent collaborators read and passed the complete TE1–TE5
draft. They checked the allocation update, forced four-vertex old
component, literal two-leaf replacement and endpoint-incidence guard.
Both checked the component matching formula with two attachments to
one surplus path, exact deletion losses and fourth-objective scope,
using the previously reviewed GI/PT/PB dependencies. Both then read
and passed the complete saved proof and both navigation diffs. The
independent flow reviewer also verified the three physical hashes,
five local proof targets and a corrected inline-math delimiter.
Scoped Markdown, control bytes, final newlines and whitespace checks
passed. The final change records only these completed reviews. No
numerical test, enumeration, formal verification or forced augmentation
is claimed.
