# Middle bridge paths admit exact finite-state replacement

**Partial research (2026-11-30).** Middle atoms with no internal cycle
are paths with alternating interiors. Most vertices on these paths,
and on pendant paths off cyclic middle atoms, form a larger acyclic
two-input/two-output pair network. The saved full-response parser bounds
its order in terms of the retained vertices.

Writing $`r`$ for the total order of the two extremal shores, $`c`$ for
the number of middle internal two-core vertices, and $`t_0`$ for the
number of nonpaired middle tree atoms, put $`z=r+3c+3t_0`$. The result is
the explicit conditional bound

```math
|V(G)|\lt z+2Q_{\lfloor3z/2\rfloor},
\qquad Q_B=(2B)^{2B}(B+1)^B\,2^{16^B}\,3^{4\cdot2^{2B}}.
```

**None of $`r,c,t_0`$ is bounded here.** The new bound removes long
acyclic middle paths from the previously uncontrolled vertex remainder;
it does not establish a universal finite core.

## 1. Positive-allocation reachability identifies the middle atoms

Use the original simple cubic vertex-minimum non-five-flow graph $`G`$
and a unit-defect bisection $`A`$. Let $`\mathcal B(A)`$ be its negative
family, $`R=\bigcap\mathcal B(A)`$, $`W=\bigcup\mathcal B(A)`$ and
$`C=V(G)\setminus W`$. Use the
[common corrected integral allocation](MIDDLE-REGION-RESIDUAL-EXCHANGE.md#1-a-corrected-integral-allocation)
$`x`$: edge-end allocations sum to three, and vertex totals are
$`d_A+\mathbf1_p-\mathbf1_q`$, where $`p\in R`$ is selected,
$`q\in C`$ is unselected, and $`d_A`$ is two or seven by colour.

Let $`D_x`$ contain the arc $`v\to w`$ for $`e=vw`$ exactly when
$`x(v,e)>0`$. Both arcs may occur. For every shore $`S`$,

```math
\sum_{\substack{e\in\delta_G(S)\\v\in e\cap S}}x(v,e)
=\sigma_A(S)+\mathbf1_{p\in S}-\mathbf1_{q\in S}. \tag{BP1}
```

Thus negative shores are exactly the sets closed under outgoing arcs
that contain $`p`$ and omit $`q`$. There is no directed path from $`p`$
to $`q`$, since a negative shore separates them. The set reachable from
$`p`$ is itself such a shore and is contained in every such shore. The
complement of the set that can reach $`q`$ is the largest such shore.
Consequently

```math
R=\mathop{\mathrm{Reach}}_{D_x}(p),
\qquad W=V(G)\setminus\{v:v\text{ reaches }q\}. \tag{BP2}
```

The forced regions $`R,C`$ need not be individual strongly connected
components. For middle vertices $`v,w\in W\setminus R`$, however,
every negative shore containing $`v`$ also contains $`w`$ if and only
if $`v`$ reaches $`w`$. One direction is closure. For the converse,
if there is no such path, the closed set
$`R\cup\mathop{\mathrm{Reach}}_{D_x}(v)`$ contains $`p,v`$ and omits
$`q,w`$, so is a separating negative shore. Equal negative memberships
therefore mean exactly membership in the same strongly connected component.

Put $`J=\bigcup_{S\in\mathcal B(A)}\delta_G(S)`$. Every edge outside
$`J`$ has equal memberships at its ends, so every middle component of
$`G-E(J)`$ lies in one strongly connected component. Conversely a
strongly connected component is connected in the underlying graph and
all its edges have equal memberships. The middle atoms are precisely
these components. The connected forced regions $`R,C`$ are the other
two components of $`G-E(J)`$.

## 2. Internal bridges have allocations one and two

Let $`X`$ be a middle atom, and let $`e`$ be a bridge of $`G[X]`$.
Strong connectivity supplies paths in both directions across it. Such
paths cannot leave $`X`$ and reenter: vertices on that excursion would
also be strongly connected to $`X`$. Hence both directions of $`e`$
belong to $`D_x`$. Its positive integer allocations sum to three, so
they are one and two.

If a vertex has three internal bridge incidences, all three allocations
lie between one and two. It has no interface incidence and is not a pole,
so its required total is two or seven, both impossible. In particular
no vertex of internal degree three lies outside the internal two-core
of $`X`$. Here the two-core is obtained by repeatedly deleting vertices
of internal degree at most one.

For a tree atom all edges are bridges, so internal degrees are at most
two. The [global interface degree bound](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#1-the-complete-physical-interface-has-maximum-degree-two)
also makes every degree in $`G-E(J)`$ at least one. A middle tree atom
is therefore a path with at least two vertices.

An internal path vertex has one interface incidence. If selected, that
incidence has allocation zero and its two bridge allocations are one
and one. If unselected, the interface allocation is three and the two
bridge allocations are two and two. Adjacent internal vertices thus have
opposite colours. A selected leaf has internal allocation two; an
unselected leaf has internal allocation one. For paths of order at least
three, each leaf matches its neighbor's colour. A two-vertex path instead
has opposite-colour leaves and is precisely an
[original middle pair](MIDDLE-PAIR-SPLICE-RESPONSES.md#1-opposite-colour-third-neighbors-form-middle-pairs).
The same bridge-allocation reasoning applies to pendant paths off a
nonempty two-core.

## 3. Pair the interiors and retain a bounded set of anchors

For each nonpaired tree atom, retain its two leaves and pair successive
internal vertices. The alternating colours give one selected and one
unselected vertex in each pair. At most one internal vertex is unmatched,
so at most three vertices of the atom are retained. Cover an original
two-vertex middle atom by its single pair.

For a middle atom with nonempty internal two-core, retain all core
vertices. Each component outside the core is a pendant path: it is a tree
with one attachment, and internal degree three is impossible off the
core. Retain its leaf and pair successive other vertices off the core,
leaving at most one additional vertex unmatched. There are at most two
retained vertices per pendant path. Each core vertex has at least two
core incidences and internal degree at most three, so supports at most
one such path. If $`c`$ counts all middle two-core vertices, cyclic atoms
therefore contribute at most $`3c`$ retained vertices.

Retain all of $`R,C`$ as well. With $`r=|R|+|C|`$ and $`t_0`$ the
number of nonpaired middle tree atoms, the retained set $`Z`$ satisfies

```math
|Z|\le r+3c+3t_0. \tag{BP3}
```

Every other vertex belongs to a chosen adjacent opposite-colour pair,
and the pairs are vertex-disjoint. In each new bridge-path pair, both
vertices have internal degree two in their old atom and one interface
incidence. Their four outside incidences are interface edges or bridges.
Unlike the original pairs, their internal allocations are one at the
selected end and two at the unselected end.

## 4. The larger pair network is acyclic and preserves the full response

Orient every interface edge from unselected to selected. Orient a bridge
not internal to a chosen pair from its allocation-two end to its
allocation-one end. Orient each chosen pair's internal edge from its
selected vertex $`s`$ to its unselected vertex $`t`$. This is a parser
orientation and need not agree with a positive representative of the
old flow.

At a new pair, the other bridge and the interface edge both enter $`s`$;
the other bridge and interface edge both leave $`t`$. Original middle
pairs have the same pattern with four interface legs. Thus every pair
has the actual graph gate used by the saved parser, with complete response

```math
a+b=c+d\ne0,
\qquad a,b,c,d\in\mathbf F_5^\times. \tag{BP4}
```

Contract the chosen pairs and restrict to their union $`U=V(G)\setminus Z`$,
counting boundary legs. A directed cycle using an interface edge would
strictly increase the number of negative shores containing its vertices.
Without such an edge, a cycle would lie inside one atom and use only
its bridge paths. Their contracted underlying graph is a forest. Hence
the pair network is a DAG, even though some pair legs lie outside $`J`$.

Each pair has two entering and two leaving incidences. The boundary has
$`B`$ inputs and $`B`$ outputs, with $`B\ge2`$ if $`U`$ is nonempty.
The [same complete parser](PAIRED-PATCH-RESPONSE-BOUND.md#3-a-finite-parser-retaining-the-full-response-and-low-cuts)
applies: it retains fixed input owners, finished outputs, all nonzero
boundary-flow states, and capped zero/one-cut profiles with both
forgotten-side flags. Those states depend only on the actual oriented
pair graph, not on its old allocation magnitudes or whether its legs
belong to $`J`$.

A repeated state therefore gives the same literal shorter patch,
preserving full support and connected, bridgeless gluing to the exterior
$`Z`$. The [original-minimum comparison](PAIRED-PATCH-RESPONSE-BOUND.md#4-repeated-prefixes-give-an-admissible-smaller-graph)
forbids it. If $`N`$ is the number of chosen pairs and $`U`$ is nonempty,

```math
N\lt Q_B,
\qquad Q_B=(2B)^{2B}(B+1)^B\,2^{16^B}\,3^{4\cdot2^{2B}},
\qquad 2B\le3|Z|. \tag{BP5}
```

The exterior contains the distinct poles $`p,q`$. Cubic degrees are
preserved; simplicity, girth, cyclic connectivity and the old bisection
need not survive this smaller-graph comparison.

## 5. The remaining global parameters

The function $`Q_B`$ increases for integral $`B\ge1`$. Put
$`z=r+3c+3t_0`$ and $`b_z=\lfloor3z/2\rfloor`$. Since $`r\ge2`$,
we have $`b_z\ge3`$. If there are no chosen pairs, $`|V(G)|\le z`$.
Otherwise BP3–BP5 give

```math
|V(G)|\lt z+2Q_{b_z}. \tag{BP6}
```

This controls all middle tree-atom lengths and pendant bridge paths
in terms of the extremal shores, internal cyclic core and number of
nonpaired tree atoms. Long acyclic middle paths are now included in
the replaceable network. The three remaining parameters are unbounded:
nonzero-charge tree atoms and the cyclic middle core are not excluded.
A further global argument is needed to obtain a uniform order bound
or a nowhere-zero flow.

The [uniform middle-chain parser](UNIFORM-MIDDLE-CHAIN-PARSER.md) then
handles nonbridge degree-two chains and entire balanced path/cycle atoms.
It removes balanced-atom count and the lengths of cyclic degree-two
chains from the parameters, leaving the forced shores, branching vertices
and odd tree atoms as the remaining global target.

## Written-proof review

On November 30, 2026, the coordinating researcher and independent
three-flow researcher read and passed the complete actual BP1–BP6 draft.
They checked the closed-set/SCC identification and forced-region exceptions,
bridge allocations, two-core and pendant-path structure, anchor count,
pair orientation and DAG, and the unchanged full-response parser and
original-minimum comparison. Both reviewers also passed the complete
saved proof and navigation on November 30, 2026. No graph enumeration,
numerical test or formal verification is claimed.
