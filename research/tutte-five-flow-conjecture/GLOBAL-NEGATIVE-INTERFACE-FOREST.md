# A monotone cycle exchange makes the complete negative interface a forest

**Partial research (2026-11-30).** For any unit-defect bisection, the union
of **all** negative-cut boundaries has maximum degree two. A simultaneous
exchange on its cycle components creates no new negative shore: it removes
exactly the old shores that cross a chosen cycle. Thus one grouped operation
leaves a nonempty global interface forest in the assumed counterexample.

This controls interfaces through the middle region as well as those between
the common core and its exterior. **The numbers and orders of the remaining
paths and cut regions are not bounded.** Minimizing the negative family is
a different optimization from minimizing monochromatic edges.

The [saturated-cycle extension](#5-saturated-cycles-force-interface-edges-to-be-bridges)
shows that every interface edge is a bridge in the entire saturated graph
at such a minimum, including pole-incident edges. A
[simultaneous bypass criterion](#6-a-reachability-certificate-for-general-cycle-packets)
also suffices for a general cycle packet to shrink the negative family.
A [secondary allocation choice](#8-the-flexible-graph-is-a-forest-at-a-joint-minimum)
makes the flexible graph a forest, with branching possible only at the
two poles. A graphic-closure test then supplies all required bypasses.
Existence of a packet satisfying either criterion remains open.
The [positive-allocation cycle continuation](POSITIVE-ALLOCATION-CYCLES.md)
bounds a genuine directed cycle with $`h`$ saturated edges by $`4h+2`$.
The original girth bound rules out loops and opposite arcs after contracting
the flexible forest; it does not bound the resulting quotient.

## 1. The complete physical interface has maximum degree two

Let $`G`$ be the original simple cubic minimum counterexample to a
nowhere-zero five-flow. Take any bisection $`A`$ in the
[saved class of all unit-defect bisections](BOUNDED-SUPPORT-PATHS.md#1-minimize-over-all-unit-defect-bisections):

```math
\sigma_A(S)=7|S|-5|A\cap S|-3e_G(S)\ge-1
```

for every shore $`S`$. Its nonempty negative family $`\mathcal B(A)`$
consists of shores with residual $`-1`$. The
[saved uncrossing identity](ONE-UNIT-CUT-OBSTRUCTION.md#2-all-negative-shores-uncross-at-once)
makes this family closed under intersection and union. Every edge of a
negative cut has its selected endpoint inside and its unselected endpoint
outside. Define the physical edge subgraph

```math
J_A=\left(V(G),\bigcup_{S\in\mathcal B(A)}\delta_G(S)\right). \tag{GI1}
```

It is bipartite with parts $`A,V(G)\setminus A`$. This definition does
not contract the regions that the negative shores fail to distinguish.

Suppose a selected vertex $`v`$ has three incident edges in $`J_A`$.
Choose a negative witness shore for each edge. Their intersection is
negative, contains $`v`$, and excludes all its neighbors. Deleting
$`v`$ changes its residual from $`-1`$ to $`-3`$, a contradiction.
For an unselected $`v`$, take the union of the three witnesses. It is
negative, excludes $`v`$ and contains all its neighbors. Adding $`v`$
changes the residual to $`-1+7-9=-3`$, again impossible. Therefore

```math
\Delta(J_A)\le2.                                           \tag{GI2}
```

Every nontrivial component is a path or an even cycle. This statement
requires no optimization of $`A`$ and no cyclic-six hypothesis.

## 2. One integral allocation serves the entire family

Write $`R=\bigcap\mathcal B(A)`$, $`W=\bigcup\mathcal B(A)`$ and
$`C=V(G)\setminus W`$. Choose a selected $`p\in R`$ and an unselected
$`q\in C`$, for example boundary vertices of these regions. The
[corrected allocation](MIDDLE-REGION-RESIDUAL-EXCHANGE.md#1-a-corrected-integral-allocation)
supplies integers satisfying

```math
\begin{gathered}
x(e,u)+x(e,v)=3,\qquad 0\le x(e,v)\le3,\quad e=uv,
\\ \sum_{e\ni v}x(e,v)=d_A(v)+\mathbf1[v=p]-\mathbf1[v=q],
\\ d_A(v)=\begin{cases}2,&v\in A,\\7,&v\notin A.\end{cases}
\end{gathered}                                               \tag{GI3}
```

Every old negative shore contains $`p`$ and omits $`q`$, so its
corrected allocation surplus is zero. Hence **every** edge of $`J_A`$
has allocation zero at its selected endpoint and three at its unselected
endpoint. The same allocation applies to the entire family in GI1.

## 3. Simultaneous cycle flips shrink the family exactly

Choose any collection $`\mathcal F`$ of cycle components of $`J_A`$.
On each cycle choose an order

```math
a_1,b_1,a_2,b_2,\ldots,a_k,b_k,
```

where the $`a_i`$ are selected and the $`b_i`$ unselected. In the outward
representatives $`f=2x-3`$, add one modulo five along this order, and take
the representatives $`\{-3,-1,1,3\}`$ again. Every current remains nonzero.

On the perfect matching $`M=\{a_i b_i\}`$, allocation in the selected-to-
unselected order changes from $`(0,3)`$ to $`(3,0)`$. On the other perfect
matching $`N=\{b_i a_{i+1}\}`$, allocation in that order changes from
$`(3,0)`$ to $`(1,2)`$. Thus each old selected cycle vertex gains five
units and each old unselected cycle vertex loses five. All cycle colours
flip. Since the cycles are balanced and vertex-disjoint, the result is a
bisection $`A'`$ with

```math
\sum_{e\ni v}x'(e,v)=d_{A'}(v)+\mathbf1[v=p]-\mathbf1[v=q].  \tag{GI4}
```

This includes the poles: if they lie on chosen cycles, their totals change
as $`3\to8`$ or $`6\to1`$, retaining the same corrections. Summing GI4
over arbitrary shores shows $`\sigma_{A'}\ge-1`$. The entire simultaneous
operation uses one old allocation and one fixed pair of poles.

The new negative family is exactly

```math
\mathcal B(A')=
\left\{S\in\mathcal B(A):
\delta_G(S)\cap E(\Gamma)=\varnothing
\text{ for every }\Gamma\in\mathcal F\right\}.              \tag{GI5}
```

To prove the nontrivial inclusion, let $`T`$ be new negative. GI4 forces
$`p\in T,q\notin T`$ and zero allocation into $`T`$ along its boundary.
Each $`N`$ edge has positive allocation at both ends, so $`T`$ cannot
cut any of them. These edges form a perfect matching of the flipped
vertices, pairing one old selected with one old unselected vertex.
Consequently the number of selected vertices in $`T`$ is unchanged:

```math
\sigma_A(T)=\sigma_{A'}(T)=-1.
```

Thus $`T`$ was already negative. It cannot cut an $`M`$ edge either.
The only endpoint with new allocation zero is its old unselected endpoint,
whereas an old negative shore has its selected endpoint inside. Therefore
$`T`$ cuts none of the chosen cycles.

Conversely, an old negative shore that cuts none of the chosen cycles
includes all or none of each cycle's vertices. Each cycle is balanced,
so the shore's selected count and residual are unchanged. It remains
negative. This proves both inclusions in GI5.

No negative shore is created. If $`\mathcal F`$ is nonempty, at least one
old negative shore is removed: an edge of a chosen cycle has a negative
witness by GI1. If every old negative shore were removed, the saved
balanced-valuation criterion would give a five-flow, contradicting the
assumed graph.

## 4. A global forest and its precise limitations

Apply the operation to **all** cycle components of $`J_A`$. By GI5,
$`J_{A'}`$ is a subgraph of $`J_A`$, and none of the chosen cycle edges
remains. It is therefore a subgraph of the old path components, hence
a linear forest. In the assumed connected counterexample this forest is
nonempty: $`\mathcal B(A')`$ is nonempty, every negative shore is nonempty
and proper, and its cut is nonempty in $`G`$.

This is one grouped operation. It does not require enumerating graph
cases or iterating through all shores to prove existence. Equivalently,
choose $`A`$ minimizing $`|\mathcal B(A)|`$ over the finite nonempty
unit-defect class. A cycle of $`J_A`$ would strictly reduce that potential,
so every such minimizer has globally acyclic $`J_A`$.

One may next minimize monochromatic edges within these first-objective
minimizers. That differs from the optimization in
[the bounded-support-path theorem](BOUNDED-SUPPORT-PATHS.md): its competitors
must preserve the first objective before its inequalities can be used here.
The cycle flip is not asserted to decrease the monochromatic count. For its
vertex set $`X`$, its exact cost is still

```math
m(A')-m(A)=|\delta_G(X)|-2m_A(\delta_G(X)).
```

The conclusion controls negative-family inclusion. It bounds neither the
number nor the orders of the remaining interface paths, the orders of the
regions they separate, or $`|V(G)|`$. Contracting those regions can create
cycles in the quotient even though the physical interface is a forest.
No quotient-tree or finite-core assertion follows.

The [middle-pair and splice analysis](MIDDLE-PAIR-SPLICE-RESPONSES.md)
identifies opposite-colour degree-two pairs inside the middle region. Their
two cross splices retain a shared unit-defect allocation, with an exact
common negative family and disjoint exceptional sectors. Relating those
charged witnesses to a zero-divergence flow remains open.

## 5. Saturated cycles force interface edges to be bridges

Keep one corrected allocation GI3 and its fixed poles. Let $`D_x`$ contain
the arc $`v\to w`$ exactly when $`x(v,vw)>0`$. The
[positive-allocation identity](MIDDLE-BRIDGE-PATH-COMPRESSION.md#1-positive-allocation-reachability-identifies-the-middle-atoms)
is

```math
\sum_{\substack{e\in\delta_G(S)\\v\in e\cap S}}x(v,e)
=\sigma_A(S)+\mathbf1_{p\in S}-\mathbf1_{q\in S}. \tag{GI6}
```

Thus negative shores are exactly the sets closed under outgoing arcs of
$`D_x`$ that contain $`p`$ and omit $`q`$. This description continues to
hold after an update retaining the same corrections, even when a pole
changes colour. The permitted pole totals are $`\{3,8\}`$ at $`p`$ and
$`\{1,6\}`$ at $`q`$; the initial convention $`p\in A,q\notin A`$
must not be imposed again without checking it.

Let $`S_x`$ be the entire undirected graph of saturated physical edges,
whose allocations are $`\{0,3\}`$. An ordinary vertex has degree at most
two in $`S_x`$: three multiples of three cannot sum to two or seven.
A pole can have degree three. Its saturated edges need not be bichromatic
or have allocation zero at a selected endpoint; retain these edges too.

Traverse any physical simple cycle of $`S_x`$ in either direction and
add one modulo five. On a traversed edge with tail allocation zero the
tail becomes three; on one with tail allocation three it becomes one.
Every new tail allocation is positive, so the complete forward cycle is
directed in $`D_{x'}`$. The only old positive arc lost on an updated edge
is the reverse arc of a zero-tail traversal. The rest of the forward
cycle supplies a directed bypass for that lost arc. All other old arcs
are retained. Therefore every old directed path is simulated by a new
directed walk with the same ends.

The cycle operation changes each vertex total by zero or $`\pm5`$ and
keeps it between zero and nine. Ordinary totals consequently stay in
$`\{2,7\}`$, and the poles retain their permitted pairs above. Summing
the totals gives a new bisection satisfying GI4. This includes cycles
through poles, with no matching assumption about their flipped vertices.

Every new closed set is old closed, so GI6 gives
$`\mathcal B(A')\subseteq\mathcal B(A)`$. An old negative shore cutting
the cycle had inside allocation zero on a cut edge; the update makes it
three at a zero-tail traversal or two at a three-tail traversal's head.
It is no longer negative. If an old negative shore cuts no updated edge,
its boundary allocations stay zero and it retains the same pole membership.
It remains negative. For a collection $`\mathcal F`$ of vertex-disjoint
saturated cycles, the same simultaneous proof gives

```math
\mathcal B(A')=\{S\in\mathcal B(A):
\delta_G(S)\cap E(\Gamma)=\varnothing\text{ for all }\Gamma\in\mathcal F\}.
\tag{GI7}
```

Unlike GI5, the cycles need not lie in $`J_A`$ and may include exceptional
saturated incidences at the poles. A formal two-arc walk traversing one
physical edge twice is not a cycle used in this argument.

At a minimum of $`|\mathcal B(A)|`$ over **all** unit-defect bisections,
for every corrected allocation one therefore has

```math
\text{every edge of }J_A\text{ is a bridge in }S_x. \tag{GI8}
```

If such an edge lay on a saturated cycle, its old negative witness would
be removed by GI7 without creating any new shore. This contradicts the
objective. An edge on no cycle is a bridge in its component. The conclusion
includes pole-incident interface edges. Cycles of $`S_x`$ may still lie
entirely within regions of constant negative profile; minimizing the family
alone does not exclude them.

## 6. A reachability certificate for general cycle packets

For $`f=2x-3`$, let $`D_+`$ permit increment-one traversals exactly when
their tail allocation is not one. Choose a vertex-simple directed cycle,
or a collection of vertex-disjoint such cycles, in $`D_+`$. Each physical
edge is used at most once. The tail transitions and their classes are

```math
M:0\longmapsto3,\qquad L:2\longmapsto0,\qquad N:3\longmapsto1.
\tag{GI9}
```

The head changes by the opposite amount. At every cycle vertex the total
change is the outgoing tail change minus the incoming tail change, both
in $`\{3,-2\}`$. It is zero or $`\pm5`$, so the same total argument
again gives GI4 and a unit-defect bisection, including cycles through poles.
The classes $`M,L,N`$ are defined by this traversal. Consecutive $`M`$
edges at a pole are allowed; no global wrap-edge matching is assumed.

Every lost or added positive-allocation arc is explicit:

- $`M`$ loses its old reverse arc and gains its traversal arc;
- $`L`$ loses its traversal arc and retains its reverse;
- $`N`$ retains its traversal arc and gains its reverse.

All untouched arcs remain. Suppose that **each lost $`L`$ traversal
$`u\to v`$ has a directed $`u`$-to-$`v`$ bypass in the final
$`D_{x'}`$**, after all chosen cycles are updated. These bypasses may
share edges and vertices or use other cycle components. They are
reachability witnesses, not extra flow augmentations.

Each cycle can then be followed forward in $`D_{x'}`$, replacing missing
$`L`$ arcs by their bypasses. The rest of that forward cycle bypasses
the lost reverse arc of every $`M`$ edge. Every old arc is consequently
retained or simulated, giving

```math
\mathop{\mathrm{Reach}}(D_x)\subseteq
\mathop{\mathrm{Reach}}(D_{x'}),
\qquad \mathcal B(A')\subseteq\mathcal B(A), \tag{GI10}
```

where $`\mathop{\mathrm{Reach}}`$ denotes the directed reachability
relation. If a chosen cycle traverses an edge of $`J_A`$, containment of
families is strict: that edge is saturated, and its old witness's inside
allocation becomes two or three. In the assumed counterexample the new
family is still nonempty; otherwise the saved balanced-valuation criterion
would give a nowhere-zero five-flow.

Thus no cycle packet crossing $`J_A`$ can satisfy this simultaneous
bypass condition at a family minimum. The condition is sufficient, not
claimed necessary. Failure of one bypass does not by itself prove that
a new negative shore appears.

## 7. New negative shores witness the obstructing flexible losses

Let $`T`$ be negative after a general cycle packet. By GI6 it contains
$`p`$, omits $`q`$, and is closed under the new outgoing arcs. On each
updated cycle it can enter only through an $`M`$ edge and exit only
through an $`L`$ edge. An $`N`$ edge has positive new allocation at both
ends and cannot cross its cut. Entries and exits agree on each cycle.
Let $`j_T`$ be the total number of its $`L`$ exits.

The old inside allocations are three on $`M`$ entries, two on $`L`$
exits, and zero on untouched cut edges. Therefore

```math
\sigma_A(T)=5j_T-1. \tag{GI11}
```

If $`j_T=0`$, the shore was already negative and cuts no updated cycle.
Every genuinely new negative shore has $`j_T\ge1`$ and cuts a lost
$`L`$ arc $`u\to v`$ with $`u\in T,v\notin T`$. Its closedness
proves that this arc has no directed bypass in $`D_{x'}`$.

At a family minimum, a packet crossing $`J_A`$ removes an old witness
and must create some new shore to avoid decreasing the objective. Thus
one of its failed bypasses is witnessed by an actual new negative shore.
The remaining task is to force a qualifying packet or compare these
new shores to those removed. No packet-existence theorem, uniform bound
on the forced regions and middle branching parameters, or graph-response
replacement is established here. Fixed-colour allocation circulations
alone leave the negative-profile regions unchanged.

## 8. The flexible graph is a forest at a joint minimum

For an admissible quadruple $`(A,p,q,x)`$ satisfying GI4, let
$`F_x`$ be the undirected physical edges with allocations $`\{1,2\}`$.
Choose a quadruple minimizing lexicographically

```math
                         (|\mathcal B(A)|,|F_x|). \tag{GI12}
```

These finite choices are nonempty. The saved corrected-allocation lemma
supplies some distinct poles for every unit-defect bisection. Thus the
first objective is still the minimum over **all** such bisections, not
over the witnesses for a prescribed pair. The second objective then
minimizes over their corrected allocations and pole choices. The proof
below also works after fixing any first-objective minimizer and its poles,
and minimizing only over allocations with those fixed demands.

Suppose $`F_x`$ contains a physical simple cycle. Traverse it once,
subtracting one from every tail allocation and adding one to its head.
All new allocations remain between zero and three. Each cycle vertex
loses one at one incidence and gains one at another, so its total is
unchanged. This preserves $`A`$ and both pole corrections literally.

An edge with old tail allocation one becomes saturated; one with old
tail allocation two remains flexible. At least one of the former must
occur. Otherwise each cycle vertex has its two cycle allocations summing
to three. At an ordinary vertex the third allocation would be minus one
or four, since its total is two or seven. This is impossible, and a simple
cycle of the original simple graph has at least three vertices, so it
cannot consist only of the two poles. The circulation strictly decreases
$`|F_x|`$ without changing the first objective. Consequently $`F_x`$
is a forest.

Every ordinary vertex has flexible degree one or two. Degree zero would
make its total a multiple of three; degree three would put the total
between three and six. Neither is two or seven. Only $`p,q`$ can have
flexible degree zero or three, so only they can be branching vertices of
this forest. Their allowed totals remain $`\{3,8\}`$ and $`\{1,6\}`$;
no additional colour convention at the poles is imposed.

This operation is an ordinary integer circulation, not the modulo-five
update GI9. It changes no negative shore and uses every physical cycle
edge once. A formal two-arc walk on one flexible edge is not an allowed
cycle.

## 9. An undirected closure test supplies the final bypasses

The [pole-transport continuation](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md)
uses the full minimum in GI12, including pole positions, to remove the
remaining flexible branching: each pole component is isolated or a
single monochromatic edge. For any legal packet its union $`F\cup N`$
then has maximum degree two even at the poles. The criterion below still
applies under the weaker fixed-pole assumptions.

Start from GI12 and take a vertex-disjoint packet of physical simple
directed $`D_+`$ cycles as in Section 6. Retain its traversal classes
$`M,L,N`$. The entire updated flexible graph is exactly

```math
                         F_{x'}=(F_x\setminus L)\cup N. \tag{GI13}
```

Indeed $`M`$ edges remain saturated, $`L`$ edges become saturated,
$`N`$ edges become flexible, and untouched edges do not change class.
Every edge of $`F_{x'}`$ has both directions in the final $`D_{x'}`$.

Suppose every $`L`$ edge has its endpoints in the same connected
component of $`(V(G),F_{x'})`$. A connecting path can be traversed in
the required direction in $`D_{x'}`$. These paths supply all lost
$`L`$-arc bypasses in GI10. They may overlap or use $`N`$ edges supplied
by other cycles; they are witnesses checked after the complete update.
All old reachability is therefore simulated, and the negative family
shrinks strictly if the packet uses any edge of $`J_A`$.

Writing $`r`$ for ordinary graphic rank on the fixed vertex set, the
condition is equivalently

```math
                         r(F_{x'}\cup L)=r(F_{x'}). \tag{GI14}
```

There is a direct forest test. Delete $`L`$ from $`F_x`$, contract
each remaining flexible-tree component, and retain each $`N`$ edge
with its actual two component endpoints. Every $`L`$ edge originally
joins distinct components, since $`F_x`$ is a forest. GI14 asks that
each such pair be joined by the retained $`N`$ edges. Loops among
those edges do not connect different components.

No pole or orientation hypothesis is lost in this test. Bidirectionality
is used only for the final flexible edges, and the packet must still be
legal under GI9. A family minimum therefore admits no packet crossing
$`J_A`$ that satisfies GI14. This is a sufficient certificate, not
a proof that the two path decompositions force one. Failure of the
undirected test need not create a new negative shore: a directed bypass
can also use saturated edges. When a genuinely new negative shore occurs,
its necessary obstruction remains GI11. No remaining core parameter is
bounded by this continuation.

The [flexible-leaf continuation](FLEXIBLE-LEAF-PACKET-CERTIFICATE.md)
gives an exact componentwise test: away from at most two pole components,
no flexible loss may lie in a path, and a connector cycle may contain at
most one loss. Such a cycle meeting the negative interface must contain
odd flexible paths of both leaf colours. This restricts a qualifying
packet without proving its existence. The
[matching projection](LEAF-MATCHING-BARRIERS.md) characterizes its
undirected connector cycles by allowed perfect-matching edges and gives
an exact Tutte-barrier boundary ledger. Omitted saturated crossings,
pole-free no-loss paths and directed packet completion remain open.

## Written-proof review

On November 30, 2026, the coordinating researcher and independent three-flow
researcher passed the complete actual GI1–GI5 draft. Their checks covered
the intersection/union witnesses, shared integral allocation, pole cases,
both inclusions in the exact family equality, simultaneous cycle removal
and the distinct optimization objectives. Both also checked the nonempty
forest consequence in the counterexample class. Both then passed the
complete saved proof and its MP/README navigation at the reviewed file
hashes. The final change only records those review receipts. No graph
census, numerical test or formal verification is claimed.

The coordinating and independent three-flow reviewers passed the complete
actual saturated-cycle and bypass draft, including every pole case, the
reachability simulation and the new-shore residual formula. Both then passed
the complete saved Sections 5–7, the revised lead and README navigation at
the reviewed file hashes. Scoped Markdown, local targets, control bytes and
whitespace checks passed. The final change records those review receipts
only. No numerical or formal verification was used.

The coordinating and independent three-flow reviewers also read and
passed the complete actual joint-minimum and flexible-closure proof.
Their checks included the ordinary circulation at poles, the necessary
ordinary cycle vertex, the exact flexible-edge update and simultaneous
final bypasses. Both then passed the actual saved Sections 8–9, revised
lead and README navigation at the reviewed file hashes. Scoped Markdown,
local targets, control bytes, EOF and whitespace checks passed. The final
change records only these receipts. No numerical test or formal
verification is claimed.
