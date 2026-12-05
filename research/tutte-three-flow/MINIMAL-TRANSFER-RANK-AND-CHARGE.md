# Minimal transfer supports: compressed rank and original incidence charge

**Reviewed partial research, December 1, 2026.** A closest opposite branch
state has a connected transfer support. After suppressing its neutral
path vertices, the incidence rank depends only on the changed selected
vertices. A binary zero-sum bound controls its branching and cycle rank,
and forces a quantitative number of unused original incidences.
The actual original private rows and cut profile further give a lower
bound on the rank of connections supplied by those unused edges. If
there are $`2k`$ changed vertices and $`z`$ neutral path vertices,
that attachment rank is at least $`\lceil(5k+6z)/8\rceil`$.

The source is the [actual closest opposite state](INTERNAL-RELEASE-AND-SELECTED-TRANSFER.md#9-a-closest-opposite-state-gives-one-connected-transfer-core),
with its [original physical path model](INTERNAL-RELEASE-AND-SELECTED-TRANSFER.md#3-literal-recursive-compression-after-the-release)
and the [original owner table](ORIGINAL-MINIMUM-AND-TWO-STATE-COMPRESSION.md#1-the-global-lift-and-every-poleowner-case).
This is not a statement about an arbitrary affine critical core. It does
not bound the number of changed vertices or the original graph order.

## 1. Exact physical source

Write $`G`$ for the original graph, $`O=M\cup N`$ for its seven owners,
and $`D`$ for the original corrected orientation **before** the common
singleton-shore replacement. The branch $`B`$ contains neither original
pole. Expand every comparison edge used below into its recorded original
directed path. Different such paths have disjoint interiors and distinct
physical edges.

The closest opposite state supplies a binary-null-free changed support
$`J`$: no nonempty subset has divergence zero in $`\mathbb F_3`$ at every
original vertex. Subdivision preserves this property, since at a path
interior any null subset must use both incident path edges or neither.
Choose the [DT8 transfer core](INTERNAL-RELEASE-AND-SELECTED-TRANSFER.md#7-the-complete-three-unit-maximum-flow-cut-family)
$`F\subseteq J`$, with changed sets $`P,Q`$,
$`|P|=|Q|=k\ge1`$, and distinct deficient endpoints
$`p\in P,q\in Q`$. In the original graph its **integer** divergence is

```math
\mathop{\mathrm{div}}_F=3(\mathbf1_P-\mathbf1_Q)-e_p+e_q.\tag{DC1}
```

All other physical incidences remain recorded. In particular vertices
outside $`F`$, unused edges inside $`V(F)`$, and edges crossing $`V(F)`$
are not deleted. The original path interiors are not extra members of
$`P`$ or $`Q`$: their selected bits are unchanged in the exact physical
fiber. The core is connected and contains $`P\cup Q`$ by DT12. These are
source premises, not consequences of an unweighted reduced graph.

## 2. Suppression uses the original minority bound

Put $`W=P\cup Q`$. At every original nonpole, LG3 gives the **full**
outdegree table

```math
\text{ordinary}:1\text{ or }4;\qquad
M:1\text{ or }4;\qquad N:0\text{ or }3,
```

at physical degrees five, four, four respectively. Hence
$`\min(\mathop{\mathrm{indeg}},\mathop{\mathrm{outdeg}})\le1`$.
The branch excludes both original poles, so this holds at every
$`F`$ vertex. For $`v\in V(F)\setminus W`$, DC1 gives equal
$`F`$-indegree and $`F`$-outdegree. Both must be one. Thus these
vertices have degree **exactly two** in $`F`$. A balanced degree-four
Steiner vertex is impossible here because it would require two incoming
and two outgoing original incidences. This reasoning is not available for
an arbitrary affine reference lacking LG3. **DC2**

Suppress every such directed path. The resulting directed multigraph
$`L`$ has vertex set $`W`$ and connected underlying graph. Parallel paths
remain separate labelled edges, with their complete original expansions.
There is no loop: a directed path returning to its own endpoint would
give a nonempty directed cycle, hence a binary-null subset of $`J`$.
Every binary null subset in $`L`$ expands to one in $`F`$, so $`L`$ is
binary-null-free. Conversely a binary null subset of $`F`$ is constant
along each suppressed path. **DC3**

At $`P\setminus\{p\}`$, the $`L`$-indegree is zero or one and the
$`L`$-outdegree is respectively three or four. At $`p`$ these pairs
are $`(0,2)`$ or $`(1,3)`$. At $`Q\setminus\{q\}`$ reverse these
pairs; at $`q`$ use $`(2,0)`$ or $`(3,1)`$. Define $`t_v`$ to be
the minority degree, zero or one, and $`t=\sum_{v\in W}t_v`$.
Some owner cases disallow the value one; none adds a case. Consequently

```math
\deg_L(v)=3+2t_v-\mathbf1[v\in\{p,q\}],\qquad
|E(L)|=3k-1+t.\tag{DC4}
```

## 3. A self-contained binary zero-sum bound

Let $`c_1,\ldots,c_m`$ lie in an $`r`$-dimensional vector space
$`V`$ over $`\mathbb F_3`$. Suppose their only binary zero-sum
subset is empty. In the group algebra $`\mathbb F_3[V]`$, choose
a basis and put $`u_i=X^{e_i}-1`$. Then

```math
\mathbb F_3[V]\cong
\mathbb F_3[u_1,\ldots,u_r]/(u_1^3,\ldots,u_r^3).
```

Every $`1-X^{c_i}`$ is in the augmentation ideal
$`I=(u_1,\ldots,u_r)`$, and $`I^{2r+1}=0`$. The identity
coefficient of $`\prod_i(1-X^{c_i})`$ is one: in its subset expansion
only the empty subset has exponent zero. Thus the product is nonzero and

```math
m\le2r.\tag{DC5}
```

This proves the needed Davenport bound directly; no classification of
extremal zero-sum sequences is imported. For an edge subset $`E'`$ of
$`L`$ its incidence-column rank is $`|V(E')|-c(E')`$, where $`c`$
counts its nontrivial connected components. This follows by choosing a
spanning forest; its incidence columns are independent and span all edge
columns of each component over $`\mathbb F_3`$. Hereditary null-freeness
therefore gives

```math
|E'|\le2\bigl(|V(E')|-c(E')\bigr)
\qquad\text{for every }E'\subseteq E(L).\tag{DC6}
```

In particular $`|E(L)|\le4k-2`$. Comparing with DC4 yields

```math
t\le k-1,\qquad |\{v\in W:t_v=0\}|\ge k+1,\qquad
h(L)=|E(L)|-|W|+1=k+t\le2k-1.\tag{DC7}
```

Suppression is essential: the rank in DC7 depends only on the changed
selected vertices, not on arbitrarily many neutral path interiors.

## 4. The atomic completion and all proper subgraphs

Add one **formal** edge $`e_*:p\to q`$ to $`L`$, retaining it
separately from all physical paths even if it is parallel to one. Call
the resulting multigraph $`H`$. Its complete binary edge set has
divergence zero modulo three. A proper nonempty binary-null subset
avoiding $`e_*`$ contradicts DC3. One containing $`e_*`$ has a
nonempty null complement contained in $`L`$, also impossible. Thus the
only binary-null subsets of $`H`$ are empty and the whole edge set.
**DC8**

Equivalently, $`H`$ has precisely two nowhere-zero $`\mathbb F_3`$
flows in these edge coordinates, the constant assignments one and minus
one. Indeed any such assignment is $`1+\mathbf1_S`$ for a binary
subset $`S`$, and conservation says $`S`$ is null. Conversely these
two constant assignments are conserved. This equivalence concerns the
labelled compressed multigraph, not the entire original $`G`$.

Every proper edge subset $`E'\subsetneq E(H)`$ satisfies DC6.
In particular, for every nonempty proper vertex subset $`T\subsetneq W`$,
let $`c_T`$ be the number of components of the induced graph $`H[T]`$,
counting isolated vertices, and let $`t(T)=\sum_{v\in T}t_v`$.
DC5 applied component by component gives

```math
\begin{aligned}
e_H(T)&\le2(|T|-c_T),
\\ |\delta_H(T)|&=3|T|+2t(T)-2e_H(T)
\ge2t(T)-|T|+4c_T.
\end{aligned}\tag{DC9}
```

This is one simultaneous inequality for every shore of the same atomic
completion. It neither substitutes its cut for the physical $`G`$ cut
nor claims that the formal edge has an original realization.

## 5. Selected-direction and original-incidence ledgers

In $`H`$ let $`a,b,c`$ count arcs $`P\to P`$, $`Q\to Q`$,
$`Q\to P`$ respectively. Summing the minority degrees at $`P`$ and
$`Q`$ gives $`a+b+2c=t\le k-1`$. Summing the integer divergence
three on $`P`$ gives exactly

```math
e_H(P\to Q)=3k+c.\tag{DC10}
```

Thus at most $`k-1`$ suppressed edges fail to run from $`P`$ to
$`Q`$; more than three quarters of all $`H`$ edges run in that
direction. In $`L`$ the same statements hold with $`3k-1+c`$ in
place of $`3k+c`$, since only $`e_*`$ was added. These edges
represent directed original paths; a path may have many neutral vertices,
so DC10 does not count direct original adjacencies.

Let $`z=|V(F)\setminus W|`$, $`o_W=|W\cap O|`$ and
$`o_K=|V(F)\cap O|`$. Suppression gives
$`|E(F)|=|E(L)|+z`$. For any vertex set $`S`$, count unused original
incidences at $`S`$, one per endpoint at $`S`$ of every physical
edge outside $`F`$. Then

```math
I_W=\sum_{v\in W}\bigl(\deg_G(v)-\deg_F(v)\bigr)
=4k+2-2t-o_W\ge2k+4-o_W,\tag{DC11}
```

```math
I_K=\sum_{v\in V(F)}\bigl(\deg_G(v)-\deg_F(v)\bigr)
=4k+3z+2-2t-o_K\ge2k+3z+4-o_K.\tag{DC12}
```

At an ordinary minimal-degree changed vertex other than $`p,q`$, the
two unused incidences are exactly one incoming and one outgoing in
$`D`$. At an ordinary maximal-degree changed vertex there are none.
The deficient endpoints and all owners are counted by DC11 without
imposing that two-incidence profile on them.

Writing $`K=V(F)`$, the full physical identity is

```math
I_K=2|E(G[K])\setminus E(F)|+|\delta_G(K)|.
```

Since $`o_K\le7`$, DC12 gives in particular

```math
2|E(G[K])\setminus E(F)|+|\delta_G(K)|\ge2k+3z-3.\tag{DC13}
```

The unchanged internal edges have coefficient **two**. They cannot be
silently charged to the exterior cut, or discarded as unused ports.
Similarly, $`I_W`$ counts unused edges from $`W`$ to neutral core
vertices as well as all other unused incidences; no induced-core assumption
is made.

## 6. Exact strength and remaining forcing gate

The bounds control the entire minimal transfer support at once. At least
$`k+1`$ of its $`2k`$ changed vertices have minimal used degree;
the compressed cycle rank is at most $`2k-1`$; every proper shore has
DC9; and the original support must retain the attachments in DC11–13.
Every statement holds for each DT8 exceptional pair in the closest-state
rectangle, with its own chosen $`F`$.

These inequalities do not bound $`k`$. For example a connected cubic
bipartite graph oriented from one class to the other is binary-atomic:
at a cubic source or sink a null subset uses either all three edges or
none, and connectivity propagates that choice. Deleting one edge yields
a null-free source of the displayed deficient-endpoint form, with
$`t=0`$. This is only a diagnostic for the algebraic support hypotheses,
not an assertion that such a graph realizes the actual critical seven-owner
source, its full fixed exterior, or its original weak minimum.

To force the original graph, one must control the original unused
incidences or the simultaneous family of actual pair returns. In
particular DC13 alone does not compare the shared exterior $`\sigma`$,
original negative-family counts, or the energy in CF/JR. No source
minimum is changed in this proof and no unconditional graph-order theorem
is claimed.

## 7. The original pair rows and their three-defect midpoint

Keep the original seven-owner graph $`G`$ and absent boundary
$`\beta=\mathbf1_M-\mathbf1_N`$. Every original edge $`f`$ has an
[actual affine private row](ANCHORED-PRIVATE-PAIR-RESPONSES.md#1-every-physical-edge-has-an-affine-private-witness)
$`\phi_f`$, zero only on $`f`$. Keep the physically expanded
DT/JR core $`F`$, its changed sets $`P,Q`$, $`|P|=|Q|=k\ge1`$,
and distinct deficient vertices $`p\in P,q\in Q`$. Let $`b`$ be
JR's third port endpoint, distinct from both $`p,q`$. The two
original nowhere-zero pair rows $`\alpha_0,\alpha_1`$ agree on
every edge outside $`F`$ and are opposite on $`F`$. Their
[exact boundaries](INTERNAL-RELEASE-AND-SELECTED-TRANSFER.md#11-exact-cancellation-for-each-sign-of-the-unchanged-port)
are

```math
\partial\alpha_0=\beta+c(e_p-e_b),\qquad
\partial\alpha_1=\beta+c(e_q-e_b),\qquad c\in\{1,-1\},\tag{CQ1}
```

after interchanging the two rows when necessary. Here $`c`$ is
the unchanged-port sign. This is JR4 or JR6 with its literal common
exterior. The selected sets and original potentials are not changed.

All calculations in this section are over $`\mathbb F_3`$. Define

```math
m=(\alpha_0+\alpha_1)/2=-\alpha_0-\alpha_1,\qquad
\zeta=e_p+e_q+e_b.
```

Two nonzero $`\mathbb F_3`$ currents are equal or opposite, so

```math
m|_F=0,\qquad m(e)=\alpha_0(e)\ne0\ (e\notin F),\qquad
\partial m=\beta-c\zeta.\tag{CQ2}
```

The midpoint has exactly the three equal-sign defects displayed in
CQ2. It is not a $`\beta`$-solution. No interpolation that silently
removes these defects is used.

The core lies in a branch excluding the old original poles. Hence
$`F`$ is a proper edge subset of connected $`G`$. Fix one original
index $`g\notin F`$. Its private row supplies a fully nonzero
restriction below.

## 8. One affine cographic code for every edge subset

Fix any nonempty $`K\subseteq E(F)`$. Let
$`C_1,\ldots,C_{c_K}`$ be the connected components of the spanning
graph $`G\setminus K`$, retaining isolated vertices. Contract each
$`C_i`$ and retain all $`K`$ edges, including loops and parallel
edges. Call the resulting connected multigraph $`Q_K`$. Each
labelled retained edge is an original physical edge.

Sum CQ2 over $`C_i`$. Every internal edge cancels, and every
crossing edge belongs to $`K`$, where $`m`$ is zero. Its pushed
original boundary is therefore

```math
\beta_K(C_i)=\beta(C_i)=c\,|C_i\cap\{p,q,b\}|
\quad\text{in }\mathbb F_3.\tag{CQ3}
```

The support size $`s_K`$ of $`\beta_K`$ is zero, two or three,
according as the three marks lie in one, two or three components.
This also retains the original owner constraint

```math
|C_i\cap M|-|C_i\cap N|
\equiv c\,|C_i\cap\{p,q,b\}|\pmod3.\tag{CQ4}
```

No owner-free or pole-free premise is imposed on these components.

For every $`f\in K`$, restrict the actual original $`\phi_f`$
to $`K`$. Summing its equations over the components gives an affine
flow on $`Q_K`$ with boundary $`\beta_K`$ and unique zero at
$`f`$. Restricting $`\phi_g`$ gives an affine flow of the same
boundary that is nonzero on every $`K`$ edge. Thus one actual
quotient simultaneously has a full-support affine row and every
single-zero affine row. No new score maximum or assumption on their
values outside $`K`$ is needed. **CQ5**

## 9. Restriction rank and all private cut constraints

Let $`\mathcal C(G)=\ker\partial`$ be the original cycle space.
Its restriction to $`K`$ is exactly $`\mathcal C(Q_K)`$. One
inclusion follows by summing over components. Conversely prescribe a
circulation on $`Q_K`$. On each $`C_i`$ the required correction
has total zero; route it on a spanning tree of
$`(G\setminus K)[C_i]`$. No already prescribed $`K`$ edge is
used for a correction. These corrections extend the prescribed values
to a circulation on the whole original graph.

The kernel is $`\mathcal C(G\setminus K)`$. Hence

```math
r(K):=\dim\{h|_K:h\in\mathcal C(G)\}
=b_1(G)-b_1(G\setminus K)=|K|-c_K+1.\tag{CQ6}
```

Loops remain one-dimensional cycle coordinates. All affine restrictions
in CQ5 lie in a single translate of this space; their differences do
not change the source space.

The quotient has no bridge. If $`f`$ were its unique crossing edge
at some shore, the $`f`$-private row would force the shore's
$`\beta_K`$ sum to be zero, while the full-support row would force
it to be nonzero. Every two-edge cut has nonzero $`\beta_K`$ sum:
choose a private index on that cut, leaving one nonzero term. These
statements hold for the entire cut system, including $`|K|=1`$.
**CQ7**

Suppose $`c_K\ge2`$ and let $`\ell_K`$ count quotient loops.
Every vertex has at least two nonloop incidences; one with
$`\beta_K=0`$ has at least three, by CQ7. Thus

```math
3c_K-s_K\le2(|K|-\ell_K),\qquad
r(K)\ge1+\left\lceil\frac{|K|+2\ell_K-s_K}{3}\right\rceil.
\tag{CQ8}
```

If $`c_K=1`$, then $`r(K)=|K|`$. In particular
$`r(K)\ge\lceil|K|/3\rceil`$ for every nonempty $`K`$. This
consequence uses the actual private rows, retaining the three-defect
boundary. The original cut profile strengthens it next.

## 10. The original cut profile strengthens every quotient rank

The original graph has degree five at ordinary vertices and degree
four at its seven owners $`O=M\cup N`$. Its
[proved EC3 cut profile](GAMMA-BOUNDARY-RIGIDITY.md#7-the-strengthened-cut-profile)
states

```math
|\delta_G(T)|+|T\cap O|\ge8\tag{CQ9}
```

whenever $`T`$ and its complement both contain at least two vertices.
Singleton cuts retain their exact original degrees. This is a theorem
about original $`G`$, not a substituted reduced-source assertion.

Assume $`c_K\ge3`$ and let $`u_K`$ count singleton components
of $`G\setminus K`$. The complement of each nonsingleton component
contains at least two vertices, so CQ9 applies. Each singleton has
exact cut degree $`5-|C_i\cap O|`$. Sum over all components,
whose owner counts sum to exactly seven:

```math
8c_K-3u_K-7\le2(|K|-\ell_K),\qquad
8r(K)\ge6|K|+2\ell_K-3u_K+1.\tag{CQ10}
```

This simultaneous all-subset cographic rank bound counts every physical
crossing edge twice and retains every loop in CQ6. Its improvement over
CQ8 comes from EC3, not an assumed general private-row theorem.

## 11. Independent attachment directions of the minimal transfer

Set $`K=E(F)`$, $`V_F=V(F)`$ and
$`z=|V_F\setminus(P\cup Q)|`$. Let $`t`$ count the larger-degree
changed vertices in DC4. The proved DC bounds are

```math
|V_F|=2k+z,\qquad |E(F)|=3k-1+t+z,\qquad
h(F)=k+t,\qquad t\le k-1.\tag{CQ11}
```

Write $`c_F=c(G\setminus F)`$ and define the attachment rank

```math
a(F):=\dim\bigl(\mathcal C(G)|_F/\mathcal C(F)\bigr)
=r(F)-h(F)=|V_F|-c_F.
```

Here $`\mathcal C(F)`$ is the space of original circulations
supported in $`F`$, identified with its restriction. Every component
of $`G\setminus F`$ meets $`V_F`$: otherwise it would be a
component of connected $`G`$, since all deleted edges have both ends
in $`V_F`$. With $`n_i=|C_i\cap V_F|`$,

```math
a(F)=\sum_i(n_i-1).\tag{CQ12}
```

This counts independent connections among transfer vertices supplied
by unused original edges and paths. An outside cycle with zero
restriction to $`F`$ contributes nothing.

Every singleton component of $`G\setminus F`$ has all its original
incidences in $`F`$. Its degree is at least four, so DC2 excludes
a neutral vertex and DC4 excludes a minimal-degree changed vertex.
It must be one of the $`t`$ larger-degree changed vertices. Thus
$`u_F\le t`$.

For $`c_F\ge3`$, substitute CQ11 into CQ10, with
$`\ell=\ell_F`$:

```math
\begin{aligned}
8a(F)&\ge10k+6z-2t-3u_F-5+2\ell
\\ &\ge10k+6z-5t-5+2\ell
\\ &\ge5k+6z+2\ell.
\end{aligned}\tag{CQ13}
```

The coarse bound $`a(F)\ge\lceil(5k+6z)/8\rceil`$ also holds
when $`c_F\le2`$. For $`c_F=1`$ it follows from
$`a=2k+z-1`$, since $`11k+2z-8\ge0`$. For $`c_F=2,k\ge2`$,
$`8a-(5k+6z)=11k+2z-16\ge0`$. If $`c_F=2,k=1`$, DC7 gives
$`t=0`$, so neither component is a singleton. Applying EC3 to
both shores and summing their seven owner counts gives cut size at
least five. All these cut edges lie in $`F`$, while $`|F|=2+z`$,
so $`z\ge3`$. The same difference is then nonnegative. Uniformly,

```math
\boxed{\quad a(F)\ge\left\lceil\frac{5k+6z}{8}\right\rceil,\qquad
r(F)\ge k+t+\left\lceil\frac{5k+6z}{8}\right\rceil.\quad}
\tag{CQ14}
```

The loop-improved CQ13 is asserted only when $`c_F\ge3`$; it is
not extended to the one-component case.

## 12. What the original attachment bound establishes

A large cubic atomic completion or a long neutral subdivision cannot
occur in this source with bounded attachment rank in the original
graph. CQ14 forces at least $`5k/8+3z/4`$ independent attachment
directions. On each of the same cographic quotients, CQ3–5 retain the
exact three-mark affine boundary and all original private rows. CQ4
constrains the owners in every unused component.

There is no upper bound on $`a(F)`$ here. Nor does the proof control
the common exterior $`\sigma`$, original negative-family counts or
the sign of the energy change. The attachment rank may grow linearly
with the transfer, so CQ14 is not a finite-core or original-order
bound. No contraction changes the actual reference or assigns an
ordinary reduced-graph minimum.

## Written-proof review

The author, coordinating reviewer and five-flow reviewer independently
read and passed the complete DC1–13 scratch proof. The reviews reopened
the actual DT support and closest-state argument and the full LG
original owner/pole table, retaining the preceding complete IR/PS
physical-return audits. They checked every suppression and endpoint case,
the group-algebra proof, every proper-subgraph inequality, the directional
counts and both original incidence ledgers. No new external theorem is
imported. This is a written proof; no Lean or computational proof is claimed.

At the DC1–13 stage, the author, coordinating reviewer and five-flow
reviewer also read the entire saved proof and complete README navigation diff. The independent
saved-file reviews verified the exact hashes and all four dependency
headings, retaining the complete scratch-proof and source reviews above.
Only the review receipt changed before that package was finalized.

The author, coordinating reviewer and five-flow reviewer subsequently
read and passed the complete CQ1–14 scratch proof at
`04034ac464780fb18fc807e350c307d5c8f9cfa736302831c64c01fac3eb83d7`.
The source reviews reopened AP1's actual private witnesses, JR's two
original pair rows and full exterior, and the complete original EC3
cut proof, retaining the complete DC/LG/DT audits. They checked the
three-defect midpoint, all component and loop counts, owner sum seven,
the singleton bound and both small-component exceptions. No new
external theorem is imported. The author, coordinating reviewer and
five-flow reviewer also read the complete saved CQ addition, revised
lead and review section, and full README navigation diff. Both independent
saved reviews passed. The author and five-flow reviewer checked the
physical hashes and seven exact dependency headings; the complete
preceding DC review remains applicable and its proof body is unchanged.
Only this receipt paragraph changed after the saved passes.
