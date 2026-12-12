# Original owner charge and minimum-preserving two-state compression

**Reviewed partial research, December 1, 2026.** The original seven-owner graph supplies an exact degree, energy and reachability ledger for every physically lifted reference. On a fixed original selected set, an integral orientation exists precisely for poles in one reachable-set/ancestor-set rectangle. A singleton exterior response can then be removed at that same original minimum when the retained shore meets both sets.

More generally, a nontrivial three-edge support cut with both poles on the retained shore has an exterior response with one or two states. The two-state case is exactly one new labelled nonzero edge, with two complete physical branch realizations. This retains the original minimum as the **minimum of the objective evaluated after the recorded physical return**. It does not assert that the ordinary unweighted potential of the compressed graph has that minimum. No bound on accumulated charge, state weights, terminal core size or original graph order is proved.

Use the actual conditional source and [UB orientation/weak-class identities](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness), [TI prescribed-pole capacity and reachability argument](TIGHT-MIDDLE-ISLAND-REVERSAL.md#1-the-same-minimum-class-and-the-exact-boundary-hypothesis), [MF middle-first objective](MIDDLE-FIRST-RETAINED-TRANSFER.md#1-the-same-finite-weak-class-with-a-different-primary-objective), and [original physical energy](EXCESS-CORE-CUBIC-EXCHANGE.md#3-saturated-incidences-and-the-full-energy-change). The complete [AP private response](ANCHORED-PRIVATE-PAIR-RESPONSES.md#3-anchor-the-family-to-an-arbitrary-fixed-weak-orientation), [PE tied-pair source](PAIR-SUPPORTED-CRITICAL-RESTRICTION.md#9-the-pair-enlarged-source-and-its-literal-sign-choices), and [TC/MC/RA constrained response and physical return](THREE-CUT-CRITICAL-RESTRICTION.md#10-the-reusable-source-and-the-fixed-exterior-constraint) remain the source gates. All unused physical incidences remain recorded. No new external theorem is imported.

Sections 1–9 concern induced restrictions with a fixed exterior. Sections 10–15 also permit a new labelled comparison edge; its two nonzero states have complete recorded physical returns. A zero on that new edge is a private witness only in the compressed graph and is explicitly outside its physical branch interface.

[Sections 16–19](#16-the-physical-path-model-and-its-original-boundary) identify the additional condition for preserving every omitted selected bit: a directed path through the free internal support. Under that condition, every comparison edge is represented recursively by an internally disjoint original physical path. The original fixed-selected-set orientation fiber and its pole rectangle remain exact. Existence of the required path, or a bound on the zero-outgoing shores that obstruct it, is not proved.

The [internal-release continuation](INTERNAL-RELEASE-AND-SELECTED-TRANSFER.md) proves that the same two-state interface permits all internal comparison edges to vary, while unused crossing currents stay fixed. It strengthens the path criterion and gives a simultaneous selected-transfer packing with exactly one unit of three-unit-flow deficiency. A common exterior realizes its connected transfer core as the difference of two actual original pair references; the exact shared exterior cost remains uncontrolled, so no original minimum descent or order bound follows.

## 1. The global lift and every pole/owner case

Let $`\Gamma_0`$ be the original graph, with $`n_0`$ vertices and $`m_0`$ edges,
$`M`$ of size five, $`N`$ of size two, original boundary $`\beta_0=\beta_M`$ and
original degrees five off $`M\cup N`$ and four at the seven owners.
Put

```math
b_v=1-\mathbf1_N(v),\qquad c_v=1-\mathbf1_M(v),\qquad d_0(v)=3+b_v+c_v.\tag{LG1}
```

At any RA stage keep the actual induced graph $`\Gamma_0[H]`$ and its
recorded assignment $`\zeta`$ on ALL omitted physical edges. $`\zeta`$ is
nowhere zero and has the original $`\beta_0`$ divergence at every vertex
outside H. Its boundary push defines

```math
\beta_H=\beta_0|_H-\mathop{\mathrm{div}}_H(\zeta).
```

A current reference $`j_H`$ has divergence $`\beta_H+e_q-e_p`$, where p,q lie
in H. Thus its extension $`\widehat j=(j_H,\zeta)`$ is an ACTUAL nowhere-zero
assignment on $`\Gamma_0`$ of boundary $`\beta_0+e_q-e_p`$. This remains true
when $`j_H`$ is replaced by any current actual pair response: its pair
error determines the new poles, and $`\zeta`$ is left unchanged. Every
induced restriction records a new actual exterior at its deleted
vertices; composition retains exactly this global identity. **LG2**

Orient each original edge in its actual $`\widehat j`$ direction, with current
one. At nonpoles the complete outdegree table is

```math
\text{ordinary}:1\text{ or }4;\qquad M:1\text{ or }4;\qquad N:0\text{ or }3.
```

At p the table is respectively 2 or 5, 2, and 1 or 4. At q it is
respectively 0 or 3, 0 or 3, and 2. These follow by solving
$`2\mathop{\mathrm{out}}(v)-d_0(v)=\beta_0(v)+\mathbf1_q(v)-\mathbf1_p(v)`$ in $`\mathbb F_3`$ and retaining only the
integers between zero and $`d_0(v)`$. Therefore a UNIQUE original selected
set A satisfies the integer identity

```math
\mathop{\mathrm{out}}_{\widehat j}(v)=b_v+3\mathbf1_A(v)+\mathbf1_p(v)-\mathbf1_q(v).\tag{LG3}
```

For p in M, p is unselected; for q in N, q is selected. Those are
forced alternatives, not omitted owner exceptions. At all other pole
cases the two alternatives in the table correspond to the indicated
binary choice. In particular every ORIGINAL nonpole has at most one
minority-oriented incidence. Every restriction to its retained physical
edges also has $`\min(\mathop{\mathrm{indeg}},\mathop{\mathrm{outdeg}})\le1`$. This is a consequence of
the global lift and original degree/boundary data; it does not follow
for an arbitrary stand-alone affine RA source.

## 2. The original weak class remains the comparison class

Summing LG3 and using $`m_0=(5n_0-7)/2`$ and $`\sum_vb_v=n_0-2`$ gives

```math
|A|=(n_0-1)/2.
```

For every ORIGINAL shore Y, including any union crossing recorded
restriction boundaries, its residual is exactly

```math
\rho_A(Y)=\mathop{\mathrm{out}}_{\widehat j}(Y)-\mathbf1[p\in Y]+\mathbf1[q\in Y]\ge-1.\tag{LG4}
```

Hence A belongs to the same full original weak class as UB/MF. The
original $`\beta_0`$ is absent, so its negative family is nonempty. It is
exactly the family of $`\widehat j`$-closed sets containing p and avoiding q.
In particular p does not reach q, its intersection R is $`\mathop{\mathrm{reach}}_{\widehat j}(p)`$,
and its common exterior C is $`\mathop{\mathrm{anc}}_{\widehat j}(q)`$. $`Z=V(\Gamma_0)\setminus(R\cup C)`$.
These are the ORIGINAL-graph extremal shores, not shores computed just
inside the reduced graph.

If $`A_0`$ was the original lexicographic minimum $`(|Z|,\Psi)`$, then

```math
(|Z(A_0)|,\Psi(A_0))\le_{\mathrm{lex}}(|Z(A)|,\Psi(A)).\tag{LG5}
```

If instead the original objective was $`(\Psi,|Z|)`$, that inequality holds
in that order. Nothing proves equality or a strict improvement. In
particular the reduced graph is not independently assigned the old
minimum. All comparisons must use the global lift in LG2.

## 3. Exact retained margins and accumulated charge

For v in H, let $`a_v`$ and $`i_v`$ count its fixed exterior outgoing and
incoming incidences in $`\zeta`$, with their full multiplicities. Write
$`k_v=\deg_{\Gamma_0[H]}(v)`$, $`\ell_v=a_v+i_v=d_0(v)-k_v`$, and set

```math
b_H(v)=b_v-a_v,\qquad c_H(v)=c_v-i_v.
```

These are INTEGERS and may be negative. The complete local ledger is

```math
\begin{gathered}
k_v=3+b_H(v)+c_H(v),
\\ \mathop{\mathrm{out}}_{j_H}(v)=b_H(v)+3\mathbf1_A(v)+\mathbf1_p(v)-\mathbf1_q(v),
\\ \mathop{\mathrm{in}}_{j_H}(v)=c_H(v)+3(1-\mathbf1_A(v))-\mathbf1_p(v)+\mathbf1_q(v).
\end{gathered}\tag{LG6}
```

At a nonpole, $`b_H\lt0`$ forces membership in A, and $`c_H\lt0`$ forces exclusion
from A. Both cannot be negative because an actual reference exists.
Both colors can be locally feasible only if $`a_v\le b_v`$ and $`i_v\le c_v`$;
thus an ordinary vertex has at most two fixed exterior incidences in
that case, and an owner has at most one. This is only a necessary local
condition, not a global orientation existence claim.

The exact total charge is

```math
\begin{aligned}
\mathcal D(H)&:=5|H|-2|E(\Gamma_0[H])|
\\ &=\sum_{v\in H}(2-b_H(v)-c_H(v))
\\ &=|(M\cup N)\cap H|+|\delta_{\Gamma_0}(H)|.
\end{aligned}\tag{LG7}
```

It is independent of the directions of the fixed exterior. Initially
$`\mathcal D(V)=7`$. If one round removes $`B=H\setminus H'`$, write $`d_H(v)`$ for the current
PHYSICAL degree before that round. Counting every edge once gives

```math
\mathcal D(H')-\mathcal D(H)=|\delta_{\Gamma_0[H]}(B)|-\sum_{v\in B}(5-d_H(v)).\tag{LG8}
```

For a single restriction directly from $`\Gamma_0`$ this is the physical
cut size minus the number of removed original owners. It is NOT the
size of the used U cut. All previously omitted incidences are included
in the $`d_H`$ deficiency in later rounds. Telescoping gives LG7, retaining
every accumulated attachment. There is no proved nonpositive bound on
LG8, even when the used support cut has only three edges.

At an essential RA terminal with physical degree at least three, each
nonpole has $`b_H,c_H\le1`$ and $`b_H+c_H=k_v-3\ge0`$. Thus its possible margin
pairs are exactly a SUBSET of

```math
\begin{array}{c|l}
k_v& (b_H(v),c_H(v))\\\hline
5&(1,1)
\\ 4&(1,0),(0,1)
\\ 3&(0,0),(-1,1),(1,-1).
\end{array}
```

The last two cubic pairs have a forced selected bit. These options
show explicitly how the original owner charge can spread into new
boundary conditions. They do not bound their multiplicities.

## 4. The exact original energy on a fixed exterior fiber

Fix H and $`\zeta`$. Every omitted vertex has all its incidences fixed and
is not a current pole, so its bit in A is fixed by LG3. Write $`A_{\mathrm{out}}`$
for these fixed bits. The global size in LG4 fixes $`|A\cap H|`$.
Let $`n_1(v),n_0(v)`$ count exterior neighbours of v in $`A_{\mathrm{out}}`$ and outside
$`A_{\mathrm{out}}`$, retaining every physical edge. Let $`m_H(A_H)`$ count monochromatic
INTERNAL H edges. Put

```math
\begin{aligned}
C_{\mathrm{out}}={}&m_{\Gamma_0[V\setminus H]}(A_{\mathrm{out}})
+|M\cap A_{\mathrm{out}}|+|N\cap((V\setminus H)\setminus A_{\mathrm{out}})|
\\ &+\sum_{v\in H}(n_0(v)+\mathbf1_N(v)),
\\ w_v={}&n_1(v)-n_0(v)+\mathbf1_M(v)-\mathbf1_N(v).
\end{aligned}
```

Here m denotes the number of monochromatic physical edges, as in the
original E/Ψ definition. Directly counting internal, exterior and
crossing edges gives the EXACT original energy

```math
E(A)=C_{\mathrm{out}}+m_H(A_H)+\sum_{v\in H}w_v\mathbf1_A(v).\tag{LG9}
```

Thus a reference change within this fixed exterior has
$`\Delta E=\Delta m_H+\sum_v w_v\Delta\mathbf1_A(v)`$. A subsequent restriction may
change the exterior fiber; LG9 is then recomputed from its actual new
$`\zeta`$, not used with stale weights.

## 5. The original middle is a weighted exterior reachability response

The same fixed exterior retains the complete middle term. Form a
relation $`K_\zeta`$ on H: u relates to v when there is a directed u-to-v
path using only fixed exterior edges, with all internal vertices
outside H. Each distinct physical attachment remains recorded; the
relation is only a reachability summary, not a replacement graph for
flow or capacity purposes.

Let $`R_H`$ be the vertices reachable from p in the digraph consisting
of the current oriented internal H edges and the $`K_\zeta`$ relation.
Let $`C_H`$ be the vertices which can reach q there. Compressing and
expanding maximal outside path segments shows exactly

```math
R_H=R\cap H,\qquad C_H=C\cap H.
```

For w outside H, let $`I_w`$ consist of the H vertices with an exterior
path to w, and let $`O_w`$ consist of the H vertices reached from w by
an exterior path; all path interiors stay outside H. Taking the LAST
exit from H in a p-to-w path and the FIRST entrance to H in a w-to-q
path proves

```math
\begin{gathered}
w\in R\iff I_w\cap R_H\ne\varnothing,
\\ w\in C\iff O_w\cap C_H\ne\varnothing.
\end{gathered}\tag{LG10}
```

The two events cannot both hold: their concatenation would give a
forbidden p-to-q directed path. Consequently

```math
|Z(A)|=|H|-|R_H|-|C_H|+
\sum_{w\notin H}\mathbf1[I_w\cap R_H=\varnothing\ \text{and}\ O_w\cap C_H=\varnothing].\tag{LG11}
```

Grouping identical ordered pairs $`(I_w,O_w)`$ gives exact nonnegative
integer multiplicities. For fixed $`|H|`$ there are at most $`4^{|H|}`$ such
pairs, but the multiplicities and the actual exterior relation can
be large. This is no bound on original order.

Together LG9 and LG11 retain the EXACT original $`\Psi=E+2|Z|`$ and hence
the honest minimum comparison LG5. They separate the three remaining
quantitative costs: charge growth LG8, weighted exterior reachability,
and the internal selected-bit/orientation choice. No sign of their
combined change, bounded accumulated charge, or forced contradiction
is proved here.

## 6. The retained free-edge orientation problem

Use the original seven-owner $`\Gamma_0`$ and a fixed $`A_0`$ in its full weak
class. It may be the actual minimum in either original lexicographic
order. Keep a current induced graph $`\Gamma_0[H]`$, its fixed actual
exterior, and an actual globally lifted reference D whose outdegrees
are $`d_{A_0}+\mathbf1_p-\mathbf1_q`$, with p,q in H. The current family has all private
and pair responses and AP/TC atomicity, and U is its enlarged support.
Every edge outside U, including unused edges INSIDE H, is now held
at its actual D direction. All original vertices outside H have no
free edge and their target outdegree $`d_{A_0}`$ is already attained. **PF1**

For v in H let $`t_v`$ be the number of outgoing fixed incidences at v,
counting all physical edges outside U. Define the integer free demand

```math
d(v)=d_{A_0}(v)-t_v.
```

Its total is $`|E(U)|`$: every fixed edge contributes exactly one outgoing
incidence globally, and no old pole is outside H. The current $`D[U]`$
has outdegree $`d+\mathbf1_p-\mathbf1_q`$. For $`Y\subseteq H`$ set

```math
\begin{aligned}
\lambda(Y)&=\sum_{v\in Y}d(v)-e_U(Y)
\\ &=\mathop{\mathrm{out}}_{D[U]}(Y)-\mathbf1[p\in Y]+\mathbf1[q\in Y]\ge-1.
\end{aligned}\tag{PF2}
```

An orientation of U with outdegree d would extend by every fixed edge
to the forbidden original $`\beta_M`$ orientation. Thus $`\lambda`$ has at least
one negative shore. Its uncrossing identity is the ordinary one with
physical U edges. In particular its negative intersection and common
exterior are

```math
R_U=\mathop{\mathrm{reach}}_{D[U]}(p),\qquad C_U=\mathop{\mathrm{anc}}_{D[U]}(q),
```

and both are nonempty and disjoint. These can be smaller than the
original $`\Gamma_0`$ cores, because fixed-edge paths are not free paths. **PF3**

## 7. The exact allowable pole rectangle

For distinct r,s in H, there is an orientation $`D'[U]`$ with outdegree

```math
d+\mathbf1_r-\mathbf1_s
```

if and only if

```math
r\in R_U\quad\text{and}\quad s\in C_U.\tag{PF4}
```

Necessity: on each negative shore Y the prescribed capacity condition
is $`-1+\mathbf1[r\in Y]-\mathbf1[s\in Y]\ge0`$, so r belongs to every such Y and s to
none. For sufficiency, all shore capacities
$`\lambda(Y)+\mathbf1[r\in Y]-\mathbf1[s\in Y]`$ are nonnegative except possibly when
r is outside Y and s is inside. Uncross Y with the negative $`R_U`$:
$`Y\cap R_U`$ is a proper subset of $`R_U`$ and $`Y\cup R_U`$ contains s.
Neither can be negative, by minimality of the intersection and the
definition of $`C_U`$. Thus

```math
\lambda(Y)-1=\lambda(Y\cap R_U)+\lambda(Y\cup R_U)+e_U(Y\setminus R_U,R_U\setminus Y)\ge0.
```

The other three membership cases follow directly from $`\lambda\ge-1`$
and the containment property of every negative shore. Total demand
is $`|E(U)|`$, so the literal edge-to-endpoint capacity matching gives an
integral orientation with precisely these outdegrees. This argument
also checks all singleton capacities and, through their complements,
upper degree bounds; no separate sign or nonnegative-demand premise
is omitted. **PF5**

Extend $`D'[U]`$ by all fixed physical edges. Its ORIGINAL selected set
is exactly $`A_0`$, its only errors are at r,s, and every original $`|Z|`$,
E and $`\Psi`$ value is therefore unchanged. Normalize the private/pair
family as in RA, constrained to agree with this new reference on every
old unused edge except its own private zero. The old witnesses still
make these classes nonempty, because the reference changed only in U.
All constrained-copy arguments apply even though this reference was
constructed by the exact orientation matching instead of selected from
an old pair row. The new support $`U'`$ is a subgraph of U, all requisite
atomicity and pair availability hold, and the baseline still realizes
$`A_0`$. The normalization never changes that chosen baseline. **PF6**

## 8. A singleton exterior permits a full return at the same minimum

Let S be a shore of the current physical graph, $`T=H\setminus S`$, with
$`|S|,|T|\ge2`$ and $`|\delta_U(S)|=3`$. Define the FULL T response set with
boundary $`\beta_H`$, fixing every unused physical cut edge to its D current
and requiring all internal physical edges to be nonzero. Suppose this
set has exactly one state on the THREE used cut coordinates. No
independence of the ports or uniqueness of the internal assignment is
assumed. Suppose also

```math
S\cap R_U\ne\varnothing\qquad\text{and}\qquad S\cap C_U\ne\varnothing.\tag{PF7}
```

Choose $`r\in S\cap R_U`$ and $`s\in S\cap C_U`$, and construct
the reference of PF6. Since $`U'`$ is a subgraph of U, its cut at S has
at most three edges. It has at least two by spanning bridgelessness,
and cannot have two because both shores are nontrivial and the full
AP/PE two-cut argument excludes that. Therefore the used cut is
EXACTLY the same three physical edges. All unused cut values stay fixed.

The new poles lie in S, so the new reference restricted to T has
boundary $`\beta_H`$. Its cut values must be the unique full T state.
Every retained private witness indexed inside S, and every retained
pair response with both endpoints in S, has that same T boundary and
nonzero T currents. Hence each has the same whole physical cut values
as the reference, including every unused crossing edge. **PF8**

Their reference differences have zero cut support and all their marks
in S. Atomicity forces their entire support into S. Consequently EVERY
retained private and chosen pair response equals the NEW REFERENCE on
all omitted physical edges, not just on the cut. Restrict to $`\Gamma_0[S]`$
and push its boundary by precisely that fixed exterior. All actual
private/pair responses, tied adjacent signs and atomic certificates
restrict literally. Every pair quotient and then every proper vertex
partition is flowable, while the pushed boundary remains absent.
The induced graph is connected, since a shore of a three-edge cut in
a bridgeless support is connected. **PF9**

The global reference has not changed during this restriction. It still
realizes exactly $`A_0`$ on the original $`\Gamma_0`$. Thus the original minimum,
if $`A_0`$ was one, is preserved with equality. The induced graph is strictly
smaller, all physical exterior data compose, and no comparison using a
new reduced-graph potential has been substituted. This is the TC/MC
singleton-exterior case combined with an exact minimum-preserving pole
move. It includes arbitrary-size retained and omitted shores.

## 9. Precise exceptions in a minimum-preserving reduction scheme

A nonpole degree-two U vertex can be removed by PE without changing
the current global reference. A degree-two pole p can first be moved
away if $`R_U`$ contains another vertex; similarly a degree-two pole q can
be moved away if $`C_U`$ contains another vertex. Thus at a source of least
retained order among those obtainable by the preceding moves preserving $`A_0`$,
a degree-two U vertex can only be a pole which is the sole vertex of
its corresponding free-edge core. There are at most two such exceptions.
If $`R_U=\{p\}`$, $`D[U]`$ has no outgoing edge at p; if $`C_U=\{q\}`$, it has no
incoming edge at q. **PF10**

For any nontrivial three-edge cut of U, its full two-shore response
sets are nonempty and disjoint. Nonemptiness uses an internal private
index on the opposite shore; such indices exist because both shores
are U-connected. In signed current coordinates, three nonzero $`\mathbb F_3`$
currents with fixed sum have two possible states when the sum is zero
and three otherwise. Thus at least one shore's response set is a
singleton, independently of the old pole positions or cut orientation.
These counts include every fixed unused physical cut current. **PF11**

At a least-order compatible source, the opposite shore S of EVERY
such singleton response must miss $`R_U`$ or miss $`C_U`$, or PF7--9 would
remove a shore at the same original minimum. In particular no
nontrivial three-cut can cross BOTH $`R_U`$ and $`C_U`$, because then either
choice of the singleton exterior leaves a shore meeting both cores.
This is a simultaneous obstruction over every cut, not a claim that
one selected pair of poles controls all responses.

The unresolved case is exact: a singleton exterior may force retention
of a shore missing one of the free-edge cores. Unconstrained RA can
still reanchor there, but this proof then gives no preservation of $`A_0`$
or its minimum. Neither this obstruction nor the at-most-two exceptional
degree-two poles bounds the core, the accumulated owner charge, or
the original graph order. **PF12**

## 10. The full fixed-unused response and its three-current count

Use the actual simple $`\mathbb F_3`$ source $`G,\beta,j,p,q`$ and complete private/pair
family from RA, with $`Bj=\beta+e_q-e_p`$. Its enlarged used support U is
spanning and bridgeless. Every edge outside U has the j current in
every pair response, and in every private response except its own zero.
Keep all original conditional gates and physical return data. **EC1**

Let S contain both p,q, let $`B=V(G)\setminus S`$, and suppose both shores
have at least two vertices and $`\delta_U(S)`$ consists of three edges.
Both shores are U-connected, because two components on one shore
would need at least four used crossing edges. Each shore therefore
has an internal physical private index.

Give each used cut coordinate its current OUTWARD FROM S; this includes
its fixed physical incidence sign. Every unused physical cut current
is held at its literal j value. For either shore define its FULL response
set as the three used cut states admitting an internal nowhere-zero
assignment of boundary $`\beta`$, also fixing every INTERNAL unused edge
at its j value. The signed cut coordinates are the same for both shores;
the shore sum on B has the opposite sign.

Write these sets $`\mathcal R_S,\mathcal R_B`$. They are disjoint, since a common state
would glue to a forbidden nowhere-zero $`\beta`$ assignment. Each is
nonempty: an internal private index on the opposite shore supplies
an actual nonzero restriction, with all required unused coordinates
fixed. The old reference on B realizes a member of $`\mathcal R_B`$, because its
only errors are in S. **EC2**

Three nonzero $`\mathbb F_3`$ currents with a prescribed sum have exactly two
states when that sum is zero, namely +++ and ---, and exactly three
states when it is nonzero. Thus $`|\mathcal R_S|+|\mathcal R_B|\le3`$ and

```math
1\le|\mathcal R_B|\le2.\tag{EC3}
```

These are complete fixed-unused response sets, not merely states in
the chosen witness family. Every original cut edge is accounted for.

## 11. Singleton response freezes the branch at the old reference

If $`\mathcal R_B`$ is a singleton, fix the ENTIRE old j assignment on B and its
cut. Every retained private index f internal to S and every pair
response with endpoints in S has this same cut state. Replace its
B interior by j. This preserves all retained vertex equations and
all original unused currents, even without using atomicity.

Push $`\beta`$ by that fixed exterior. The induced $`G[S]`$ has an absent
balanced pushed boundary, its restricted private witnesses, and every
actual retained pair response. All pair-identification quotients, and
then all proper partition quotients, are flowable. The reference is
exactly $`j|_S`$ and retains the same two pole errors. The global reference
and its original selected set have not changed. **EC4**

## 12. Two states are precisely one nonzero edge variable

Suppose $`|\mathcal R_B|=2`$. The total three-current state space must then have
size three; otherwise the nonempty disjoint $`\mathcal R_S`$ could not exist. Its
fixed sum is nonzero. Any two of its three states differ at exactly
two coordinates and agree at the third. After numbering the used
edges suitably, the two states have the form

```math
(r,-r,c),\qquad(-r,r,c),\qquad r,c\in\mathbb F_3^*.\tag{EC5}
```

Indeed the changed coordinates are negated, and equality of the total
sums forces their sum to be zero. The THIRD point on their affine $`\mathbb F_3`$
line is $`(0,0,c)`$. It is not a permitted original cut state. Label the
edges $`e_1,e_2,e_3`$ and let $`v_1,v_2,v_3`$ be their endpoints in S. These
vertices may coincide. The reference state is one of EC5; choose r so
that it is $`(r,-r,c)`$.

Choose an actual internal B realization $`\sigma_r`$ of that state to be
EXACTLY the old $`j|_B`$. Choose one actual realization $`\sigma_{-r}`$ of the other
state. Both fix every unused internal B edge. Together with the two
cut states and all unused cut currents they are two COMPLETE physical
branch realizations, not independent per-port choices.

First suppose $`v_1\ne v_2`$. Delete B and ALL its incident physical edges.
Keep every edge of $`G[S]`$, including unused ones, and add one separately
labelled edge h oriented $`v_1\to v_2`$. Give h current $`z\in\mathbb F_3^*`$. Its lift
uses state $`(z,-z,c)`$ and $`\sigma_z`$ on the whole branch. Let $`F_v`$ be the
fixed divergence contribution at v in S from $`e_3`$ and every unused
physical cut edge. Define

```math
\beta'(v)=\beta(v)-F_v.\tag{EC6}
```

The variable original cut contribution is $`z(e_{v_1}-e_{v_2})`$, exactly the
incidence contribution of h. Therefore a nowhere-zero assignment on
$`G'=G[S]+h`$ of boundary $`\beta'`$ lifts to a nowhere-zero $`\beta`$ assignment on
G. The same statement holds with ANY prescribed additional divergence
supported on S. This is a literal vertex-by-vertex return. Conversely
an original assignment whose branch uses either EC5 state and keeps
all fixed coordinates descends; its B interior need not be the chosen
canonical realization to give this descended assignment.

The boundary $`\beta'`$ is balanced. The branch has boundary $`\beta`$ on B,
and its variable cut sum is zero, so the total fixed cut contribution
on S equals $`\beta(S)`$. The new reference $`j'`$ is old j on $`G[S]`$ and has
h current r. It satisfies $`Bj'=\beta'+e_q-e_p`$ and its lift is EXACTLY
old j on every edge. **EC7**

## 13. Private witnesses, all quotients and the parallel-edge guard

Every old private witness indexed at $`f\in E(G[S])`$ restricts on B to
a nonzero $`\beta`$ assignment with the fixed unused currents. Its cut
state lies in $`\mathcal R_B`$. Descending it gives a $`\beta'`$-private witness at f
on $`G'`$, with h nonzero. Every old pair response with both endpoints
in S similarly descends, retaining its exact nonzero pair residual.
Identifying that pair annihilates the residual, and all further
identifications push the nonzero currents. Thus $`G'`$ is fully
vertex-identification-critical for its ABSENT boundary $`\beta'`$. **EC8**

There is also an actual private witness for the NEW edge h. Take its
endpoint pair response of boundary $`\beta'+t(e_{v_1}-e_{v_2})`$, $`t\ne0`$, orienting
the sign to agree with h. Subtract t from its h current. If the result
were nonzero, all edges would be nonzero and the new boundary would
be $`\beta'`$, contradicting absence. Thus its h current was t and this
operation gives exactly one zero, at h. This is a private witness in
the compressed graph. It is NOT claimed to lift to a private witness
at one original physical edge: the zero value is outside the two-state
physical nonzero branch interface.

If h were parallel to an old edge g of $`G[S]`$, orient both alike and
use their endpoint pair response with residual t. Replace just their
two currents by nonzero a,b whose sum is the old sum minus t. EVERY
element of $`\mathbb F_3`$ is a sum of two nonzero elements: $`0=1+(-1),\ 1=(-1)+(-1),\ -1=1+1`$. This would produce a nowhere-zero $`\beta'`$ assignment, impossible.
Hence the actual source excludes that parallel case. In particular
$`G'`$ is simple. It is connected because $`U[S]`$ was connected. The new edge
uses one removed incidence at each of its two distinct endpoints, so
no retained vertex degree exceeds its degree in G. **EC9**

The new private and pair family can be normalized by the constrained
AP/TC construction. Every old-unused retained edge still has its old
j current in every pair response and in every private response except
its own zero, including the new h-private witness. Normalization gives
$`U'\subseteq U[S]\cup\{h\}`$. Newly tied adjacent signs are allowed as in
RA. All original physical currents remain in the two recorded lifts;
no generic ordinary-graph replacement theorem is being assumed.

## 14. Coincident changing endpoints require no new edge

If $`v_1=v_2`$, the variable contribution $`z-z`$ is zero at that retained
vertex. Omit h altogether and use $`\beta'=\beta-F`$ on $`G[S]`$. Every retained
private and pair response descends to this SAME boundary regardless
of which EC5 state it used. A nowhere-zero $`\beta'`$ assignment would lift
using either actual branch state, so absence and full criticality are
retained. Fix the reference branch state $`\sigma_r=j|_B`$ for the lifting
rule. The compressed reference is $`j|_S`$ and lifts to the old global j.
The graph is connected and simple, its retained degrees only decrease,
and no loop or loop-private witness is imported. **EC10**

## 15. Exact original minimum and the data that still need control

Suppose the initial source is the original seven-owner $`\Gamma_0`$, the
old reference realizes an actual original minimum $`A_0`$, and earlier
recorded returns have fixed canonical nonzero lifts. Compose the new
branch lift with those actual returns. Every nowhere-zero reference
on $`G'`$ of boundary $`\beta'+\kappa`$, with $`\kappa`$ a nonzero pair error at two
retained vertices, lifts to an actual original nowhere-zero reference
of boundary $`\beta_M+\kappa`$. By LG1--5 it determines an original member
A of the original full weak class. Define its cost by this ACTUAL lift:

```math
\mathcal W(j')=\bigl(|Z_{\mathrm{original}}(A)|,\Psi_{\mathrm{original}}(A)\bigr)
```

in the middle-first case, or in the opposite order for the other old
minimum. Every such cost is at least the old minimum. The specific
compressed baseline in EC7 or EC10 lifts EXACTLY to old j, so it
attains that old minimum. Therefore the minimum of this pulled-back
objective on the compressed reference family is EXACTLY the original
minimum. No unweighted reduced-graph minimum is asserted. **EC11**

The two canonical branch realizations record all internal edge currents,
all original vertex/owner labels, and every used and unused attachment.
For each state their selected bits, internal monochromatic edges and
reachability through the exterior can be computed exactly. The complete
original E and Z are defined by the composed lift; they are not obtained
by assigning an independent constant cost to each port. Subsequent
replacements compose whole assignments in their established order, so
shared fixed attachments cannot receive conflicting values.

For explicit charge accounting, put $`\mathcal D(G)=5|V(G)|-2|E(G)|`$ on the current
labelled comparison graph. If $`v_1\ne v_2`$, exact edge counting gives

```math
\mathcal D(G')-\mathcal D(G)=|\delta_G(B)|-\sum_{v\in B}(5-\deg_G(v))-2.\tag{EC12}
```

The singleton or coincident-endpoint restriction has the same formula
without the final -2. The cut here is the ENTIRE current graph cut,
not the three-edge USED support cut. In the first original step,
the sum of deficiencies is exactly the number of owners in B. In
later macro graphs it is their actual current degree deficiency.
There is no proved sign or uniform upper bound for the accumulated
charge change, the state weights, or the resulting graph order.

Thus an arbitrary-size pole-free nontrivial three-cut branch can always
be frozen or replaced by one actual two-state edge while retaining the
pole shore and its exact original-minimum baseline. The price is an
explicit state-dependent physical return and a pulled-back objective.
Large essentially-four-edge-connected regions and quantitative control
of the recorded state data remain unresolved.


## 16. The physical path model and its original boundary

Let $`\Gamma_0`$ be the original seven-owner source with absent $`\beta_M`$.
Keep a current simple connected comparison graph K whose vertex set
H consists of retained ORIGINAL vertices. For every separately labelled
edge $`e=uv`$ of K record a positive-length simple original physical path
$`P_e`$ from u to v. Its internal vertices lie outside H. These paths are
pairwise internally vertex-disjoint and edge-disjoint, and each avoids
all other vertices of H internally. Keep EVERY original physical edge
not on any $`P_e`$ at one fixed nonzero current $`\zeta`$. This includes chords,
attachments between path interiors and any retained-retained fixed
edge. No such edge is discarded from the recorded original graph. **PS1**

A current $`z_e`$ in $`\mathbb F_3^*`$ on e means the same oriented current along the
entire $`P_e`$, with the physical incidence signs included. At every
internal path vertex the two path currents cancel in divergence and
supply exactly one outgoing incidence, in either orientation. At every
omitted vertex not internal to a path all incidences are fixed. Assume
$`\zeta`$ has original boundary $`\beta_M`$ at each omitted vertex after adding
the zero divergence of those path pairs. Equivalently this holds for
one actual lifted reference and then for every choice of path currents.

For v in H put $`\beta_K(v)=\beta_M(v)-\mathop{\mathrm{div}}_v(\zeta)`$. Summing the original
boundary gives a balanced $`\beta_K`$. Every nowhere-zero K assignment of
boundary $`\beta_K+\kappa`$, with $`\kappa`$ supported on H, lifts to an actual
original assignment of boundary $`\beta_M+\kappa`$. The lift preserves each
current vertex as its original vertex; it creates no new pole label.
In particular $`\beta_K`$ is absent. Initially $`K=\Gamma_0`$, every path has one
edge, and the fixed assignment is empty. **PS2**

Carry the actual EC source on K: every edge has a private witness,
every pair has one actual nonzero pair response, and the AP/TC
normalization gives a common support U and the fixed-unused-current
condition. These are statements on K. A private zero at a labelled
path edge is NOT assumed to have a one-zero physical lift. EC already
separates that issue from the nonzero lift in PS2.

## 17. The original selected set and the exact integer orientation fiber

Choose an actual comparison reference D with errors $`e_q-e_p`$, p,q in H,
whose physical lift has original selected set $`A_0`$. Write $`d_{A_0}`$ for the
original integer outdegree demand from LG3. At every omitted original
vertex the outgoing fixed incidences, plus one when it is internal to
a variable path, are independent of all path orientations. Thus the
original selected bit at EVERY omitted vertex is fixed for every lifted
reference with its poles in H. This uses the complete LG owner table;
no reduced-degree owner pattern is assumed. **PS3**

For the fixed $`A_0`$ fiber, also hold every comparison edge outside U at
its D current. Equivalently fix its WHOLE original path at that current.
The remaining variable physical objects are exactly the paths $`P_e`$,
$`e\in E(U)`$. For v in H let $`t_v`$ count all outgoing original incidences
fixed by these choices, and put

```math
d(v)=d_{A_0}(v)-t_v,\qquad\sum_{v\in H}d(v)=|E(U)|.\tag{PS4}
```

An orientation of U with outdegree $`d+\mathbf1_r-\mathbf1_s`$, distinct r,s in H,
lifts to an original orientation with outdegree $`d_{A_0}+\mathbf1_r-\mathbf1_s`$.
Conversely, take ANY original orientation with that outdegree vector
and all edges outside the free paths fixed as above. At an internal
vertex of a free path the fixed target requires exactly one outgoing
incidence among its two free incidences. Its two edges must therefore form one
incoming and one outgoing pair. Propagating along the path makes its
orientation coherent. Thus it descends to precisely such an orientation
of U. This proves an EXACT fiber bijection, not just a sufficient lift.
The sum in PS4 also follows from the existing $`D[U]`$ reference.

Consequently the PF capacity proof applies literally on U:

```math
\begin{gathered}
\lambda(Y)=d(Y)-e_U(Y)=\mathop{\mathrm{out}}_{D[U]}(Y)-\mathbf1[p\in Y]+\mathbf1[q\in Y]\ge-1,
\\ R_U=\mathop{\mathrm{Reach}}_{D[U]}(p),\qquad C_U=\mathop{\mathrm{Anc}}_{D[U]}(q).
\end{gathered}
```

An original fixed $`A_0`$ reference with free poles $`r,s`$ exists within this exact fiber if and only if

```math
r\in R_U\quad\text{and}\quad s\in C_U.\tag{PS5}
```

Here d(Y) denotes the sum of the integer demands. If $`\lambda`$ had no
negative shore, the integral orientation criterion would repair $`\beta_M`$
through PS2. Negative shores and the sufficiency uncrossing are exactly
PF2--5, including all owner/pole singleton bounds. Every such reference
has the SAME original $`A_0`$, hence the same entire original negative
family, R,C,Z,E and $`\Psi`$. An original minimum attained by $`A_0`$ is preserved
with equality; an ordinary unweighted minimum on K is not asserted.

## 18. The exact directed-path criterion for a two-state branch

Take an EC two-state branch B, with $`S=H\setminus B`$ containing p and q.
Both shores have at least two vertices and $`\delta_U(S)`$ has three edges.
Its full response fixes ALL internal and crossing unused K currents.
Orient the changing ports in the old reference as

```math
v_1\longrightarrow b_1,\qquad b_2\longrightarrow v_2,\qquad v_i\in S,\quad b_i\in B.
```

This is possible after exchanging their names: their signed outward
S currents are opposite. The third used cut current is the same in
both states. The second state reverses these two changing ports.
The $`b_i`$ may coincide; the $`v_i`$ may coincide independently.

There exists an actual opposite branch state which preserves EVERY
original selected bit at the vertices in B, and still fixes every
unused K current, if and only if

```math
b_2\in\mathop{\mathrm{Reach}}_{D[U[B]]}(b_1).\tag{PS6}
```

A length-zero path is permitted exactly when $`b_1=b_2`$. Paths in the
larger $`D[K[B]]`$ that use a fixed unused edge are NOT certificates.

For necessity, compare such a state with the old reference. Fixed
original selected bits at each current vertex in B, together with
its fixed path-exterior contribution, require its total comparison
outdegree to remain unchanged. The port reversal increases cut
outdegree by one at $`b_1`$ and decreases it by one at $`b_2`$. Thus the
internal outdegree change is -1 at $`b_1`$ and +1 at $`b_2`$, with zero at
every other B vertex. Let J be the set of changed internal comparison
edges, oriented in the old D direction. All these edges are in $`U[B]`$,
because unused currents are fixed. Their integer divergence is

```math
\mathop{\mathrm{div}}_J=e_{b_1}-e_{b_2}.\tag{PS7}
```

If $`b_1\ne b_2`$, a unit directed flow with this divergence contains a
directed $`b_1`$-to-$`b_2`$ path. For example, the $`D[J]`$-reachable set from $`b_1`$
would otherwise have positive total divergence but no outgoing edge,
a contradiction. If the endpoints coincide the empty path suffices.

For sufficiency, choose a simple directed path in $`D[U[B]]`$, or the empty
path in the coincident case. Reverse its edges and the two changing
ports. Every B comparison vertex has the SAME integer outdegree as
before; all other B edges, including all unused ones, stay fixed. Its
original selected bit remains unchanged by PS3--4. This is an actual
nonzero $`\beta_K`$ branch assignment with the opposite port state, so it
belongs to the full EC response. No separate feasibility claim for the
other branch state is needed. **PS8**

The obstruction is an actual tight shore. If $`b_1\ne b_2`$ and no such path
exists, $`T=\mathop{\mathrm{Reach}}_{D[U[B]]}(b_1)`$ is a nonempty proper B subset containing
$`b_1`$ and excluding $`b_2`$. It has no outgoing free internal edge. For the
old free internal outdegree demand $`d_B`$,

```math
\begin{gathered}
d_B(T)-e_{U[B]}(T)=0,
\\ (d_B-e_{b_1}+e_{b_2})(T)-e_{U[B]}(T)=-1.
\end{gathered}\tag{PS9}
```

This is the exact failing cut for the proposed fixed-bit state switch.
It does not prove that such a shore can be removed or absorbed at the
same original minimum.

## 19. Recursive closure retains a physical path for every labelled edge

Use the particular opposite realization from PS8 in EC. If $`v_1\ne v_2`$,
the new labelled edge h is represented by the original physical path
obtained by concatenating the old path for the first changing port,
the old paths for the chosen internal directed path, and the old path
for the second changing port. This is a SIMPLE original path: the
comparison path has no repeated vertex, all its interior comparison
vertices lie in B, and PS1 gives disjoint old path interiors avoiding H.
It is directed in the old actual original reference. **PS10**

Every removed comparison edge not on this concatenation is frozen at
its old current on its ENTIRE original physical path. All previously
fixed original edges stay fixed. Retained comparison edges keep their
old physical paths. Their interiors avoid the new path and each other:
they have endpoints in S, whereas all newly absorbed comparison
interiors lie in B. Thus PS1 is preserved, with a new fixed assignment.
At every newly omitted original vertex the new variable path gives
one incoming and one outgoing incidence in both states, or all its
incidences are fixed. Its original selected bit remains the old bit.
The original baseline lifts exactly as before.

The full absence/private/pair source and the parallel-edge exclusion
are supplied by EC8--9. If $`v_1=v_2`$, the concatenation is a directed
closed physical cycle. Freeze it at its old orientation and use EC10;
no loop is added. If the exterior response was a singleton instead,
freeze ALL removed comparison paths at their old currents and use EC4.
These cases preserve PS1--3 as well. Every degree is bounded by the
number of its distinct original physical endpoint incidences; no
induced-subgraph assertion is made for a graph with labelled path edges.
Constrained AP/TC normalization still fixes all former unused currents
and has $`U'\subseteq U[S]\cup\{h\}`$, with h absent in the freezing cases. **PS11**

Inductively, any sequence of these operations keeps every omitted
original selected bit fixed and keeps a literal path representation
for each comparison edge. At each step the PF pole rectangle remains
EXACT on the current free support, with the recorded fixed original
currents used in PS4. It is therefore legitimate to choose another
same $`A_0`$ pole pair by PS5 between compressions. Every step still retains
an actual original-minimum baseline. An unconstrained EC two-state
compression whose second state changes branch selected bits is NOT
covered by this induction. Neither is an arbitrary affine quotient. **PS12**

The original energy is still evaluated on the original graph. Since
the omitted bits are fixed, LG9 gives its exact expression in the
retained bits, counting ALL original retained-retained edges, not just
the labelled comparison edges. The complete negative family and middle
likewise depend on the original selected set. For $`A_0`$ they are unchanged;
for other retained bit choices their exact original costs remain to be
computed. No uniform bound on those weights, on the tight shores PS9,
on accumulated boundary charge, or on core/original order is proved.

## Written-proof review and remaining scope

The author derived and read the entire LG1–11, PF1–12 and EC1–12 scratch proofs. The coordinating reviewer and five-flow reviewer independently read and passed all three complete arguments. The LG reviews reopened the original UB/TI/MF degree, capacity, energy and reachability interfaces. The PF reviews retained those full dependency reads and checked every pole-capacity membership case, fixed-current normalization and singleton-exterior return. The EC reviews checked both physical branch states, the new-edge private witness, parallel/coincident endpoint cases and the exact original objective evaluated after the return; the five-flow reviewer also reopened LG1–8 against the fully reviewed TC/MC/RA source.

The reviewed mathematical scratch hashes are LG `a4bd9dc097975423955802f97468582ad371e574ab778ebe4bfdaf6a8f55365b`, PF `3d6d3dbe623555bf0f0842a25907c105cd3bbea62753203b1ed873a688117a1b`, and EC `f1f2ad10251d6fd387fbc3d6d0853e52f6939c6b8c92d63ea2a0239e6d240619`. The EC receipt-only update is `2048e832a1710fb5a95b1bec328757043e3528f5c277475d27b69664449b56e0`.

The author, coordinating reviewer and five-flow reviewer each read the entire saved LG/PF/EC proof and both complete navigation diffs and passed the final integration. The author also passed scoped Markdown, idempotence, all seven proof targets and both incoming links, controls, EOF and whitespace checks. This note is a source-preserving reduction with exact original-coordinate accounting, not a bound on the reduced or original graph order. It asserts neither uniformly bounded branch weights nor a sign for the accumulated owner-charge change. No numerical experiment, formal verification or new external existence theorem is claimed.

The author, coordinating reviewer and five-flow reviewer each read and passed the entire PS1–12 scratch at `9c9915157b25f1ed3a8b41d2727389fda29c8bc1491d44dbfe9df66e056a3d99`. The independent reviews reopened the saved PF capacity/pole rectangle and EC physical response, including the new-edge-private and coincident/parallel guards. The author, coordinating reviewer and five-flow reviewer each read the complete saved PS addition, revised lead, review footer and README change and passed the final integration. The author also passed scoped Markdown, idempotence, both new heading targets, controls, EOF and whitespace checks; the preceding LG/PF/EC mathematical body is unchanged. Its free-path existence, quantitative tight-shore control and original order targets remain open.
