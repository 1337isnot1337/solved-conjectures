# Internal release, selected transport and original pair rows

**Reviewed partial research, December 1, 2026.** A two-state physical branch retains its complete cut response when all internal edges are released, while unused crossing currents stay fixed. The fixed-selected-set switching criterion therefore uses the full physical internal graph. A failed switch forces simultaneous transport of the actual selected changes, with at most two units of total deficit and an exact whole minimum-cut family.

Choosing a closest opposite state gives at most two connected selected-transfer cores and two separated port path bundles. In the equal-sum two-unit case, the forbidden middle trace forces just **one connected core**. One actual singleton-shore realization then turns that core into the exact difference of two original magnitude-two pair references with the same entire exterior. Their complete original negative families are disjoint and satisfy strict opposite selected-transfer inequalities.

The common exterior can change its original selected bits. Its contribution to the full original objective remains explicit and uncontrolled. No minimum descent, bound on core order, or small physical cut follows. In particular a small cut in the changed-capacity support need not be a small cut in the physical graph. The one-unit branch is not included in the final middle-state return.

Use the complete [two-cut physical source and response](TWO-CUT-ORIGINAL-SOURCE-COMPRESSION.md#1-the-reusable-source-and-the-full-fixed-current-response-sets), [original magnitude-two allocation lift](TWO-CUT-ORIGINAL-SOURCE-COMPRESSION.md#7-every-lifted-reference-is-an-original-corrected-allocation), [whole original cost ledger](TWO-CUT-ORIGINAL-SOURCE-COMPRESSION.md#9-exact-full-family-and-flexible-edge-costs-on-a-fixed-exterior), and [charged path and its precise return](TWO-CUT-ORIGINAL-SOURCE-COMPRESSION.md#13-the-charged-path-and-the-exact-return). The initial minimum is still the original cubic-graph minimum; no minimum on an arbitrary affine graph is substituted. Sections 1–3 keep the older fixed-unused edge domain; Sections 4–7 prove its full-internal extension, and the subsequent transport arguments use that extension.

## 1. The literal port changes and residual capacities

Use GP's outward-from-S trace $`(z,\overline b-z)`$, missing state $`z_0`$, and two
allowed states $`r_0`$,$`r_1`$. The endpoints in B of the two physical used cut
edges are distinct vertices $`w_1`$,$`w_2`$. Fix an actual old realization of
$`r_0`$ on B and every incident edge. Every original omitted incidence and
every unused physical edge stays fixed throughout this argument.

Write $`\chi(t)=(\mathop{\mathrm{odd}}(t)+3)/2`$, where $`\mathop{\mathrm{odd}}(t)`$ is the representative of $`t`$ in $`\{-3,-1,1,3\}`$. The outward-S allocations at the two ports in state $`r_k`$ are

```math
s_1^k=\chi(r_k),\qquad s_2^k=\chi(\overline b-r_k).
```

Put $`d=s_1^1-s_1^0`$ and $`d_2=s_2^1-s_2^0`$. Both are nonzero integers
between -3 and 3. The allocations at their B ends change by -d and
-$`d_2`$. If every original selected bit in B stays fixed, all original
B vertices have the same total $`d_A`$(v), since B contains no pole.
Summing internal and boundary allocations therefore requires

```math
d+d_2=0.\tag{FS1}
```

Assume FS1. Let $`D_B`$ be the directed residual network on the ACTUAL
used internal edges U[B], with arc v to w of integer capacity x(v,vw)
whenever that old allocation is positive. Both directed arcs may occur
on a flexible edge; they are the two ends of the same physical edge,
whose capacities sum to three. No unused or omitted edge is free.

There is a realization of $`r_1`$ preserving every original B bit and every
fixed incidence if and only if $`D_B`$ admits an integer flow of value |d|
from $`w_2`$ to $`w_1`$ when d>0, or from $`w_1`$ to $`w_2`$ when d<0. **FS2**
For sufficiency, let f be such a flow and on each used internal edge
set

```math
x'(v,vw)=x(v,vw)-f(v,w)+f(w,v).
```

Its value lies in [0,3], since f(v,w)≤x(v,vw) and
f(w,v)≤x(w,vw)=3-x(v,vw). Endpoint sums remain three. If d>0,
the internal allocation totals change by +d at $`w_1`$ and -d at $`w_2`$,
which exactly cancels the changes -d,+d on their cut ports. The case
d<0 is the reversed statement. All other vertex totals and all fixed
edges remain unchanged. These integer allocations give nonzero $`\mathbb F_5`$
currents on every edge and the required original B bits.

Conversely, given such a realization, let $`\alpha`$(v,e)=x'(v,e)-x(v,e)
on each free edge. It is antisymmetric at its ends. Put
f(v,w)=max(-$`\alpha`$(v,vw),0). This is integral, at most x(v,vw), and
its divergence is minus the internal allocation-total change. Its
only nonzero divergences are the required source and sink values.
Discarding directed cycles leaves the flow in FS2. No ordinary
independent-arc reallocation of the two physical ends was assumed.

## 2. Two full states force unit switching if the bits are preserved

Under FS1, suppose |d|≥2 and the flow in FS2 exists. A unit directed
source-to-sink path can be extracted from it. Use only that unit path
in the preceding update, and change the first and second cut allocations
by sign(d) and -sign(d), respectively. Both new port allocations lie
between their old and final values, so remain in [0,3]. Every original
B vertex still has its old allocation total. Every physical current
is nonzero, and every fixed incidence is unchanged.

The first port value is strictly between the two old state allocations.
It is therefore different from both allowed states. The integer sum
of the two port allocations is unchanged, so their $`\mathbb F_5`$ trace still has
sum $`\overline b`$. This is a THIRD full B state, contradicting GP3. Hence a
fixed-bit switch can occur only when |d|=1. **FS3**
In that case an integer flow of value one exists precisely when the
corresponding directed path exists in the positive-allocation digraph
of U[B]. Combining FS1--3 gives the exact criterion:

```math
\text{Same original B bits}\iff d_2=-d,\quad |d|=1,\quad\text{the FS2 path exists}.\tag{FS4}
```

The left side means that the second state can be chosen with the same
bits as the fixed OLD realization. The criterion need not be independent
of that realization; all capacities are its actual allocations.

There is also a direct obstruction without assuming the larger flow:
if $`d_2`$=-d and |d|≥2, even ONE positive-allocation directed path in the
FS2 direction would produce the same forbidden intermediate state.
Thus that directed path is absent for every old realization of $`r_0`$.
Its reachability shore is an outgoing-zero cut in U[B], retaining all
fixed unused incidences separately. This is not a zero-allocation cut
in the entire original graph unless those additional incidences also
have zero allocation. **FS5**

## 3. The path gadget then preserves exact integer demands

Suppose FS4 holds, and choose the second canonical branch realization
by reversing one unit of allocation along the indicated path. Recall
that the GP gadget is $`v_1-a-b-v_2`$, with oriented currents
$`(z,z-z_0,z-\overline b)`$. In the two states its first-edge allocation changes
by d, and its last-edge allocation changes by -$`d_2`$=d.

Let $`d_{\rm mid}`$ be the change of its middle-edge allocation. Since
$`2\chi(t)-3`$ represents $`t`$ in $`\mathbb F_5`$,

```math
2d_{\rm mid}=r_1-r_0=2d\quad\text{in }\mathbb F_5,\qquad d_{\rm mid}\equiv d\pmod5.
```

But $`d_{\rm mid}`$ lies in [-3,3], and d is +1 or -1. The only integer in
that interval congruent to d is d itself. Thus $`d_{\rm mid}`$=d. At a the
total allocation is 3-$`\chi`$(z)+$`\chi`$(z-$`z_0`$), and at b it is
3-$`\chi`$(z-$`z_0`$)+$`\chi`$(z-$`\overline b`$). Both totals remain unchanged between the
two states. They are fixed INTEGER demands, not just fixed residues
modulo five. **FS6**
The two actual lifts preserve every original B bit. At a retained
vertex the difference between its original total and its compressed
total is exactly its fixed omitted allocation, independent of state.
Consequently any comparison source on $`\Gamma\prime`$ which satisfies the same
integer demands on a,b and the original corrected demands (less those
fixed omitted allocations) on S lifts to the SAME original $`A_0`$.
The two new vertices cannot be chosen as poles for this assertion.
The full original negative family and its primary objective are then
unchanged. The flexible-edge and later objectives still use the exact
original lifted cost from ML/GP and need not be unchanged. **FS7**
For repeated replacements this conclusion requires carrying the same
integer-demand lifting invariant through every earlier recorded block.
An arbitrary GP state choice or an arbitrary critical quotient does not
have that invariant automatically. Neither FS4 nor the two-state source
forces the needed path, bounds the exterior state cost, or gives an
original graph-order bound.

## 4. Full physical shore responses have the same two-state partition

Let $`\Gamma`$=G[H] be the current induced subcubic physical graph in ML,
with absent balanced boundary b, original fixed exterior $`\zeta`$, and
reference j of boundary b+2($`e_p`$-$`e_q`$). Let S contain both poles and
B=H minus S, with both shores of order at least two. The common support
U has precisely two crossing edges $`e_i`$=$`v_i`$ $`w_i`$, $`v_i`$ in S, $`w_i`$ in B.
The two endpoints on each shore are distinct. Every OTHER physical
crossing edge retains its old j current. No such edge is removed.
Orient the two variable cut currents outward from S. GP gives

```math
\begin{gathered}P=\mathbb F_5\setminus\{0,\overline b\},\qquad\overline b\ne0,
 \\ \mathcal R_S=\{z_0\},\qquad\mathcal R_B=P\setminus\{z_0\}=\{r_0,r_1\}.\end{gathered}
```

where z represents the trace (z,$`\overline b`$-z). The original response sets
also fixed all internally unused edges. The old reference on B is
one actual realization of $`r_0`$. **IR1**
Now define $`\widehat{\mathcal R}_S`$ and $`\widehat{\mathcal R}_B`$ by releasing ALL internal physical edges
on the indicated shore, while retaining the same boundary b at every
shore vertex and the literal j currents on all unused CROSSING edges.
The two distinguished cut currents remain nonzero. The shore sum still
puts both response sets inside P. Both contain their old response sets.
If a state belonged to both enlarged sets, glue their actual internal
assignments and every specified crossing edge. This would be a nowhere-
zero b assignment on $`\Gamma`$, impossible. Since the old nonempty sets
already partition all three members of P, it follows that

```math
\widehat{\mathcal R}_S=\{z_0\},\qquad\widehat{\mathcal R}_B=\{r_0,r_1\}.\tag{IR2}
```

In particular every former unused B-internal edge is now genuinely
free. The same equality holds simultaneously for the opposite shore.
No private-witness normalization or preservation of U inside B is
being asserted. The proof uses full physical assignments and the absent
boundary, not just the selected rows of the private family.

## 5. The fixed-bit criterion on the whole physical internal graph

Decode the old B realization using $`\chi(t)=(\mathop{\mathrm{odd}}(t)+3)/2`$, with the unique odd representatives in $`\{-3,-1,1,3\}`$. Retain EVERY original incidence
outside E($`\Gamma[B]`$) at its actual old value, except for the two variable
cut coordinates when switching their state. This includes all previously
omitted original edges and all unused crossing edges.

Let the two outward-S allocations in state $`r_k`$ be

```math
\begin{gathered}s_1^k=\chi(r_k),\qquad s_2^k=\chi(\overline b-r_k),
\\ d=s_1^1-s_1^0,\qquad d_2=s_2^1-s_2^0.\end{gathered}
```

Each change is nonzero and belongs to [-3,3]. Every original vertex of
B is ordinary. Consequently preserving all of its original selected
bits requires d+$`d_2`$=0, by summing its integer allocation totals. **IR3**
Put a directed residual arc v->w on EVERY physical edge vw of $`\Gamma[B]`$,
with capacity x(v,vw). The opposite capacity is 3-x(v,vw); these are
paired ends of one physical edge. In particular an old saturated,
formerly unused edge supplies capacity three in its actual direction.
A same-bit realization of $`r_1`$ exists if and only if $`d_2`$=-d and this
network carries an integral flow of value |d| from $`w_2`$ to $`w_1`$ when
d>0, or from $`w_1`$ to $`w_2`$ when d<0. **IR4**
For sufficiency set x'(v,vw)=x(v,vw)-f(v,w)+f(w,v). Both capacity bounds
put this number in [0,3], with opposite ends summing to three. Its
internal total changes cancel exactly the -d,-$`d_2`$ changes at the B
ends of the ports. All original selected bits and every fixed external
incidence are unchanged. The resulting currents are nowhere zero.
Conversely the negative part of the antisymmetric internal allocation
change is a flow with these capacities and divergences; deleting its
circulations gives the stated transport. This is the physical proof of
FS2, now on $`\Gamma[B]`$, licensed by IR2.

If $`d_2`$=-d and |d|≥2, even ONE directed source-to-sink path would allow
only a unit update on that path and the two ports. The port allocations
are strictly between their two prescribed values, their sum is unchanged,
and all B bits and fixed incidences stay unchanged. It would give a third
state of $`\widehat{\mathcal R}_B`$, contradicting IR2. Thus the exact criterion is

```math
\text{Same B bits}\iff d_2=-d,\quad |d|=1,\quad\text{the indicated path exists in all of }\Gamma[B].\tag{IR5}
```

This is stronger than the old free-U[B] criterion. It does not claim
that a current with changed formerly-unused internal edges remains in
the old fixed-U fiber. It is a larger physical fiber with the same
original selected-set baseline. Crossing unused edges remain fixed.

## 6. The entire obstructing cut lattice and its forced selected transfer

Fix the old state $`r_0`$ and its original selected bits $`A_0`$ on B. Subtract
all fixed outside incidences, including the old port allocations, from
the original demands $`d_{A_0}`$(v). Call the remaining internal demand $`d_B`$(v).
For every T subset B,

```math
\lambda_0(T)=d_B(T)-3e_{\Gamma[B]}(T)=\mathop{\mathrm{out}}_{x[\Gamma[B]]}(T)\ge0.\tag{IR6}
```

Hence the family of zero-outgoing physical internal shores depends only
on $`A_0`$ and the fixed boundary data, not on the chosen realization of that
same data. It is closed under intersection and union. Indeed the exact
identity for two zero shores is

```math
0=\lambda_0(T\cap T')+\lambda_0(T\cup T')+3e_{\Gamma[B]}(T\setminus T',T'\setminus T).
```

and all terms are nonnegative. This also retains the zero cross-edge
conclusion. Reachability from any vertex is the intersection of all
zero-outgoing shores containing it, so it too is unchanged throughout
this fixed-bit, fixed-boundary fiber. Reoptimizing its internal allocation
alone cannot remove a missing path. **IR7**
Suppose $`d_2`$=-d and d>0. If the path in IR5 is absent, there is a
zero shore T containing $`w_2`$ and excluding $`w_1`$. For ANY opposite-state
realization let $`A_1`$ denote its original selected bits on B. Its internal
demand differs by

```math
d_B^1-d_B^0=-5(\mathbf1_{A_1}-\mathbf1_{A_0})+d e_{w_1}-d e_{w_2}.
```

Testing any such old zero shore gives simultaneously

```math
\begin{gathered}0\le\lambda_1(T)=-5(|A_1\cap T|-|A_0\cap T|)-d,
\\ |A_1\cap T|\le|A_0\cap T|-1.\end{gathered}\tag{IR8}
```

The total selected count on B is unchanged, since d+$`d_2`$=0. There must
therefore be a compensating selected gain outside each tested T. For
any zero shore T' of the opposite realization containing $`w_1`$ and
excluding $`w_2`$, the reverse inequality gives

```math
|A_1\cap T'|\ge|A_0\cap T'|+1.\tag{IR9}
```

These are whole cut-family constraints, not choices of one convenient
path certificate. When |d|≥2, IR2 excludes the corresponding path in
BOTH directions for the two respective states, so both families are
nonempty. For negative d exchange the port labels.

IR6 is an internal capacity, not an original negative-shore identity:
fixed crossing and earlier omitted original incidences may have positive
outgoing allocation. No inclusion between the two complete ORIGINAL
negative families follows from IR8--9 alone.

## 7. The actual charged-path return and its objective scope

Choose the two canonical GP branch realizations in the enlarged sets
of IR2, taking the old realization at $`r_0`$. GP's path
$`v_1-a-b-v_2`$, with currents $`(z,z-z_0,z-\overline b)`$, still represents EXACTLY
the two states. Its proof needs no fixed-unused condition on removed
B-internal edges. Every original incidence is recorded in each whole
branch realization. The old private and retained-pair rows still
descend: their old states are the same two states. The three new-edge
private witnesses use the unchanged S constructions. On retained S,
all previously unused currents are still fixed, except their own private
zero. No new full-pair or quotient lifting assertion is introduced. **IR10**
If IR5 holds, choose the second branch realization by its one-unit
physical path. Every original B bit stays fixed. Its formerly unused
internal edges may now become flexible; this is allowed in the return.
The proof of FS6 is unchanged: the middle-path allocation change is
congruent to d modulo five, lies in [-3,3], and d is ±1, hence it is
d itself. Both new path vertices have fixed INTEGER demands in the
two states. Every compressed comparison with these fixed new demands,
original fixed-$`A_0`$ demands on S less its recorded fixed incidences,
and poles only on retained original S vertices, lifts to the SAME
original selected set $`A_0`$. Its entire original negative family and
primary minimum are therefore unchanged. The old reference lifts
literally, since its canonical branch was not altered. **IR11**
The flexible count and later lexicographic objectives still require
comparison on every original edge, including the released B-internal
ones. A fresh new-vertex pole or an arbitrary critical quotient is not
covered. Repetition requires retaining the same integer-demand return
invariant at each previous replacement. No path-existence, monotone
original-family comparison, bounded-cost or finite-core theorem is
inferred from this internal release or its tight-shore ledger. **IR12**

## 8. The actual difference flow

Fix realizations $`x_0`$,$`x_1`$ of the two states, retaining all fixed crossing
and original exterior incidences. Assume $`d_2`$=-d and, by relabeling the
ports, d>0. Write $`\Delta=\mathbf1_{A_1}-\mathbf1_{A_0}`$ on B. These are the selected bits
of the actual ordinary original vertices in the two branch realizations;
$`A_1`$ is not independently asserted to extend to a global weak reference.
IR8 gives $`\Delta`$(B)=0 and internal demand change

```math
d_B^1-d_B^0=-5\Delta+d e_{w_1}-d e_{w_2}.
```

On each physical edge vw of $`\Gamma[B]`$, orient it toward the end whose
allocation increased, with integer capacity

```math
c(v,w)=\max\{x_0(v,vw)-x_1(v,vw),0\}.
```

Omit zero-capacity edges. An edge has only ONE direction in this graph,
with capacity in {1,2,3}; the paired physical ends are not independent.
Let c also denote the flow which uses its whole displayed capacity.
Its exact INTEGER divergence is

```math
\mathop{\mathrm{div}}c=5\Delta+d(e_{w_2}-e_{w_1}).\tag{ST1}
```

This retains any directed cycles of the actual difference. They cause
no issue in the cut identities or the subsequent integral flows.
For every T subset B let C(T) be the outgoing capacity in this graph.
Then

```math
C(T)\ge5\Delta(T)+d(\mathbf1[w_2\in T]-\mathbf1[w_1\in T])\ge5\Delta(T)-d.\tag{ST2}
```

The first inequality retains all incoming difference-flow capacity.

## 9. Edge-disjoint selected transport inside the actual change

Put P={$`\Delta`$=1}, Q={$`\Delta`$=-1}. Their cardinalities agree. Give each
positive difference edge capacity ONE. Let k(T) count its outgoing
edges. If a=$`\Delta`$(T)>0, ST2 and the bound of three per edge give

```math
3k(T)\ge5a-d.
```

Here 1≤d≤3. If k(T)≤a-1, then 3a-3≥5a-d, so d≥2a+3≥5,
impossible. Hence k(T)≥$`\Delta`$(T). If $`\Delta`$(T)≤0 the same inequality
is immediate from k(T)≥0. Every shore therefore satisfies the exact
unit-capacity transshipment inequalities for divergence $`\Delta`$. Add a
supersource with one unit to each P vertex and a supersink with one
unit from each Q vertex. The ordinary integral maxflow/mincut criterion
gives an integer edge flow g with

```math
0\le g_e\le1,\qquad\mathop{\mathrm{div}}g=\Delta.\tag{ST3}
```

Delete directed cycles and decompose g into unit directed P-to-Q
paths. Each P is the initial endpoint of exactly one path and each Q
is the final endpoint of exactly one path. No physical edge is used
twice, because each physical edge had only one possible direction and
unit capacity. This is a bijection by PHYSICAL EDGE-DISJOINT paths in
the actual allocation-difference support, not just in the larger old
reachability relation. **ST4**
The paths need not be vertex-disjoint. At a vertex outside P union Q,
zero divergence and subcubic degree allow only zero or two used
incidences, so two paths cannot have such a common transit vertex.
A vertex of P union Q can have three used incidences: it may be an
endpoint of one path and a transit vertex of another. Coincidence of
a changed selected vertex with a port endpoint is allowed; ST1--3
already include both contributions there. No endpoint-disjointness
or independent graph matching is inferred.

## 10. Stronger bounded transshipment and its exact remainder

Retain the actual capacities $`c_e`$ rather than replacing them by one.
Set k=5-d. For a=$`\Delta`$(T)>0, ST2 gives

```math
C(T)\ge5a-d\ge(5-d)a.
```

For a≤0, C(T)≥0≥ka. Integral transshipment therefore gives h with

```math
0\le h\le c,\qquad\mathop{\mathrm{div}}h=(5-d)\Delta.\tag{ST5}
```

The literal remaining edge capacities are a nonnegative integer flow:

```math
\mathop{\mathrm{div}}(c-h)=d(\Delta+e_{w_2}-e_{w_1}).\tag{ST6}
```

This is an exact coupled decomposition of the actual difference,
including every edge and every selected-change vertex. It is not a
claim that either piece separately has the original ordinary demand.
In particular for d=1 the guaranteed selected transport has four
units per changed vertex, and the remainder has divergence
$`\Delta`$+$`e_{w_2}-e_{w_1}`$.

In the present three-state trace interface, the same-sum case actually
has d≤2. To see this without a field-state enumeration, let K be the
common integer sum of the two outward port allocations. The allowable
first allocations with that sum form the interval

```math
\max(0,K-3)\le s_1\le\min(3,K).
```

If d≥3, that interval has length at least three, hence K=3.
But then $`\overline b`$=2K-6=0 modulo five, contrary to IR1. Thus d is one or two.
If d=2, the interval has exactly three values: K is two or four, and
the two branch states use the two extremes. Their middle allocation
is the unique missing trace $`z_0`$. This conclusion uses only the two
actual equal sums, the edge-allocation bounds and $`\overline b`$≠0. **ST7**
For d=2, ST5 guarantees div h=$`3\Delta`$. If a flow bounded by c with
divergence $`4\Delta`$ does NOT exist, the exact failed-shore criterion
provides a T with C(T)<$`4\Delta`$(T). Put a=$`\Delta`$(T)>0. ST2 then gives
5a-2≤C(T)≤4a-1, so a=1 and C(T)=3. Let $`I(T)`$ denote the incoming difference-flow capacity. The stronger
first inequality in ST2 forces

```math
\Delta(T)=1,\quad w_1\in T,\quad w_2\notin T,\quad C(T)=3,\quad I(T)=0.\tag{ST8}
```

The outgoing changed support has at most three physical edges, with
their actual capacities summing to three. ALL unchanged physical
crossing edges remain present and fixed in this statement; ST8 does
not say that T is a three-edge cut of $`\Gamma`$ or of the original graph.
This is the precise alternative to a four-unit selected transport.

## 11. What the transport does and does not preserve

Every path in ST4 is directed along an old positive allocation, because
c(v,w)≤$`x_0`$(v,vw). Hence it is a legal one-unit physical allocation
move. Performing the entire path system changes internal totals by
-$`\Delta`$, not by -$`5\Delta`$. Likewise ST5 changes them by -(5-d)$`\Delta`$.
These totals generally have additional defects at the selected-change
vertices. They are not automatically an original two-pole weak set.
The actual opposite branch state uses the FULL divergence ST1, whose
five-unit selected changes and port debt balance exactly.

Thus ST3--8 give simultaneous capacity and disjointness information
which is stronger than separate tight-shore debts. They leave the
original negative-family comparison and flexible-cost return open.
No degree/order bound, original minimum descent, or ordinary-graph
replacement follows just from the path decomposition.

## 12. The exact closest-state choice

Fix the old actual branch allocation $`x_0`$, its selected bits $`A_0`$ on B,
and every original crossing/exterior incidence. Suppose the two allowed
port states have equal integer sums, with differences (d,-d), d>0.
Thus d is one or two by ST7. Suppose the old full physical residual
network on $`\Gamma[B]`$ has NO $`w_2`$-to-$`w_1`$ directed path. When d=2 this
is automatic by IR5. Choose an opposite-state realization $`x_1`$ minimizing

```math
\mathop{\mathrm{dist}}(x_0,x_1)=\sum_{e=vw\in E(\Gamma[B])}|x_0(v,e)-x_1(v,e)|.\tag{SC1}
```

Either end of e gives the same summand. This is a finite nonempty
choice, since all edge allocations belong to {0,1,2,3}. It optimizes
only this branch realization, not the original weak-set objective.

As in ST, put $`\Delta=\mathbf1_{A_1}-\mathbf1_{A_0}`$, P={$`\Delta`$=1}, Q={$`\Delta`$=-1},
k=|P|=|Q|, and orient each nonzero difference toward its increased
allocation end. The resulting capacity $`c_e`$ is in {1,2,3}, with one
direction per physical edge, and

```math
\mathop{\mathrm{div}}c=5\Delta+d(e_{w_2}-e_{w_1}).\tag{SC2}
```

Every c-edge is directed along a positive old allocation. In particular
there is no $`w_2`$-to-$`w_1`$ path in its support. We have k≥1: otherwise
SC2 would decompose into d such port paths and circulations.

The closest-state choice has the following stronger property:

```math
\nexists\,h\in\mathbb Z^{E(\Gamma[B])}\setminus\{0\}:\quad0\le h\le c,\quad\mathop{\mathrm{div}}h=0\ \text{in }\mathbb F_5.\tag{SC3}
```

Indeed, revert $`x_1`$ toward $`x_0`$ by h, increasing the allocation at each
c-edge tail by $`h_e`$ and decreasing its head allocation by $`h_e`$. The new
values lie between $`x_1`$ and $`x_0`$, so all stay in {0,1,2,3}, and the
original paired ends still sum to three. The current boundary changes
by twice div h, which is zero in $`\mathbb F_5`$. Thus all B ordinary modular
conditions and all fixed cut/exterior values remain valid. The two
allowed original ordinary total values are still precisely 2 and 7,
so this is an actual opposite-state realization with fewer total
allocation changes, contradicting SC1. No selected bits were fixed
in making the opposite-state minimization.

In particular c has no directed cycle. It is also weakly connected on
its incident vertices and contains both ports. For a component W,
summing SC2 gives 0=$`5\Delta(W)+d(\mathbf1[w_2\in W]-\mathbf1[w_1\in W])`$. Since 0<d<5, exactly
one port in W is impossible. A nonempty component containing neither
port would itself be a nonzero bounded $`\mathbb F_5`$-null subflow, contrary to
SC3. Thus there is exactly one nonempty component. **SC4**

## 13. Exact maximum selected transport and its entire cut family

For T subset B write C(T),I(T) for its outgoing/incoming c-capacity
and set

```math
\ell(T)=C(T)-5\Delta(T)=I(T)+d(\mathbf1[w_2\in T]-\mathbf1[w_1\in T]).\tag{SC5}
```

Attach a source arc of capacity five to every P vertex and a sink
arc of capacity five from every Q vertex. A cut with old-vertex shore
T has capacity 5k+$`\ell(T)`$, hence at least 5k-d. Put R=$`\mathop{\mathrm{Reach}}_c`$($`w_2`$).
The shore B minus R contains $`w_1`$, avoids $`w_2`$, and has no incoming
c-edge. It attains 5k-d. Thus the maximum is EXACTLY 5k-d, and its
ENTIRE minimum-cut family is

```math
\mathcal N=\{T\subseteq B:I(T)=0,\ w_1\in T,\ w_2\notin T\}.\tag{SC6}
```

Let A=$`\mathop{\mathrm{Anc}}_c`$($`w_1`$) and C=$`\mathop{\mathrm{Reach}}_c`$($`w_2`$). These are disjoint; the
intersection of N is A and the complement of its union is C.
This follows directly from the incoming-closed condition in SC6.
Every maximum integral flow f has unused source capacities $`\mu`$ on P
and unused sink capacities $`\nu`$ on Q, with

```math
\begin{gathered}\mathop{\mathrm{div}}f=5\Delta-\mu+\nu,\qquad0\le f\le c,
\\ \sum\mu=\sum\nu=d,
\\ \mathop{\mathrm{supp}}\mu\subseteq P\cap A,\qquad\mathop{\mathrm{supp}}\nu\subseteq Q\cap C.\end{gathered}\tag{SC7}
```

For the last claim, an unused source arc crossing ANY minimum cut or
an unused sink arc crossing it would prevent saturation of that cut.
Thus every positive $`\mu`$ vertex lies in all its T, and every positive
$`\nu`$ vertex lies in none. Both displayed intersections are nonempty.
The possible coincidences $`\mu`$($`w_1`$)>0 or $`\nu`$($`w_2`$)>0 are retained;
$`\mu`$($`w_2`$)=$`\nu`$($`w_1`$)=0.

For prescribed nonnegative integral $`\mu`$,$`\nu`$ on P,Q of sums d, the exact
feasibility criterion for SC7 is

```math
\ell(T)+\mu(T)-\nu(T)\ge0\qquad(T\subseteq B).\tag{SC8}
```

Indeed use source capacities 5-$`\mu`$(v) and sink capacities 5-$`\nu`$(v).
They are positive because d≤2. Their common total is 5k-d, and
the ordinary cut formula is precisely SC8. Integrality gives f.
For d=2 the two support containments alone are NOT asserted sufficient.

When d=1, every p in P intersect A and q in Q intersect C is feasible
with $`\mu`$=$`e_p`$,$`\nu`$=$`e_q`$. To prove it, l is submodular, has minimum -1,
and its negative sets are exactly N. Negative cuts satisfy SC8 by
membership. The only other failure could have $`\ell(T)`$=0, p outside T,
q inside T. Both T intersect A and T union A are nonnegative: the
first omits p and the second contains q, so neither belongs to N.
But submodularity and $`\ell(A)`$=-1 imply
-1=$`\ell(T)`$+$`\ell(A)`$≥$`\ell(T\cap A)`$+$`\ell(T\cup A)`$≥0, impossible. **SC9**

## 14. At most two connected cores and two disjoint port bundles

Take any maximum f in SC7. Every nonempty weak component W of its
support satisfies

```math
0=5\Delta(W)-\mu(W)+\nu(W).
```

Since $`\mu`$(W),$`\nu`$(W) are between zero and d<5, it follows that
$`\Delta`$(W)=0 and $`\mu`$(W)=$`\nu`$(W). This common value is positive: otherwise
f restricted to W would be a nonzero bounded $`\mathbb F_5`$-null subflow of c,
contrary to SC3. Therefore the number of its nonempty components is
at most d, hence at most two. Every vertex of P union Q lies in one
of them, because its absolute f divergence is at least 5-d≥3. **SC10**
The literal nonnegative remainder r=c-f satisfies

```math
\mathop{\mathrm{div}}r=d(e_{w_2}-e_{w_1})+\mu-\nu.\tag{SC11}
```

It is acyclic because it is supported in c. Decompose its integral
capacities into directed unit paths, treating coincident source and
sink demands as length-zero paths first. No path can go from $`w_2`$ to
$`w_1`$. There are d source units at $`w_2`$ and exactly d sink units in $`\nu`$,
so all those units end in $`\nu`$. The d units in $`\mu`$ then end at $`w_1`$.
Thus r is the sum of two path bundles:

```math
d\text{ paths }w_2\longrightarrow\mathop{\mathrm{supp}}\nu,\qquad d\text{ paths }\mathop{\mathrm{supp}}\mu\longrightarrow w_1.
```

The two bundles have DISJOINT vertex sets. A common vertex would
concatenate a $`w_2`$ prefix with a $`w_1`$ suffix, contradicting the old
path failure. This also handles a zero-length path at $`w_2`$ or $`w_1`$.
Within either bundle paths can overlap, with total multiplicity on
an edge bounded by its actual capacity $`c_e`$≤3. No physical-edge
or vertex disjointness within one bundle is claimed. The bundles
can meet the selected-transfer cores at physical vertices.

There is an additional local physical restriction. At an ordinary
vertex away from $`w_1`$,$`w_2`$ whose bit is unchanged, its complete old
and new allocation totals are both 2 or both 7. In the first case
every incidence allocation lies in [0,2]; in the second each lies
in [1,3]. Hence every incident difference has capacity at most two.
Consequently every capacity-three c-edge not incident to a port
joins P to Q, and is directed from P to Q. Each such vertex has at
most two capacity-three incidences, since three would give integer
divergence +9 or -9 instead of +5 or -5. **SC12**

## 15. Original-source limits

This is a decomposition of the ENTIRE actual opposite-state change;
all ports, original unused crossings and prior fixed exterior remain
literal. The f components can have arbitrary order, and all unchanged
physical edges joining them or crossing a c-minimum shore still exist.
A small number of change-capacity units does not establish a small
physical cut. Likewise applying f or r separately generally leaves
additional defects at the support of $`\mu`$ and $`\nu`$. Their total deficit
is d, not automatically one original two-pole correction.

SC1 does not optimize the original negative-family count, flexible
count or any later lexicographic term. It gives no transfer of those
minima, no bound on a physical affine core, and no replacement of the
original cubic graph. The open forcing step is to control unchanged
attachments or to cancel the remaining defects by an actual original-
source move with a proved comparison of its complete negative family.

## 16. A one-unit part would realize the forbidden middle state

In Sections 16–18, $`r_0,r_1`$ denote residual subflows, as explicitly
defined below; the earlier port-state labels are no longer used.

Keep SC's $`x_0`$,$`x_1`$,c,$`\Delta`$,P,Q,f,$`\mu`$,$`\nu`$ and r=c-f, with d=2. Every
maximum selected transport f has total defect two on each side and
at most two weak components. The residual r decomposes into two paths
from $`w_2`$ to $`\nu`$ and two paths from $`\mu`$ to $`w_1`$, counted with multiplicity.
The two bundles are vertex-disjoint. Zero-length paths at $`w_2`$ or $`w_1`$
are retained, and inside a bundle shared edges retain capacity. **PP1**
The equal port sums are K=2 or K=4. The two allowed states are the
extreme allocation pairs in their length-two interval. Raising the
first old S-end allocation by one and lowering the second by one is
therefore exactly the unique missing trace $`z_0`$. At the B ends this
one-unit change contributes $`e_{w_2}`$-$`e_{w_1}`$ to the allocation totals. **PP2**
Choose a defect vertex p in supp $`\mu`$ and q in supp $`\nu`$. Select one unit
r-path p->$`w_1`$ and one unit r-path $`w_2`$->q. Their sum $`r_0`$ satisfies

```math
0\le r_0\le r,\qquad\mathop{\mathrm{div}}r_0=e_{w_2}-e_{w_1}+e_p-e_q.\tag{PP3}
```

If there were an integer h with 0≤h≤f and

```math
\mathop{\mathrm{div}}h=-e_p+e_q\quad\text{in }\mathbb F_5.\tag{PP4}
```

then h+$`r_0`$≤c would have divergence $`e_{w_2}`$-$`e_{w_1}`$ modulo five.
Apply that bounded subflow to $`x_0`$, decreasing tail allocations and
increasing head allocations, and make the intermediate port change
in PP2. All allocations stay between zero and three with paired ends
summing to three. Every B vertex has its original modular total, since
the internal and port changes cancel modulo five. Every original
incidence outside these internal edges and the two ports stays fixed.
Thus B would realize $`z_0`$ in the FULL released response, contrary to
IR2. This proves that no h in PP4 exists. It does not merely exclude
an integer directed path.

In particular f cannot have two components. By SC10 each would carry
exactly one $`\mu`$ and one $`\nu`$ unit, say at p,q, and its flow would have
integer divergence $`5\Delta_{\rm component}-e_p+e_q`$. It is an h of PP4.
Therefore EVERY maximum f chosen after SC1 is weakly connected and
contains all changed selected vertices P union Q. **PP5**
This conclusion uses the missing physical middle trace in addition to
the closest-state null-subflow argument. It still bounds no component
order and says nothing about unchanged edges crossing its support.

## 17. Cancellation against one common actual singleton exterior

Choose ONE actual realization $`\sigma_*`$ of the ordinary boundary b on S
at the singleton trace $`z_0`$. It may be chosen in the old restricted
response, retaining all internally unused S currents. Keep every fixed
crossing current and every recorded original exterior edge. This is the
same full physical singleton response used in IR2; no selected-bit or
original-minimum property of $`\sigma_*`$ is assumed. **PP6**
For the chosen p,q and $`r_0`$ in PP3, let $`r_1`$=r-$`r_0`$. Since $`\mu`$ and $`\nu`$ have
total two, write

```math
\begin{gathered}\mu=e_p+e_{p'},\qquad\nu=e_q+e_{q'},
\\ \mathop{\mathrm{div}}r_1=e_{w_2}-e_{w_1}+e_{p'}-e_{q'}.\end{gathered}\tag{PP7}
```

Repeated p=p' or q=q' is allowed. The two defect supports lie in the
disjoint sets $`\mathop{\mathrm{Anc}}_c`$($`w_1`$) and $`\mathop{\mathrm{Reach}}_c`$($`w_2`$), so every p or p' differs
from every q or q'. Coincidences p=$`w_1`$ or q=$`w_2`$ simply use an empty
path. The analogous coincidences for p',q' are allowed too.

Glue $`\sigma_*`$ to the middle trace. On B define $`\alpha_0`$ by applying $`r_0`$
to the OLD internal allocation $`x_0`$, and define $`\alpha_1`$ by reverting
$`r_1`$ from the NEW allocation $`x_1`$ toward $`x_0`$. Both are legal because
0≤$`r_0`$,$`r_1`$≤c. Relative to the old and new respective B totals,
their integer changes after the middle port adjustment are

```math
\begin{gathered}\alpha_0:\ -\mathop{\mathrm{div}}r_0+(e_{w_2}-e_{w_1})=-e_p+e_q,
\\ \alpha_1:\ \mathop{\mathrm{div}}r_1-(e_{w_2}-e_{w_1})=e_{p'}-e_{q'}.\end{gathered}\tag{PP8}
```

Thus the original selected bits on B are respectively $`A_0`$ and $`A_1`$.
The modular current boundaries of the FULL original assignments are

```math
\mathop{\mathrm{div}}\alpha_0=2(e_q-e_p),\qquad\mathop{\mathrm{div}}\alpha_1=2(e_{p'}-e_{q'}).\tag{PP9}
```

Here the original cubic graph has zero target boundary; all earlier
pushed boundary terms have canceled against the recorded exterior.
Every vertex of S has its ordinary target, since $`\sigma_*`$ is an actual
ordinary shore realization at $`z_0`$. All previously omitted vertices
retain their actual original values and are not poles. Consequently
both rows belong to the original corrected weak class of ML, with
literal ordinary totals 2/7 and positive/negative pole totals 3/8
and 1/6. No new gadget vertex or quotient lifting is involved.

Because $`x_1`$=$`x_0`$-c and $`r_1`$=c-f-$`r_0`$, the internal allocations satisfy

```math
\alpha_1=\alpha_0-f.
```

They agree on EVERY original edge outside the support of f, including
the cut, $`\sigma_*`$, internally unused retained S edges and all prior
fixed exterior edges. The support of f is connected by PP5. These are
two actual original pair rows with one common whole exterior; their
pole pairs need not share a vertex or have the same orientation. **PP10**

## 18. The complete original selected and negative-family comparison

Let $`\sigma`$ be the selected-bit change on S between $`\sigma_*`$ and the
original reference, extended by zero outside S. Extend $`\Delta`$ on B by
zero elsewhere. The original selected indicators of the two rows are

```math
a^{(0)}=a_0+\sigma,\qquad a^{(1)}=a_0+\sigma+\Delta.\tag{PP11}
```

They do not depend on which defect units p,q or which residual paths
were selected. Their total original selected counts are the required
bisection count, so $`\sigma`$(S)=$`\Delta`$(B)=0. This also follows by summing
the ordinary integer totals: both old poles were in S, their signed
corrections sum to zero, and the three traces have the same integer
port-allocation sum in the d=2 case.

For every ORIGINAL shore $`Y`$, let $`\lambda_a(Y)=d_a(Y)-3e_G(Y)`$, with ordinary demand $`d_a(v)=7-5a(v)`$. Then the entire families are computed by

```math
\begin{gathered}\lambda_{a^{(0)}}(Y)=\lambda_{a_0}(Y)-5\sigma(Y),
\\ \lambda_{a^{(1)}}(Y)=\lambda_{a_0}(Y)-5\sigma(Y)-5\Delta(Y).\end{gathered}\tag{PP12}
```

Each row is weak, so all these residuals are at least -1 and its
negative family consists of ALL shores where its residual is -1.
The absent original nowhere-zero five-flow makes each family nonempty.
A negative shore of a corrected pair row must contain its positive
pole and avoid its negative pole, by the nonnegative outgoing
allocation formula in ML.

Every choice p in supp $`\mu`$ and q in supp $`\nu`$ in PP3 is available, and
$`\alpha_0`$ always has the SAME selected set $`a^{(0)}`$. Hence EVERY negative
shore for $`a^{(0)}`$ contains supp $`\nu`$ and avoids supp $`\mu`$. For $`\alpha_1`$ the
remaining defect units p',q' range over the same respective supports
as p,q vary, including the repeated-unit case. Thus EVERY negative
shore for $`a^{(1)}`$ contains supp $`\mu`$ and avoids supp $`\nu`$. The two complete
negative families are disjoint.

Since their residual difference is -5 $`\Delta`$(Y), PP12 gives the strict
whole-family transfer constraints

```math
\Delta(Y)\le-1\quad(Y\in\mathcal B(a^{(0)})),\qquad\Delta(Y)\ge1\quad(Y\in\mathcal B(a^{(1)})).
```

For example, a negative shore of $`a^{(0)}`$ has residual -1; it cannot be
negative for $`a^{(1)}`$, so its latter integral residual is nonnegative.
Thus -1-5 $`\Delta`$(Y)≥0, which is the first inequality. The reverse
calculation gives the second. This concerns all ORIGINAL shores,
not only internally closed sets or a list of selected witnesses.

## 19. What remains open

The common singleton-shore selected change $`\sigma`$ is actual but need
not be zero. Therefore neither new selected set is asserted to attain
the original primary minimum. The exact original negative-family
counts are the full counts in PP12. The flexible cost also involves
every original changed edge and is not determined by the number of
connected transport cores. No term associated to $`\sigma`$ has been
canceled from an objective sum.

The two-row construction resolves the extra-pole cancellation for
this d=2 branch and strengthens the family constraints. It does not
force a minimum decrease, a small physical separator or bounded core
order. The d=1 equal-sum branch has a different missing-state integer
port sum and is NOT included in this middle-state argument.

## Written-proof review and remaining scope

The author derived and read every line of the five complete scratch proofs. The coordinating and three-flow reviewers independently read and passed FS1–7, IR1–12, ST1–8, SC1–12 and PP1–12. The reviews retained the complete BC/ML/GP source audits and checked both physical edge ends, all original fixed incidences, simultaneous full-internal release, the whole cut and defect families, the closest-state modular-null exclusion, and the literal original pair-row return. The capacity-one three-flow transport argument motivated the selected-deficit formulation; its capacities, owner profiles and one-unit conclusions are not substituted for this capacity-three cubic source.

The exact reviewed scratch hashes are:

- FS: `9f5eaa88fca412518514a1187c783c51524fde7d29724838a2636f253552c371`.
- IR: `30aee54b1a989a05bf513c21885d77cee88f0d3fc2437efd7cb577d1961ac0a3`.
- ST: `b3ba859d4a6827e84ec338783dc9b04bfe7d0ddc192eca1566c507eac02c75b7`.
- SC: `a4b819457638da5f36bb660419c85610ad47d491c717fdb3ef05da7e9785f5bd`.
- PP: `dc44c4bed36a120ca968f26cd1a3f7e72a1ba8b18d26c83e2a48fe4668214eb3`.

The author, coordinating reviewer and three-flow reviewer read and passed the entire saved mathematical conversion and both complete navigation diffs. The final receipt-only edit records those completed reviews. The complete original negative-family formulas retain the common singleton-exterior change. No favorable original objective comparison, bounded physical core, numerical proof, new external theorem or formal verification is claimed.
