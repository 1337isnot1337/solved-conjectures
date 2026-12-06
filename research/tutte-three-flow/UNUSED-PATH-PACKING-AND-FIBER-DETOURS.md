# Unused-path packing and exact fiber detours

**Reviewed partial research, December 1, 2026.** The original attachment
rank forces at least $`\lceil(5k+6z)/32\rceil`$ vertex-disjoint unused
physical paths. A joint refinement of the two branch realizations,
keeping the original selected set fixed on the old side, supplies two
integer potentials and a precise cycle-switch obstruction. The packed
paths need not have the orientation, free support or endpoint
comparability required for that switch.

Use the [original DC/CQ transfer and attachment rank](MINIMAL-TRANSFER-RANK-AND-CHARGE.md#11-independent-attachment-directions-of-the-minimal-transfer),
the [released physical fiber](INTERNAL-RELEASE-AND-SELECTED-TRANSFER.md#2-the-enlarged-integer-fiber-and-the-full-internal-path-gate),
and the [closest-state construction](INTERNAL-RELEASE-AND-SELECTED-TRANSFER.md#9-a-closest-opposite-state-gives-one-connected-transfer-core).
Every unused incidence and recorded fixed edge remains part of the
source. No original-order bound is claimed.

## 1. Original attachment rank supplies disjoint physical paths

Let $`F`$ be the physically expanded connected core in original $`G`$.
Put $`A=V(F)`$, with $`z`$ neutral path vertices and $`2k`$ changed
selected vertices. Every $`F`$ vertex has used degree at least two,
and original degree is at most five. Thus

```math
\deg_{G\setminus F}(v)\le3\qquad(v\in A).\tag{PT1}
```

Every component $`C_i`$ of the spanning graph $`G\setminus F`$
meets $`A`$. With $`n_i=|C_i\cap A|`$, CQ12 gives

```math
a(F)=\sum_i(n_i-1).\tag{PT2}
```

Choose a tree $`T_i\subseteq C_i`$ spanning $`C_i\cap A`$, then
prune leaves outside $`A`$. If $`n_i=1`$, use the single terminal.
These are actual trees of unused original edges, without contraction.
Their degrees are at most five; terminal degrees are at most three.
An $`A`$-path has two distinct endpoints in $`A`$ and no internal
vertex in $`A`$.

Here is the full packing argument. Root each tree. Among all remaining
$`A`$-paths choose a path $`P`$ whose vertex nearest the root,
$`v`$, has greatest depth. Any remaining path intersecting $`P`$
must contain $`v`$: otherwise it lies below $`v`$ in one component
of $`T_i-v`$, and its nearest-to-root vertex has greater depth.
Record $`P,v`$, delete all paths containing $`v`$, and repeat.
Every later recorded path is disjoint from $`P`$, since all paths
intersecting it were deleted. At termination the recorded vertices
$`X`$ meet every $`A`$-path, with one distinct vertex per recorded
path. Consequently

```math
|X|=\nu,\qquad
\nu\text{ recorded paths are pairwise vertex-disjoint},\qquad
|A\cap C|\le1\text{ for every component }C\text{ of }T-X.
\tag{PT3}
```

This packing is optimal in these trees: any transversal must meet its
$`\nu`$ disjoint paths, and $`X`$ has size $`\nu`$.

For a nontrivial tree put $`X_i=X\cap V(T_i)`$. It is nonempty.
Exact forest counting gives

```math
c(T_i-X_i)=1+\sum_{x\in X_i}(\deg_{T_i}(x)-1)-e_{T_i}(X_i).
```

There is at most one surviving terminal per component, so

```math
\begin{aligned}
n_i-1
&\le\sum_{x\in X_i\setminus A}(\deg_{T_i}(x)-1)
 +\sum_{x\in X_i\cap A}\deg_{T_i}(x)-e_{T_i}(X_i)
\\ &\le4|X_i\setminus A|+3|X_i\cap A|-e_{T_i}(X_i).
\end{aligned}\tag{PT4}
```

Singleton trees contribute zero. Sum and apply CQ14:

```math
a(F)\le4\nu-|X\cap A|-e_T(X)\le4\nu,\qquad
\boxed{\ \nu\ge\left\lceil\frac{a(F)}4\right\rceil
\ge\left\lceil\frac{5k+6z}{32}\right\rceil.\ }\tag{PT5}
```

These are pairwise vertex-disjoint original paths, including endpoints.
Their edges are outside $`F`$ and interiors outside $`V(F)`$.
Unrelated exterior cycles already contribute zero to PT2.

## 2. A joint refinement preserving the original selected set

Now use the literal released free internal branch from IR/PS. Every
free comparison edge represents its labelled original path. Its
original interior vertices have exactly one outgoing free incidence
in every feasible realization, so the path is coherent. Keep all
recorded fixed edges, other branch domains and fixed crossing currents
fixed, with the two variable port states prescribed.

Let $`D_0`$ range over old-port-state realizations with precisely the
original selected set $`A_0`$ at every original vertex. Keep the old
original pole pair and every exterior current fixed. This finite family
contains the source reference. All its members have the same original
integer outdegrees and selected set, hence the same complete negative
family, reachability extrema and original objective. These are the
[actual LG statements](ORIGINAL-MINIMUM-AND-TWO-STATE-COMPRESSION.md#1-the-global-lift-and-every-poleowner-case)
and the [exact PS3–5 fiber](ORIGINAL-MINIMUM-AND-TWO-STATE-COMPRESSION.md#17-the-original-selected-set-and-the-exact-integer-orientation-fiber).
**PT6**

Let $`D_1`$ range over all allowed opposite-port-state realizations
in the same literal free domain. This family is nonempty by the
two-state response; it need not have selected set $`A_0`$.
Minimize jointly over the two finite families

```math
\ell(D_0,D_1)=
\text{number of changed original internal physical edges}.\tag{PT7}
```

Equivalently a comparison edge has positive weight equal to its
original path length. A previous minimum in comparison-edge count
need not be this refined minimum.

For a minimizing $`D_0`$, its $`D_1`$ is still a closest opposite
state. Reverting a nonempty binary $`\mathbb F_3`$-null subset
of changed edges would decrease the positive physical cost. Such a
subset uses an entire expanded path or none: at an original path
interior it has only the two free path incidences. Thus DT11–13 and
DC continue to apply. In the path-obstructed case $`k\ge1`$
persists: feasibility of the opposite port state with fixed $`A_0`$
is an integer-degree cut property, independent of its realization
in the old fiber. No minimum is transferred to a different selected
set. **PT8**

The original private witnesses and cut profile do not depend on
$`D_0`$. CQ applies to the resulting DT/JR core and its actual
pair rows, so PT5 applies after this refinement too.

## 3. Two integer potentials on the free domain

Let $`J`$ be the changed original internal edge set of a minimizing
pair. For $`s=0,1`$ orient the free physical graph as $`D_s`$ and
assign cost $`-1`$ on $`J`$, $`+1`$ on its free complement.
Reversing a directed cycle $`C`$ in $`D_s`$ preserves every
integer outdegree, port and fixed edge, hence stays in the same
allowed family. Its exact change in PT7 is

```math
|C\setminus J|-|C\cap J|.\tag{PT9}
```

There is no negative-cost directed cycle in either state. Add a formal
source with a zero-cost arc to every vertex. Shortest-walk distances
are finite: erase nonnegative cycles to leave a simple walk in a
finite graph. These integer distance functions $`\pi_s`$ satisfy,
on every actual free edge $`u\to v`$ in $`D_s`$,

```math
\pi_s(v)-\pi_s(u)\le
\begin{cases}-1,&e\in J,\\1,&e\notin J.\end{cases}\tag{PT10}
```

The formal source arcs are not physical switches. For an edge
$`u\to v`$ of $`F`$, oriented in $`D_0`$, the two states are
opposite, giving

```math
\pi_1(v)-\pi_1(u)\ge1,\qquad
\pi_0(u)-\pi_0(v)\ge1.\tag{PT11}
```

For an unchanged free edge the orientations coincide and both forward
potential differences are at most one. This does not bound their
absolute values or the difference $`\pi_1-\pi_0`$ on that edge.

## 4. Exact physical detours in either direction

Take a PT5 packed path $`L`$ lying wholly in the literal free internal
branch, unchanged between the states and directed in their common
orientation. Suppose a directed $`D_0`$ path $`Q_0\subseteq F`$
joins its endpoints. Their union is a physical cycle, since the
interior of $`L`$ avoids $`V(F)`$.

If their endpoint orders agree, $`L`$ together with reversed $`Q_0`$
is directed in $`D_1`$. If the orders disagree, $`L\cup Q_0`$
is directed in $`D_0`$. Reversing this cycle changes PT7 by
$`|L|-|Q_0|`$. Therefore in both cases

```math
|L|\ge|Q_0|.\tag{PT12}
```

This also follows by summing PT10–11. It holds for every eligible
$`L`$ and every directed core path between its endpoints. A strictly
shorter connection would contradict the refined minimum through the
displayed source-preserving cycle. Equal lengths only give a tie.

The exact integer divergence of $`F`$ gives the selected-height
ledger, with $`P,Q`$ now denoting the changed vertex sets of DC1:

```math
\begin{aligned}
|E(F)|&\le\sum_{uv\in F}(\pi_1(v)-\pi_1(u))
\\ &=3\left(\sum_{v\in Q}\pi_1(v)-\sum_{v\in P}\pi_1(v)\right)
 +\pi_1(p)-\pi_1(q).
\end{aligned}\tag{PT13}
```

## 5. The complete response of the disjoint unused paths

This statement uses any fixed original orientation $`D`$ and any
of the PT5 paths. Fix every edge outside $`F`$ and these paths,
and require the modular boundary to agree with $`D`$ at every
original vertex outside $`A=V(F)`$. Every outside owner or pole
keeps its boundary; no defect outside $`A`$ is repaired here.

Let $`x_e\in\{0,1\}`$ record whether a $`D`$ current is reversed.
Over $`\mathbb F_3`$ this changes $`1`$ to $`-1`$, a change of
$`+1`$, so the boundary increment is the $`D`$-oriented incidence
sum of selected edges. At an internal path vertex only its two path
edges can change. Opposite directions give $`x_1=x_2`$; equal
directions give $`x_1+x_2=0`$, whose only binary solution is zero.

A directed path consequently has exactly two states: reverse all its
edges or none. A path with a directional turn has only its unchanged
state, since zero propagates from the turn through its two-edge
equations. The fixed third, fourth or fifth incidences cancel in the
boundary difference; they are retained in the original graph. **PT14**

A directed path $`s\to t`$ contributes $`e_s-e_t`$ when active,
with zero internal integer divergence change and unchanged internal
selected bits. Independent path choices have exact multiplicity
response

```math
\prod_{\text{directed packed paths }s\to t}
(1+X^{e_s-e_t})\quad\text{in }\mathbb Z[\mathbb F_3^A].\tag{PT15}
```

Integer coefficients count physical choices; modular cancellation
does not stand for absence. If core edges may also reverse, multiply by

```math
\sum_{I\subseteq E(F)}X^{\partial_D I}.
```

The coefficient at a prescribed $`t\in\mathbb F_3^A`$ counts
exactly the nonzero orientations with that increment and the fixed
exterior. It fixes only the modular boundary and may change selected
bits on $`F`$. It therefore cannot automatically enter PT6's
same-$`A_0`$ family. PT9–12 separately use literal directed cycles
with zero integer divergence change everywhere. **PT16**

## 6. The remaining simultaneous selection requirement

Unused by $`F`$ does not mean unchanged between $`D_0,D_1`$:
a packed path can use $`J\setminus F`$, port remainders, fixed
internal edges or recorded exterior edges. Disjointness also does
not imply direction or comparable endpoints in the directed core.
PT12 makes none of these substitutions.

The result gives a forbidden configuration, not its forced existence.
A contradiction by this method requires an unchanged, free, directed
connection shorter than a comparable core path. PT14–16 show why
undirected rank alone does not provide its switch factors. Activating
additional original edges at a turn changes the physical response
and needs a separate proof. No original-objective decrease, upper
attachment bound or graph-order conclusion is established.

## Written-proof review

The author, coordinating reviewer and five-flow reviewer read the
complete PT1–13 scratch proof. The five-flow reviewer also read the
complete PT14–16 addendum; its source interfaces were reopened in
IR2/DT11–13, LG4–5 and the full PS3–5 exact integer fiber. The reviews
retain the complete DC/CQ original-source audits. They checked the
packing/transversal count, same-$`A_0`$ refinement, both potential
signs, physical detours and exact path response. No new external
theorem is imported; no formal or computational verification is claimed.

The author, coordinating reviewer and five-flow reviewer also read the
entire saved PT1–16 proof and complete README navigation diff. Both
independent saved reviews passed; the author and five-flow reviewer
verified the physical hashes and all five exact dependency headings.
Only this receipt paragraph changed after the saved passes.
