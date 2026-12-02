# Unbounded cores at the two-state change interface

**Research workpad, December 1, 2026.** The following explicit family shows
that the local constraints on a closest opposite-state change do not bound
the order of its connected selected-transfer core. It satisfies the exact
two-state response condition, cubic incidence, ordinary conservation,
equal-sum two-unit port change, absence of every bounded modular-null
subflow, and the capacity-three forest/capacity-two order restrictions.

This is a family of physical cubic **fragments with specified boundary
incidences**. It is not a construction of a full flow-critical graph, a
complete private-response family, or an original minimum. In particular,
the number of fixed physical boundary incidences grows. The two free
attachment edges are not the entire physical cut.

The interface being tested is the [closest-state and selected-transport
argument](INTERNAL-RELEASE-AND-ORIGINAL-PAIR-ROWS.md#12-the-exact-closest-state-choice).
All claims below have direct proofs independent of the existence of a
global critical source.

## 1. The physical fragment and its two allocations

Fix an integer $`k\ge2`$. The internal graph is the path with vertex order

```math
P_0,Q_0,P_1,Q_1,\ldots,P_{k-1},Q_{k-1}.
```

Name its edges $`a_i=P_iQ_i`$ for $`0\le i\lt k`$ and
$`b_i=P_iQ_{i-1}`$ for $`1\le i\lt k`$. Put
$`w_1=P_0`$ and $`w_2=Q_{k-1}`$. Add one fixed boundary incidence at
every vertex and one additional free boundary incidence at each port.
Every vertex now has exactly three physical incidences. Each boundary
incidence belongs to a different edge leading outside the fragment.

An allocation at an edge end is an integer $`x\in\{0,1,2,3\}`$;
the allocation at its other end is $`3-x`$. Its outward current is
$`j=2x-3\in\mathbb F_5^\times`$. Thus allocations zero and three
are allowed, with currents $`2`$ and $`3`$, respectively. At a cubic
ordinary vertex, conservation is equivalent to its allocation total
being two or seven. Call the total-two vertices selected.

The fixed boundary allocations are two at every $`P_i`$, one at
$`Q_i`$ for $`i\lt k-1`$, and two at $`Q_{k-1}`$. Denote the two
free allocations at $`w_1,w_2`$ by $`u,v`$.

Define the old state $`x_0`$ by giving every $`a_i`$ allocation three
at $`P_i`$ and zero at $`Q_i`$, and every $`b_i`$ allocation two
at $`P_i`$ and one at $`Q_{i-1}`$. Set $`(u,v)=(2,0)`$.
The totals are

```math
\begin{aligned}
P_0 &: 3+2+2=7, & P_i\ (i\ge1)&:3+2+2=7,
\\ Q_i\ (i\lt k-1)&:0+1+1=2,
&Q_{k-1}&:0+2+0=2.
\end{aligned}
```

Define $`x_1`$ by giving every internal edge allocation zero at its
$`P`$ end and three at its $`Q`$ end. Keep all fixed boundary
allocations and set $`(u,v)=(0,2)`$. The totals are

```math
\begin{aligned}
P_0 &:0+2+0=2, & P_i\ (i\ge1)&:0+0+2=2,
\\ Q_i\ (i\lt k-1)&:3+3+1=7,
&Q_{k-1}&:3+2+2=7.
\end{aligned}
```

These are ordinary conserved nowhere-zero current assignments on the
fragment, with selected sets $`A_0=\{Q_i\}`$ and $`A_1=\{P_i\}`$.
Every unspecified exterior end has the paired allocation three minus
the displayed interior-end allocation; no exterior conservation claim
is made.

## 2. The full released response has exactly two states

Allow every internal edge to vary, retaining only the fixed boundary
allocations. The sum of their outward currents is

```math
k-(k-1)+1=2.
```

Internal currents cancel when all vertex equations are summed. Therefore

```math
2+(2u-3)+(2v-3)=0\pmod5,
\qquad u+v\equiv2\pmod5.
```

Since $`0\le u+v\le6`$, this means exactly $`u+v=2`$. The entire
possible trace universe is consequently

```math
(u,v)=(2,0),\ (1,1),\ (0,2).
```

The free outward current sum is $`-2\ne0`$ in $`\mathbb F_5`$,
so this is a genuine three-state nonzero effective boundary.

At $`P_0`$, let $`z`$ be the allocation on $`a_0`$. Its complete
ordinary equation is $`z+2+u\in\{2,7\}`$. For the old state
$`u=2`$, it forces $`z=3`$; for the new state $`u=0`$, it forces
$`z=0`$. For the middle state $`u=1`$, it would force

```math
z+3\in\{2,7\},\qquad z=-1\ \text{or}\ z=4,
```

neither of which is an allowed allocation. Equivalently, its fixed and
free currents are $`1`$ and $`-1`$, forcing the current on $`a_0`$
to be zero. Solving $`2z-3=0`$ modulo five gives $`z=4`$, the one
residue omitted from the allocation range. This does not forbid an
allocation of zero.

Both remaining states were explicitly constructed above. For any fixed
boundary currents, two conserved assignments on an internal tree differ
by a circulation and hence coincide, by removing leaves successively.
The allocation-to-current map is injective on $`\{0,1,2,3\}`$.
Thus each remaining state has exactly one realization, and $`x_1`$ is
automatically the closest opposite realization to $`x_0`$ in allocation
distance. No internal edge was kept fixed to obtain this conclusion.

## 3. An arbitrarily large connected change core

Orient each changed edge from its decreased to its increased allocation
end, and let $`c`$ be its positive change. Thus

```math
a_i:P_i\longrightarrow Q_i,\quad c(a_i)=3;
\qquad b_i:P_i\longrightarrow Q_{i-1},\quad c(b_i)=2.
```

Writing $`\Delta=1_{A_1}-1_{A_0}`$, direct computation gives

```math
\mathop{\mathrm{div}}c
 =5\Delta+2(e_{w_2}-e_{w_1}).
```

Indeed the divergences at $`P_0,Q_{k-1}`$ are three and minus three;
all other $`P,Q`$ divergences are five and minus five. In the full
old internal residual network, $`Q_{k-1}`$ has no outgoing arc:
its only internal incidence has old allocation zero. In particular,
there is no residual path $`w_2\to w_1`$.

There is no nonzero integer subflow $`0\le h\le c`$ with divergence
zero modulo five. At a leaf of the internal tree its sole value is
between zero and three, and must be zero modulo five, hence zero.
Delete that edge and repeat. This proves the exact bounded-subflow
exclusion used for closest opposite states.

Attach a source arc of capacity five to each $`P_i`$ and a sink arc
of capacity five from each $`Q_i`$. Every internal arc goes directly
from $`P`$ to $`Q`$, and their total capacity is
$`3k+2(k-1)=5k-2`$. Taking $`f=c`$ attains this upper bound while
respecting every source and sink capacity. It is the unique maximum:
attaining the total internal capacity requires saturating every edge.
Its defects and remainder are exactly

```math
\mu=2e_{P_0},\qquad \nu=2e_{Q_{k-1}},\qquad r=c-f=0.
```

The two residual bundles consist of the permitted zero-length paths at
the ports. The support of $`f`$ is one connected core on $`2k`$
vertices, with no bound as $`k`$ grows.

Moreover, its capacity-three graph is a matching of $`k`$ disjoint
edges. Contracting those edges only to describe the component index
graph, the capacity-two arcs form the directed chain
$`k-1\to k-2\to\cdots\to0`$. Both the high-capacity forest and
its acyclic component order therefore hold, even with all high-capacity
trees of order two.

## 4. The same construction with every fixed crossing saturated

In the first version the fixed crossing allocations are one or two.
They therefore cannot be described as retained unused edges under the
original-source saturation lemma. This can be corrected at the local
fragment level without changing any response or any changed edge.

For each fixed incidence at a core vertex $`v`$, with its prescribed
allocation $`t\in\{1,2\}`$, add a new ordinary vertex $`R_v`$ and
replace that incidence by the internal spoke $`vR_v`$. Give the spoke
allocations $`t,3-t`$ at $`v,R_v`$. The other two incidences at
$`R_v`$ are fixed boundary edges. Give both allocation zero if
$`t=1`$, and both allocation three if $`t=2`$. The complete totals
at the new vertex are respectively

```math
t=1:\quad 2+0+0=2;
\qquad t=2:\quad 1+3+3=7.
```

All these new fixed boundary edges are saturated. In every ordinary
conserved realization their fixed currents force the spoke current
uniquely. In allocation terms, its $`R_v`$-end value $`z`$ satisfies
$`z\in\{2,7\}`$ in the first case, forcing $`z=2`$; in the
second case $`z+6\in\{2,7\}`$, forcing $`z=1`$. Thus the original
core-end allocation remains exactly $`t`$, even though every internal
edge, including every spoke, is released.

The enlarged internal graph is a tree on $`4k`$ vertices. Its full
response is still precisely the two states already proved; both are
unique. Every new vertex has unchanged selected status, every spoke
has zero change, and $`c,f,\mu,\nu`$ and their $`2k`$-vertex core
are unchanged. The old full internal residual network still has no
path from $`w_2`$ to $`w_1`$: its only additional excursions from
the original path are into leaf spokes, which cannot lead to another
core vertex. The enlarged physical cut has $`4k`$ fixed saturated
edges and the two free edges.

This upgrade does not construct a critical private-response support.
For example, the comparison graph consisting of this internal tree
and the two free attachments has leaf spokes and hence bridges. The
global support restrictions previously proved from private witnesses
are additional hypotheses, and are not asserted here.

## 5. What this excludes and what remains

The first physical fragment has $`2k+2`$ boundary edges: two free
attachment edges and $`2k`$ fixed edges. If $`U`$ consists of the
internal path and the two free edges, then $`\lvert\delta_U(B)\rvert=2`$,
whereas the full physical cut has size $`2k+2`$. These fixed crossing
incidences are part of the literal cubic allocation data; they cannot
be omitted when comparing to a physical small-cut hypothesis. The
enlarged version makes all fixed crossings saturated while retaining
the same distinction, with full cut size $`4k+2`$.

Thus the listed local two-state, balance, cubic-degree, closest-change,
bounded-subflow and transport constraints admit arbitrarily large
connected cores. They cannot alone prove a finite-core bound. A successful
forcing argument must use additional global information, such as the
actual critical private/pair responses or the entire original objective
and its exterior weights. This construction makes no assertion that
those global hypotheses admit the displayed fragments.

The author, coordinating reviewer and three-flow reviewer read and
checked the complete construction, including the saturated cubic extension.
This is a scoped obstruction to a proposed inference, not a resolution
or counterexample to the five-flow conjecture. No external theorem,
computation, or formal verification is used.
