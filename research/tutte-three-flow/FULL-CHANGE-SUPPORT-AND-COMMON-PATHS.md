# Full change support and paths common to both states

**Reviewed partial research, December 1, 2026.** This extends the original
attachment calculation from the three-unit core to the entire changed
support, including both changing ports. The resulting unused paths are
unchanged in both states. A common orientation fiber preserves the
original selected set, but does not automatically preserve the former
fixed exterior or its singleton-shore realization.

## 1. The complete physical change

Use the original graph and the fully expanded source of
[DT1--13 and JR1](INTERNAL-RELEASE-AND-SELECTED-TRANSFER.md#5-actual-changed-edges-and-the-integer-debt).
The old global orientation is $`D_0`$, with original selected set
$`A_0`$ and prescribed error $`a_0=\partial D_0-\beta`$ supported
at the two old poles. The branch excludes those poles. Let $`J`$ be
the closest opposite branch's changed internal edges, oriented in
$`D_0`$, and put

```math
\partial_{\mathbb Z}J=3\delta+e_{b_1}-e_{b_2},\qquad
\delta=\mathbf1_P-\mathbf1_Q,\qquad |P|=|Q|=k\ge1. \tag{CC1}
```

There is no old directed internal path from $`b_1`$ to $`b_2`$.
The original expansions of the two changing ports run
$`v_1\to b_1`$ and $`b_2\to v_2`$. Their interiors are disjoint
from each other, from the branch's internal paths, and from the old
poles. The retained exterior endpoints $`v_1,v_2`$ may coincide.
Keep every unused original edge and every recorded attachment.

Let $`K`$ be $`J`$ together with these two port paths. It is
connected: DT12--13 decompose $`J`$ into its connected three-unit
core and paths from $`b_1`$ to that core and from that core to
$`b_2`$. Set $`s=|\{v_1,v_2\}|\in\{1,2\}`$. Exactly,

```math
\partial_{\mathbb Z}K=3\delta+e_{v_1}-e_{v_2}. \tag{CC2}
```

Define $`\widehat D_1`$ on the WHOLE original graph by reversing
exactly $`K`$ in $`D_0`$. On the branch this is the chosen opposite
state; the two port paths reverse, and every other edge is unchanged.
Thus this is an actual nonzero orientation, with

```math
\partial\widehat D_1=\beta+a_0+e_{v_1}-e_{v_2}
\quad\text{over }\mathbb F_3. \tag{CC3}
```

It need not be an original two-pole reference. If $`v_1=v_2`$,
its prescribed error is the old one; that equality alone supplies no
comparison of the two selected sets or original potentials.

## 2. Null subsets and the exact original degree ledger

The closest-state source says that $`J`$ has no nonempty binary
$`\mathbb F_3`$-null subset. If $`s=2`$, a null subset of $`K`$
cannot use either port path: each exterior endpoint has degree one
in $`K`$, and the degree-two port interiors propagate its exclusion.
It would therefore be a null subset of $`J`$. Hence $`K`$ is
binary-null-free. **CC4**

If $`s=1`$, the whole $`K`$ is null modulo three. A null subset
uses both port paths or neither, by the common exterior endpoint
and their degree-two interiors. A nonempty subset using neither
contradicts null-freeness of $`J`$. For a proper subset using both,
its nonempty complement is a null subset of $`J`$. Consequently
the only null subsets of $`K`$ are empty and the whole set. **CC5**

Write $`W=P\cup Q`$ and
$`z=|V(K)\setminus(W\cup\{v_1,v_2\})|`$. All these $`z`$
vertices are original nonpoles. The
[original minority bound](MINIMAL-TRANSFER-RANK-AND-CHARGE.md#2-suppression-uses-the-original-minority-bound)
and CC2 give degree exactly two at each of them. At a vertex of
$`W`$, the used degree is $`3+2t_v`$, where $`t_v\in\{0,1\}`$
is its used minority degree. Put $`t=\sum_{v\in W}t_v`$.
The exterior endpoints have total used degree two, including when
they coincide. Therefore

```math
|V(K)|=2k+z+s,\qquad |K|=3k+t+z+1. \tag{CC6}
```

For $`s=2`$, suppress the $`z`$ directed neutral paths. The
connected graph has $`2k+2`$ vertices and $`3k+t+1`$ labelled
edges, still binary-null-free. The proved
[augmentation-ideal bound](MINIMAL-TRANSFER-RANK-AND-CHARGE.md#3-a-self-contained-binary-zero-sum-bound)
gives $`3k+t+1\le2(2k+1)`$. For $`s=1`$, suppress also the
common exterior vertex. The remaining graph has $`2k`$ vertices,
$`3k+t`$ edges and only the empty and whole null subsets. Deleting
one edge leaves a null-free family in incidence rank at most
$`2k-1`$. Thus

```math
t\le k+1\quad(s=2),\qquad t\le k-1\quad(s=1). \tag{CC7}
```

Suppression retains labelled physical expansions. A loop would be a
directed binary-null cycle; in CC5 it would be proper because
$`k\ge1`$ and both signs of the nonzero integer demand occur.
No loop or parallel path is discarded in the rank argument.

## 3. Growing rank in the common unchanged graph

Let $`c=c(G\setminus K)`$, let $`\ell`$ count $`K`$ edges
whose ends lie in one component of $`G\setminus K`$, and let
$`u`$ count singleton components. Every component meets $`V(K)`$,
so the attachment rank is

```math
a(K)=|V(K)|-c=\sum_C(|C\cap V(K)|-1). \tag{CC8}
```

A singleton component has all its original incidences in $`K`$.
Its original degree is at least four. The neutral vertices and
exterior endpoints have used degree at most two, and a vertex with
$`t_v=0`$ has degree three. Therefore $`u\le t`$.

For $`c\ge3`$, sum the [actual original EC3 inequality](GAMMA-BOUNDARY-RIGIDITY.md#7-the-strengthened-cut-profile) over the
nonsingleton components, and the exact degree-five/four identity
over singleton components. The seven owners are counted once in
this sum. As in CQ10, this gives

```math
8c-3u-7\le2(|K|-\ell).
```

Substitute CC6--7:

```math
\begin{aligned}
8a(K)&\ge10k+6z+8s-9-2t-3u+2\ell
\\ &\ge10k+6z+8s-9-5t+2\ell
\\ &\ge
\begin{cases}
5k+6z+2+2\ell,&s=2,
\\ 5k+6z+4+2\ell,&s=1.
\end{cases}
\end{aligned} \tag{CC9}
```

For $`c\le2`$, directly
$`8a(K)-(5k+6z+2)=11k+2z+8s-8c-2\ge1`$.
Thus, without a component-count exception,

```math
\boxed{a(K)\ge\left\lceil\frac{5k+6z+2}{8}\right\rceil.} \tag{CC10}
```

This bound is on connections supplied by edges unchanged in BOTH
$`D_0`$ and $`\widehat D_1`$, rather than just edges outside the
three-unit core.

Choose minimal terminal-spanning trees in those components, with
terminal set $`V(K)`$. All degrees are at most five. Terminal
degrees are at most three except at the one or two exterior ends,
where they are at most four. The complete
[tree packing/transversal argument](UNUSED-PATH-PACKING-AND-FIBER-DETOURS.md#1-original-attachment-rank-supplies-disjoint-physical-paths)
therefore still charges at most four to each transversal vertex:
the charge is $`\deg_T(x)-1`$ at a nonterminal and
$`\deg_T(x)`$ at a terminal. Consequently there are at least

```math
\boxed{\nu\ge\left\lceil\frac{a(K)}4\right\rceil
\ge\left\lceil\frac{5k+6z+2}{32}\right\rceil} \tag{CC11}
```

pairwise vertex-disjoint original $`V(K)`$-paths, with edges in
$`G\setminus K`$ and interiors outside $`V(K)`$.

## 4. The original private family remains on the same quotient

The literal midpoint $`m=(D_0+\widehat D_1)/2`$ vanishes exactly
on $`K`$ and agrees with $`D_0`$ elsewhere. Over $`\mathbb F_3`$,

```math
\partial m=\beta+a_0-e_{v_1}+e_{v_2}. \tag{CC12}
```

Contract each component $`C`$ of $`G\setminus K`$, retaining
all $`K`$ loops and parallel edges. Its pushed boundary is exactly
$`\beta_K(C)=-a_0(C)+\mathbf1[v_1\in C]-\mathbf1[v_2\in C]`$;
it has support at most four. There is an original edge outside
$`K`$, since an exterior endpoint has used degree at most two and
original degree at least four. Its original private row gives a
full-support affine quotient row. Each index $`f\in K`$ gives
an affine row of the SAME boundary with unique zero at $`f`$.
The full CQ5--7 restriction argument applies: the quotient has no
bridge, every two-edge cut has nonzero boundary sum, and the
restriction rank is $`|K|-c+1`$. No values of an independently
chosen private row outside $`K`$ are required to equal $`m`$.

## 5. What the simultaneous common fiber returns

On $`U=E(G)\setminus K`$, the two orientations agree. Prescribe
their common outgoing totals $`d_U(v)`$ there, and keep every
$`K`$ edge fixed in each state. Any orientation of $`U`$ with
those totals produces two actual global orientations having their
respective original full outdegrees. The first still has exactly
the original $`A_0`$, old poles and complete negative family, so
its original weak-set objective is unchanged. The second still
has the literal CC3 boundary. Their exact changed support is $`K`$.

[PC](COHERENT-PATH-FIBER-CUTS.md) and
[FC](FRACTIONAL-COHERENCE-AND-TIGHT-COMPONENTS.md) apply to this common fiber, with both endpoints allowed on
every free edge. Whenever an integral selected family of the CC11
paths is feasible, the SAME returned paths are directed in BOTH
orientations. A fractional optimum loses only the newly fragmented
tight-component count proved in FC8. **CC13**

This does not establish cut feasibility, control fragmentation, or
force a short comparable path. If the earlier branch construction
requires some $`U`$ edges to remain fixed, restrict the fiber to
those allowed edges; CC11 does not claim its entire packing lies
there. Conversely releasing the whole $`U`$ preserves the original
$`A_0`$ reference but need not preserve the former singleton-shore
realization. Its new second state has at most four prescribed
defects, not necessarily two. The numerical change size is retained,
but closest-state minimality in a newly enlarged comparison class
is not asserted. No original-order bound follows.

## Written-proof review

The author, coordinating reviewer and five-flow reviewer read and
passed the complete CC1--13 workpad at
`f36e37a07ea5c3e7c30c5acc9aac78974ffd5e5b3be9ddd83820bd6113bf76bc`.
The author and five-flow reviewer reopened DT's full physical change
and complement paths, DC's original minority and augmentation bounds,
CQ's whole-component owner ledger, EC3 and PT's complete tree packing.
The coordinating reviewer checked the complete argument, including its
exterior limitation. Both endpoint cases, the exact attachment rank,
the four-mark quotient and the common original-selected-set fiber
were checked. No generic affine degree profile, original-order bound,
Lean verification or new external theorem is imported.
