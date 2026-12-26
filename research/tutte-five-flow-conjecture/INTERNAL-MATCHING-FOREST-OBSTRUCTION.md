# Every internal saturated rematching leaves a flexible forest

Every perfect matching of a specific physical bipartite graph gives an
allocation replacement preserving all four chosen objectives. Its full
flexible remainder must stay acyclic. Consequently each candidate
flexible cycle gives an exact Hall obstruction, including cycles that
use frozen paths outside the matching domain. The proof does not force
an improving choice or bound the remaining graph.

Retain the [full variable-pole minimum GI12](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum)
and [PT2 pole components](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#2-the-two-pole-components-are-explicit).
One may also retain the [third and fourth objectives](POLE-REVERSAL-SURPLUS-EXCLUSION.md#1-refine-the-minimum-while-retaining-both-original-objectives):
minimize physical leaf deficiency, then maximize the sum of the flexible
pole degrees. Every replacement below preserves both of these too.

## 1. A physical matching domain with fixed exterior incidences

Write $`S=A`$ and $`U=V(G)\setminus A`$. An ordinary internal
vertex of the flexible graph $`F`$ has allocation multiset
$`(1,1,0)`$ if selected, and $`(2,2,3)`$ if unselected. Let
$`Y`$ be the set of these vertices. Each has exactly one saturated
incidence.

Let $`M_0`$ be the physical saturated edges with both endpoints in
$`Y`$, let $`X`$ be their endpoints, and put $`H=G[X]`$.
Then $`M_0`$ is a perfect matching of $`H`$. Every edge of
$`H`$ outside $`M_0`$ is flexible. Such an edge joins opposite
colours: two internal endpoint allocations must sum to three, so they
are one and two. Every $`M_0`$ edge also joins opposite colours,
with allocations three at its unselected endpoint and zero at its
selected endpoint. Thus $`H`$ is bipartite with sides
$`X\cap S`$ and $`X\cap U`$.

Every physical edge leaving $`X`$ is flexible, since its endpoint's
unique saturated edge already lies in $`M_0`$. Its allocation is
retained exactly. Vertices of $`Y\setminus X`$, flexible leaves,
poles, and every incidence outside $`H`$ are frozen. There is no
contracted owner or artificial matching edge.

## 2. Every perfect matching preserves all four objectives

For any actual perfect matching $`M`$ of $`H`$, replace the
allocations on its edges by

```math
\begin{array}{c|cc}
 &e\in M&e\in E(H)\setminus M
 \\ \hline
 \text{selected endpoint}&0&1
 \\ \text{unselected endpoint}&3&2
\end{array}
\tag{IM1}
```

Leave every other incidence unchanged. Each edge still has total
allocation three. Each vertex of $`X`$ has one saturated matching
incidence and two flexible incidences, counting unchanged exterior
edges. Its total remains two or seven. Neither pole belongs to $`X`$,
so the full corrected demand is still $`d_A+\mathbf1_p-\mathbf1_q`$.
The new flexible graph satisfies

```math
\begin{aligned}
 F_M&=\bigl(F\setminus(M\setminus M_0)\bigr)
       \cup(M_0\setminus M),
 \\ |F_M|&=|F|.
\end{aligned}\tag{IM2}
```

The bisection, poles and entire negative family are unchanged literally.
This is therefore another full GI12 minimizer before making any claim
about the new flexible components.

Every physical vertex keeps its flexible degree. The old pole components
are isolated poles or single monochromatic edges, and none contains a
vertex of $`Y`$. No incidence at those components changes, so they
remain the same components. Hence the physical pole-free leaf set
$`Z`$ is unchanged. All modified edges have both endpoints in
$`Y`$, so none has an endpoint in $`Z`$. The physical leaf graph
itself is unchanged. Its deficiency $`u`$ and the pole count
$`f_p+f_q`$ are therefore unchanged as well.

## 3. The full flexible remainder must always be acyclic

GI12 implies that $`F_M`$ is a forest for every $`M`$. The direct
cycle contradiction also makes the fixed-demand convention explicit.
Any cycle of $`F_M`$ avoids the unchanged pole components. All its
vertices are ordinary and have flexible degree two. Selected vertices
have allocation one on both cycle edges, and unselected vertices have
allocation two. Thus the cycle is even and bichromatic.

Choose a traversal. Subtract one at every tail and add one at every
head. At each vertex one incidence decreases and one increases, so
its total is unchanged. Edges traversed from selected to unselected
change from $`(1,2)`$ to $`(0,3)`$; the other half change from
$`(2,1)`$ to $`(1,2)`$. This removes exactly half the cycle edges
from the flexible graph and adds none. The bisection and negative
family remain fixed, contradicting the second minimum. Therefore

```math
\text{For every perfect matching }M\text{ of }H,
\quad F_M\text{ is a forest with the same leaves and pole components.}
\tag{IM3}
```

The symmetric difference $`M\mathbin\triangle M_0`$ is a disjoint
union of physical alternating cycles. Orient its old saturated edges
from unselected to selected and its old flexible edges from selected
to unselected. Each is a directed old $`D_x`$ cycle. The ordinary
circulation has equal numbers of tail-three and tail-one edges, so
its flexible cost is zero, as in IM1. Each such cycle lies within one
negative-shore membership profile. No change of profile or physical
leaf graph is asserted.

## 4. A Hall obstruction for every candidate flexible cycle

Let $`C`$ be a physical cycle in $`F\cup M_0`$. It may use frozen
flexible paths outside $`X`$. Set

```math
B_C=E(C)\cap E(H).
```

If $`H-B_C`$ had a perfect matching $`M`$, every edge of $`C`$
inside $`H`$ would be outside $`M`$. Every edge of $`C`$ outside
$`H`$ is already a frozen flexible edge. Thus $`C`$ would be a
cycle of $`F_M`$, contradicting IM3. Consequently

```math
H-B_C\text{ has no perfect matching}. \tag{IM4}
```

Since $`H`$ has $`M_0`$, its colour classes have equal size.
The bipartite Hall criterion supplies a nonempty set
$`T\subseteq X\cap S`$ such that

```math
|N_{H-B_C}(T)|\lt|T|\le|N_H(T)|. \tag{IM5}
```

Every neighbour lost from $`N_H(T)`$ in passing to
$`N_{H-B_C}(T)`$ has all its incidences from $`T`$ in the actual
forbidden set $`B_C`$. The physical boundary remains explicit.
This is a matching obstruction, not a small cut in $`G`$: the Hall
set and the frozen paths may have unbounded order and boundary.

In particular every perfect matching of $`H`$ meets every cycle of
$`H`$. IM4 also retains cycles using frozen exterior paths. It does
not permit an arbitrary reconnection of those paths.

## 5. What remains to be forced

This differs from the [matching replacement on whole two-vertex flexible components](LEAF-DEFICIENCY-EXCHANGES.md#6-every-perfect-matching-of-the-paired-graph-is-admissible).
It can alter the internal pairing of flexible paths, but fixes the
physical leaf graph and cannot directly reduce its deficiency. A next
step must use an admissible rematching to enable a pole move, or turn
the simultaneous Hall obstructions into a response-preserving
reduction. Neither is proved here.

A [conditional original-graph flow return](INTERNAL-REMATCHING-FLOW-RETURN.md)
uses an actual internal matching to make every flexible path even; a
perfect matching containing all monochromatic edges then supplies the
five-flow. The required Hall condition is not forced. The same continuation
charges leaf deficiency to saturated leaf–internal incidences and proves
that the case with every internal saturated partner internal has exactly
four unmatched leaves.

A general Hamiltonian-factor shortcut is not supplied by the current
literature comparison. Gorsky, Johanni and Wiederrecht,
[arXiv:2408.08128v3](https://arxiv.org/pdf/2408.08128v3), Introduction,
printed pages 2–4, state the classification of cubic bipartite graphs
whose every two-factor is Hamiltonian as a conjecture. Their Theorem
1.7 treats Pfaffian braces. Its hypotheses do not automatically apply
to $`H`$, which has frozen boundary incidences and is not asserted to
be regular, matching-covered or Pfaffian. No theorem from that paper
is used in IM1–IM5.

## Written-proof review

Two independent collaborators read and passed the complete IM1–IM5
draft using the saved GI12 and PT2 statements. They checked the physical
matching domain, fixed exterior incidences, all four objectives, the
flexible-cycle circulation and the Hall witness with exterior paths.
The independent flow reviewer also opened the specified primary source
passages and confirmed the limited comparison. Both reviewers then read
and passed the complete saved proof and both navigation diffs; the
independent flow reviewer also verified all three physical hashes and
four local proof targets. Scoped Markdown, control bytes, final newlines
and whitespace checks passed. This final change records only those
completed reviews. No numerical test, enumeration, formal verification
or finite-core conclusion is claimed.
