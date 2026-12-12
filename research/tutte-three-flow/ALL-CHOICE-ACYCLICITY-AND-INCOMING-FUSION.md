# All-choice acyclicity and incoming fusion

**Reviewed partial research, 2026-12-01.** All permitted one-pair port choices satisfy a simultaneous directed separation: a candidate-containing cycle would unfold to a complete physical exchange. A second two-root obstruction excludes a directed return which acyclicity alone misses. An enabled incoming basin fuses those two roots into one three-entry response while retaining its hidden selected vertex and every physical edge.

Work in the actual conditional seven-owner source at the minimum of the full weak-class potential. Simultaneous fusion still requires disjoint root choices; three-way junctions, uncovered incidences and actual support rank remain uncontrolled. No graph-order bound or unconditional three-flow conclusion follows, and the [original source gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates) remain.

## 1. Source, port availability and the neutral route relation

Use $`\Gamma,A,S=A,U=V\setminus S,R,p,q`$ and the fixed-error orientation D
of the [actual selected-relay source](SELECTED-RELAY-RANK-AUGMENTATION.md#1-the-actual-weak-class-and-orientation). R is an outclosed negative shore,
contained in U. Its eligible vertices have exactly three exterior
incidences, and any nonempty set of them induces a path forest.
The potential is $`\Psi=m+q_{\rm des}+2|Z|`$, as in the [rooted quintic exchange](DIRECTED-EXCESS-CORE-EXCHANGE.md#9-rooted-full-quintic-merges-outside-the-core), not the earlier
minimum of m alone. A rooted physical support of that type gives
a strict decrease of this potential.

Every selected vertex other than q has the following actual profile:

```math
\begin{array}{c|cc}
\text{selected type}&d_D^+&d_D^-\\\hline
\text{ordinary}&4&1
\\ M\text{ owner}&4&0
\\ N\text{ owner}&3&1
\end{array}\tag{AC1}
```

Every unselected vertex outside R other than q has outdegree one
unless it is an N owner, in which case it has outdegree zero. The
unselected q has outdegree zero. Thus a directed path through
unselected vertices toward a specified first selected exit is unique
once its entry edge is fixed.

For an eligible root v, let $`L_{vi}`$ be the selected vertices $`s\ne q`$
having a single-arm route to its exterior port i. Such a route is
either a direct selected-to-R edge or a selected entry followed by
the unique path in that port's R-entry basin. Distinct physical
R ports have disjoint unselected basins. The entry edges from s to
different port basins are distinct, even if their selected tail is
the same. We use only roots with three nonempty availability sets.

Consider the roots whose port-overlap graph has exactly one
intersecting pair. Relabel their ports so that

```math
A_v=L_{v1}\cap L_{v2}\ne\varnothing,\qquad
B_v=L_{v3}\ne\varnothing,\qquad
B_v\cap(L_{v1}\cup L_{v2})=\varnothing.\tag{AC2}
```

For every a in $`A_v`$ and b in $`B_v`$, select the two separate a-arms
and one b-arm. The selected divergence vector of this rooted
state is $`2e_a+e_b`$, congruent to $`e_b-e_a`$ over $`\mathbf F_3`$. Represent this
choice by an abstract directed arc $`b\to a`$, colored by v. For each
v the entire complete bipartite relation $`B_v\to A_v`$ is permitted.
There is no loop, since $`A_v`$ and $`B_v`$ are disjoint.

Also form a neutral route relation on $`S\setminus\{q\}`$. It has an arc $`c\to a`$
for each actual directed route with selected endpoints c,a and
all internal vertices in $`U\setminus(R\cup\{q\})`$. These are the direct
selected edges and the single-arm routes in the canonical
first-selected-exit basin of a. Loops may be retained here.

The canonical incoming basin of a exists only when a has its one
incoming incidence. If that incidence is direct from S it is one
neutral route. Otherwise its unselected basin consists precisely of
vertices whose unique outgoing trajectory first reaches S through
that incidence. It is an induced tree with one exit. Distinct
selected exits have disjoint such basins, and all of them are
disjoint from all R-entry basins. Therefore neutral routes with
distinct selected heads have disjoint unselected interiors.
This statement uses physical exits, not only endpoint labels.

## 2. A simultaneous all-choice directed obstruction

Let H be the directed multigraph consisting of all neutral route
arcs and all candidate arcs $`B_v\to A_v`$, with their colors retained.
We claim that H has no directed closed walk containing a candidate
arc. To prove this, take a shortest such walk if one exists.
Splitting at a repeated vertex leaves a shorter closed walk still
containing a candidate arc, so the chosen walk is a directed simple
cycle. It has length at least two.

If two arcs on this cycle have the same color v, write them in
cyclic order as $`b_1\to a_1`$ and $`b_2\to a_2`$. The permitted cross arc $`b_1\to a_2`$,
followed by the old segment from a2 back to b1, is a strictly
shorter candidate-containing closed walk. This is valid because
the choices form the complete relation $`B_v\times A_v`$. Hence the
shortest cycle uses every candidate root at most once.

For each of its candidate arcs choose the actual three arms from
AC2. For each of its neutral arcs choose an actual single-arm route.
Distinct candidate colors give distinct R-entry basins. The neutral
arcs have distinct selected heads, hence disjoint incoming basins.
Incoming basins and R-entry basins are disjoint. Thus these choices
unfold simultaneously to one physical subgraph J, with no edge
reuse or cancellation. Its selected cycle vertices have precisely
the following integer divergences:

```math
\begin{array}{cc|c}
\text{incoming arc}&\text{outgoing arc}&\text{physical divergence}\\\hline
\text{candidate}&\text{candidate}&2+1=3
\\ \text{candidate}&\text{neutral}&2+1=3
\\ \text{neutral}&\text{candidate}&-1+1=0
\\ \text{neutral}&\text{neutral}&-1+1=0
\end{array}\tag{AC3}
```

Every chosen R root has divergence -3 and uses all three exterior
incidences. Every unselected interior is a neutral one-in/one-out
relay. No vertex q is used. The physical incidence bounds in AC1
are automatic: these are distinct edges of the given orientation.

Every vertex of J has a directed J-path to a chosen R root.
An arm or incoming-basin route reaches its selected endpoint or
root; from a selected cycle vertex, following neutral cycle arcs
reaches the next candidate tail, which has a physical root arm.
Candidate heads themselves also have two root arms. Thus J is a
rooted DR support. It strictly decreases $`\Psi`$, a contradiction.
We have proved the simultaneous statement

```math
\begin{gathered}
H\text{ has no directed cycle containing a candidate arc,}
\\ \text{even with all choices for every candidate present.}
\end{gathered}\tag{AC4}
```

In particular, the strongly connected components of H are exactly
those of its neutral route subgraph. Adding candidate arcs cannot
merge two neutral components, and cannot place a candidate arc
inside one. A topological numbering h of the condensation therefore
can be chosen so that every neutral arc has $`h(c)\le h(a)`$, while

```math
\max_{b\in B_v}h(b)<\min_{a\in A_v}h(a)
\quad\text{for every candidate }v.\tag{AC5}
```

Neutral strongly connected components are not claimed to be simple
cycles or small: the unselected route compression may have many
incoming alternatives. AC4 is stronger than testing one fixed choice
per candidate, but is not a bound on the condensation's order.

## 3. A two-root obstruction missed by acyclicity

Suppose distinct candidates v,w have a common double head
$`a\in A_v\cap A_w`$. Their four paired-port entry edges are
distinct. By AC1, a is ordinary or an M owner; an N owner cannot
supply them. All four actual outgoing edges at a are exhausted by
these four R-port entries. In particular a cannot be the selected
tail of any first-selected-exit incoming basin.

Let c belong to $`B_v\cap B_w`$. Then $`c\ne a`$. If an actual
directed path from c to a exists in $`\Gamma-(R\cup\{q\})`$, choose
it simple. It cannot visit an R-entry basin: following such a basin's
unique outgoing edges would enter the outclosed R and never reach a.
The path is consequently disjoint from the four a-arms and two
chosen c-arms, except at their selected endpoints. This includes
the case when the path has other selected internal vertices.

Use both candidates, with the four a-arms and the two c-arms,
together with this path. At a, the divergence is $`4-1=3`$; at c it
is $`2+1=3`$. The two roots have divergence -3, and all other vertices
are neutral. Every vertex reaches a chosen root. The support uses
all three exterior ports of each root and avoids q, so DR again
contradicts the minimum. Therefore

```math
c\in B_v\cap B_w,\quad a\in A_v\cap A_w
\quad\Longrightarrow\quad
c\not\leadsto a\text{ in }D[V(\Gamma)\setminus(R\cup\{q\})].\tag{AC6}
```

AC4 already excludes a path in the reverse direction, because
even one candidate arc $`c\to a`$ would close it. Thus such a and c
are incomparable under the original outside directed reachability.
Two candidate arcs $`c\to a`$ plus a neutral path in the same direction
are not a directed cycle in H. AC6 is a genuinely additional
physical support exclusion, not a reformulation of AC4.

## 4. Exact incoming fusion, including full unselected merges

Retain the common double head a of v,w. If a is an M owner it
has no incoming incidence and the following construction is not
available. Otherwise it is ordinary and has one incoming incidence.
Let $`C_a`$ be its canonical first-selected-exit basin, allowing the
direct-edge case. If $`C_a`$ has a selected entry other than q, its
normalized active polynomial $`A_a`$ is defined by the [weighted basin states](WEIGHTED-ROOTED-BASIN-TENSORS.md#1-physical-data-and-active-basin-states) and [canonical incoming transfer](WEIGHTED-ROOTED-BASIN-TENSORS.md#11-incoming-basin-responses-retain-the-two-state-path-transfer):
single-child states are neutral, an ordinary four-child state can
use all children as a full quintic unselected merge, and an M
three-child state permits only a single active child. A q entry
is disabled. Then $`A_a(1)=1`$, and every active state with $`b_a`$ full
merges has $`1+3b_a`$ selected entry incidences and one output into a.

Fix the four a-arms in the paired ports. For each of the two
remaining root ports, take any normalized BT active polynomial
$`A_1,A_2`$, with their actual physical basins. These two basins and
$`C_a`$ are mutually disjoint and disjoint from the four fixed arms.
No selected entry of any of them is a, because a's four outgoing
edges are already exhausted. Define

```math
B_{\rm fus}=A_1A_2A_a.\tag{AC7}
```

This is a normalized actual-state polynomial on the remaining
selected labels: $`B_{\rm fus}(1)=1`$. Every surviving monomial has a
physical realization. There are two fixed R roots and the one
hidden selected vertex a; the latter has outdegree four and indegree one
in the support and hence divergence three. If the three active basin
states together have b full unselected merges, the selected
entry count is $`3+3b`$. Every selected boundary vertex contributes
its actual number of outgoing entry incidences, at most four
away from q. Once these boundary counts are balanced modulo three,
they are zero or three, giving precisely 1+b boundary Q vertices.
Together with a this is 2+b Q vertices, balancing the two R
roots and b full unselected merges. All support is rooted.

Thus (AC7) is a rooted three-entry macro-star with two R roots
and one internal Q vertex. It eliminates the coordinate a from
its actual boundary support. It is not an ordinary graph
replacement, and one must recompute the actual support span
before applying the weighted BT inequality. No moment-rank or
order gain is automatic from the three-entry description.

In particular, choosing single-arm terms in all three factors
shows that

```math
L_{v3}\cap L_{w3}\cap L_{\rm in}(a)=\varnothing.\tag{AC8}
```

where $`L_{\rm in}(a)`$ is the set of q-free incoming-basin entry labels.
Otherwise its common label supplies three outgoing incidences,
and the complete fusion itself is a forbidden rooted QM packet.
AC8 is the one-first-exit-route case of the stronger AC6.
More generally, if the three new port availability sets have
connected overlap, the [two-end connector construction](WEIGHTED-ROOTED-BASIN-TENSORS.md#8-exact-restricted-response-of-a-whole-connector-path) applies to this
macro-star. Its two hidden roots and one hidden Q are retained
in every state; they cannot be discarded from the physical return.

There are at most eight selected labels at which this incoming
fusion is disabled despite four double-head outgoing incidences.
At most five are M owners. For any ordinary such label a with
no q-free incoming entry, its incoming incidence or incoming basin
has at least one entry from q. The nontrivial basin has b vertices,
m M owners, b-1 internal edges and one exit, so its total selected
entry count is $`3b+1-m\ge2b+1\ge3`$. Different selected exits have
disjoint physical incoming basins. Choosing one q entry for each
disabled basin (including a direct $`q\to a`$ edge) charges distinct
outgoing edges of q. Their number is at most $`d_D^+(q)\le3`$.
This bounds disabled head labels, not candidate roots or components.

Simultaneous fusions require disjoint pairs of candidate roots.
A root may admit many possible double heads, so one cannot fuse
all heads independently. Likewise no assertion is made that a
sink in AC5 has all four outgoing incidences in double-head pairs:
unused incidences and true three-disjoint-port candidates remain.
Every such incidence must be retained as part of the interface.

The [three-root rank continuation](THREE-ROOT-FUSION-AND-RANK-GAIN.md) needs no incoming basin for a shared-head path of three roots. It can also absorb its terminal selected paths, removing two actual support coordinates with a quantified weighted gain against a fixed sector. Disjoint packing and the three-way interface remain open.

## 5. Exact remaining object

AC4--AC5 give a simultaneous directed order on all one-pair root
choices. AC6 rules out a second, same-direction two-root support,
and AC7 transfers every enabled fully covered double head into a
physical three-entry atom with one fewer selected boundary label.
The exceptional-label bound does not imply that a suitable fusion
packing exists or that all interfaces can be eliminated. Genuine
three-way junctions, neutral component structure, overlapping root
choices and the actual support rank remain uncontrolled. No bound
on original order, path lengths, or the total number of atoms follows.

## Written-proof review

The three-flow researcher wrote and read the complete AC1–AC8 proof and reopened the actual selected-relay and rooted-quintic return. The coordinating and independent five-flow reviewers each read the complete draft against the actual basin and incoming-transfer interfaces and passed it. These reviews include the repeated-color shortcut, simultaneous physical unfolding, same-direction two-root support, full-merge counts and the eight-label incidence bound.

The author, coordinating reviewer and independent five-flow reviewer each read the complete saved proof and both navigation diffs and passed the final package. No numerical test or formal verification is claimed.
