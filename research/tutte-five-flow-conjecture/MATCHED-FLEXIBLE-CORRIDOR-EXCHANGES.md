# Exact exchanges along matched flexible corridors and cycles

A path through whole flexible components, linked by edges of one actual
maximum physical leaf matching, has an exact allocation cost. If both
ends are exposed by that matching, zero cost is impossible for an even
terminal component; an odd terminal component instead permits a pole
relocation preserving all four objectives. Whole two-vertex opposite-color
relays are included. On a qualifying zero-cost cycle, an explicit
matching replacement preserves the same physical union of flexible and
matching edges. Any subset of disjoint such cycles may switch.

These are admissible global exchanges and restrictions on their cost.
They do not force a corridor, endpoint exposure, an improving state or
a bounded core. Physical exterior incidences remain part of the problem.

Retain the [full variable-pole minimum GI12](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum),
[PT2](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#2-the-two-pole-components-are-explicit),
and the [third and fourth objectives](POLE-REVERSAL-SURPLUS-EXCLUSION.md#1-refine-the-minimum-while-retaining-both-original-objectives):
minimize physical leaf deficiency, then maximize $`f_p+f_q`$.
Write $`S=A`$, $`U=V(G)\setminus A`$, $`F`$ for the flexible forest,
$`Z`$ for its pole-free leaves, and $`E`$ for their
[physical leaf graph](PHYSICAL-LEAF-DEFICIENCY.md#2-the-exact-matching-deficiency).
Fix one actual maximum matching $`N`$ of $`E`$ throughout each argument.

## 1. A physical corridor and its allocation cost

Let the positive pole $`p`$ be standard: selected and isolated in
$`F`$. Suppose its tail-three edge goes to an ordinary selected
flexible leaf $`b_1`$. Choose distinct pole-free flexible components
$`P_1,\ldots,P_m`$. For $`i<m`$, require $`P_i`$ to have even order
$`2k_i`$, oriented from its selected endpoint $`b_i`$ to its
unselected endpoint $`e_i`$. The last component is either even of
order $`2k_m`$ with those opposite endpoint colors, or odd of order
$`2k_m+1`$ with both endpoints selected. Orient it from $`b_m`$ to
$`e_m`$. Require the actual physical edges

```math
e_i b_{i+1}\in N\qquad(1\le i\lt m).
```

The edge $`pb_1`$ is not in $`N`$, since $`p\notin Z`$. All chosen
components avoid both poles. Their disjointness makes the concatenated
path from $`p`$ through the components simple, including its connectors.
Chords are allowed and are not traversed.

An ordinary selected flexible leaf has allocation two on its flexible
edge, and an unselected leaf has allocation one. Ordinary internal
vertices have flexible allocations one and one if selected, and two
and two if unselected. A two-vertex path has opposite-colored endpoints.
In a longer path, each endpoint has the color of its internal neighbor,
and internal colors alternate. Thus every chosen connector has tail
allocation three. An even $`P_i`$ has exactly $`k_i-1`$ tail-one
edges along its traversal; an odd final component has $`k_m`$.
All other traversed flexible edges have tail allocation two.

Subtract one at every tail and add one at every head. Every step is
an old positive-tail arc. All allocations stay between zero and three;
the positive correction moves from $`p`$ to the endpoint, while the
negative pole $`q`$ is untouched. The bisection and its entire negative
family are fixed. A tail-three edge enters $`F`$, a tail-one edge
leaves $`F`$, and a tail-two edge stays flexible.

Set $`h_0=0`$. For each even initial subcorridor ending at $`e_i`$,
the exact flexible cost is

```math
h_i=i-\sum_{j\le i}(k_j-1)=\sum_{j\le i}(2-k_j).
\tag{RP1}
```

For an odd final component, the full cost is

```math
h=2m-1-\sum_{j\le m}k_j. \tag{RP2}
```

Every such prefix is an admissible allocation with the same bisection
and a new positive pole distinct from $`q`$. The second minimum forces
$`h_i\ge0`$, and $`h\ge0`$ in the odd terminal case. A whole
two-vertex opposite-color relay contributes one, a four-vertex even
path contributes zero, and a longer even path contributes $`2-k_i`$.
No shortest-path argument using two opposite arcs on one physical edge
is invoked.

## 2. The literal new leaves at zero cost

Suppose the full cost is zero. The new allocation is another full GI12
minimizer before using PT2 or either matching objective.

In the even case, $`h_{m-1}\ge0`$ and $`h_m=0`$ imply
$`k_m\ge2`$. The last two vertices are unselected. They become the
new positive-pole component: $`e_m`$ receives one, changing its flexible
incidence from one to two, while its penultimate neighbor has flexible
allocation one and two saturated incidences three. Thus $`f_p`$
increases from zero to one. In the odd case, the selected endpoint
$`e_m`$ has its arriving incidence changed from two to three and
becomes an isolated standard positive pole. Then $`f_p`$ remains zero.
The other pole component is unchanged in both cases.

Every old endpoint of a chosen component leaves $`Z`$. Endpoints
internal to the concatenated path become flexible-internal; the last
endpoint becomes the pole. Every old internal vertex traversed on two
flexible edges becomes a leaf. In the even case only the penultimate
vertex is excluded from the new pole-free leaf set, since it belongs
to the new pole edge. The old $`p`$ becomes a selected pole-free leaf.

Let $`Y`$ be the $`2m`$ old endpoints. Let $`Y'`$ consist of the old
$`p`$ and every old internal vertex of the chosen components, excluding
the final penultimate vertex in the even case. The zero-cost equations
give

```math
\begin{array}{c|c|c}
\text{terminal parity}&\sum_i k_i&|Y'|
\\ \hline
\text{even}&2m&1+(2\sum_i k_i-2m)-1=2m
\\ \text{odd}&2m-1&1+(2\sum_i k_i+1-2m)=2m
\end{array}
```

Consequently

```math
Z'=(Z\setminus Y)\cup Y',\qquad |Z'|=|Z|. \tag{RP3}
```

The new set $`Y'`$ is disjoint from old $`Z`$. There are no hidden
flexible attachments: all old components were included whole, and all
changed flexible edges lie on the concatenated physical path. Exactly
$`m`$ connector edges enter $`F`$, counting $`pb_1`$, and exactly
$`m`$ tail-one edges leave it. The new flexible subgraph is the union
of intervals between those deleted edges. Its last interval is the
even-case pole edge or the odd-case isolated pole; all others are
pole-free and have the leaves listed above.

The deleted tail-one edges are pairwise vertex-disjoint. Apart from the
last, both endpoints become members of $`Y'`$. These $`m-1`$ edges
are now saturated and bichromatic, and form a physical matching
$`J_{\rm new}`$ in $`E'`$. The last deleted edge touches the new pole
component and is not asserted to lie in $`E'`$. The two members of
$`Y'`$ uncovered by $`J_{\rm new}`$ are old $`p`$ and the selected
tail of that last deleted edge. Additional saturated chords are retained.
Every old $`E`$ edge between leaves outside $`Y`$ remains in $`E'`$;
both its allocation and its endpoint membership are unchanged.

## 3. Exposed endpoints and the two terminal outcomes

Suppose additionally that the same maximum matching $`N`$ exposes
both $`b_1`$ and $`e_m`$. Its only edges incident with $`Y`$ are
the $`m-1`$ chosen connectors, covering every other member once.
Remove those connectors, keep every other edge of $`N`$, and add
$`J_{\rm new}`$. Section 2 proves this is an actual matching in
$`E'`$ of cardinality $`|N|`$. Therefore

```math
u(E')\le u(E). \tag{RP4}
```

This uses one maximum matching throughout, not independent endpoint
exposures or a relaxed pairing of boundary owners.

For an even terminal component, third-objective minimality forces
equality in RP4 and the increase of $`f_p`$ then contradicts the fourth
objective. Zero cost is therefore impossible. RP1 and integrality give

```math
\sum_{i=1}^m(2-k_i)\ge1
\quad\text{for every exposed-end even corridor of this form.}
\tag{RP5}
```

This weighted obstruction does not bound $`m`$. For an odd terminal
component, the pole remains standard. Third minimality again forces
equality in RP4 and the pole count is unchanged. Thus all four objectives
are preserved, and the constructed matching is a maximum matching in
the new physical leaf graph. This is a conditional pole relocation,
not a contradiction or a forced continuation.

## 4. Whole opposite-color relays followed by one long path

Take $`r`$ whole two-vertex opposite-color components followed by one
even component of order $`2k`$. Then $`m=r+1`$ and the cost is
$`r+2-k`$, so $`k\le r+2`$. At equality the last component has
exactly $`2r+4`$ vertices. The move replaces the old $`r`$ relays by
$`r`$ new two-vertex opposite-color paths, a selected-ended odd path,
and the reversed unselected pole edge. The chosen $`r`$ matching
connectors are replaced by $`r`$ physical saturated edges between
new leaves.

If the first selected leaf and final unselected leaf are exposed by
the same $`N`$, RP5 excludes equality, giving $`k\le r+1`$. For
$`r=0`$, the zero-cost configuration is the four-vertex path underlying
the saved [three-edge comparison](THREE-EDGE-POLE-MATCHING-COMPARISON.md#1-a-zero-cost-three-edge-reversal).
The odd-terminal zero-cost case has length $`2r+3`$ and relocates the
standard pole. The balanced two-vertex relay has not been replaced by
the selected-internal hypothesis of the earlier two-edge exchange.

## 5. The cost on a whole matched flexible cycle

Let $`Q`$ be a cycle component of $`B=F\cup N`$. Suppose every
flexible component on it is an even-order pole-free path $`P_i`$ of
order $`2k_i`$, for $`1\le i\le m`$. Orient each from selected to
unselected. The intervening matching edges run from unselected to
selected, giving a consistent traversal of this genuine physical cycle.

The ordinary circulation subtracting one from every tail and adding
one to every head preserves all vertex demands and both pole corrections.
Its exact flexible cost is

```math
\Delta|F|=m-\sum_i(k_i-1)=\sum_i(2-k_i)\ge0. \tag{ZC1}
```

The inequality follows from the second minimum with $`A`$ and the
negative family fixed. It is not asserted for an arbitrary matched
cycle containing odd flexible components, where these directions need
not form a directed cycle.

## 6. A zero-cost cycle preserves the whole matching response

Suppose ZC1 is zero, so $`\sum_i k_i=2m`$. Every old leaf on $`Q`$
becomes internal. In incoming/outgoing order, a selected leaf changes
from $`(0,2)`$ to $`(1,1)`$, and an unselected leaf from $`(1,3)`$
to $`(2,2)`$. Every old internal vertex becomes a leaf: selected
$`(1,1)`$ changes to $`(2,0)`$, while unselected $`(2,2)`$ changes
to $`(3,1)`$. The third incidence stays saturated.

Write $`Y`$ for the $`2m`$ old leaves on $`Q`$, and $`Y'`$ for
its old internal vertices. Then

```math
|Y'|=\sum_i(2k_i-2)=2m,\qquad
Z'=(Z\setminus Y)\cup Y'. \tag{ZC2}
```

There are no poles or exterior flexible attachments on these whole
components. The $`m`$ tail-one edges are pairwise disjoint and cover
every member of $`Y'`$. They become saturated bichromatic edges,
forming a physical matching $`N_Q'`$ of $`Y'`$ in $`E'`$. Replace
the old $`m`$ cycle connectors by this matching:

```math
N'=(N\setminus E(Q))\cup N_Q',\qquad |N'|=|N|. \tag{ZC3}
```

Every other old matching edge remains valid: it has unchanged endpoints
and incidences outside $`Q`$. Thus $`u(E')\le u(E)`$. Third-objective
minimality forces equality and makes $`N'`$ maximum. The pole components
are untouched, so all four objectives are preserved.

The new flexible graph on $`Q`$ consists of every edge except those
in $`N_Q'`$. Consequently

```math
F'\cup N'=F\cup N \tag{ZC4}
```

as physical graphs, including their unchanged exterior. The same cycle
remains a component of $`B`$, although its leaves, flexible paths and
matching connectors have changed. Each new flexible interval has one
selected and one unselected endpoint, and therefore again has even order.

Reverse the traversal. Old tail-three edges now have reverse tail one;
old tail-one edges have reverse tail three; old tail-two edges have
reverse tail two. The reverse circulation restores every old allocation
and the original matching. This is a reversible exchange, not a monotone
reduction by itself.

## 7. Simultaneous switches and physical exterior incidences

Qualifying cycle components are vertex-disjoint. Switch any subset
simultaneously. The same explicit matching replacement preserves its
cardinality, total leaf count and all four objectives. The physical
graph $`B`$ is unchanged literally. Every old unmatched leaf lies
outside these cycles and remains the same unmatched physical vertex
in the constructed maximum matching.

External saturated incidences may connect switched cycles to each
other or to the rest of $`G`$. Their allocations stay fixed, but their
endpoints' leaf membership can change. Those incidences affect $`E'`$
and cannot be omitted or chosen independently. At the refined minimum,
none of the simultaneous states admits an augmenting path for its
constructed matching, since such a path would reduce $`u`$.

The corridors, endpoint exposure and zero-cost cycles remain substantive
hypotheses. No argument here forces an improving state, bounds the
unmatched-leaf count or controls the physical exterior. Reachability in
a union of different cycle states does not give a path in any one state.
A global matching or cut argument still has to supply that missing step.

A [simultaneous-state chain criterion](COMPATIBLE-CYCLE-STATE-CHAINS.md)
tests matching augmentations in all these states through one graph of
maximum degree two. Each of its at most $`u`$ candidate chains must
use a consistent setting of every visited cycle. The criterion retains
all physical incidences excluded from that auxiliary graph.

## Written-proof review

The author wrote and reread the complete RP1--RP5 and ZC1--ZC4 drafts.
The coordinating and three-flow researchers independently read both
actual proofs and passed them. They checked the even/odd cost and
prefix admissibility, literal leaf replacements, physical matching
restoration, same-matching exposure, both pole outcomes, exact cycle
invariance and inverse, and simultaneous switches with retained exterior
incidences. No new external theorem is used.

The author reread the entire saved proof and both navigation changes.
Both independent reviewers then read the actual complete saved proof
and navigation diffs, verified the physical hashes and local dependency
targets, and passed the package. Scoped Markdown, delimiter, control-byte,
link and whitespace checks passed. No numerical test, formal verification
or finite-core or five-flow resolution is claimed.
