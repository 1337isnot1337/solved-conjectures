# A physical leaf cover has six-chain routing defect and an exact subpacket test

**Partial research (2026-11-30).** A matching of physical saturated
edges covering all leaves of the pole-free flexible paths admits directed
completion with at most six open chains. For its closed cycle packet,
an implication-and-conflict test exactly decides whether a specified
cycle belongs to a subpacket satisfying graphic closure. **The physical
cover, a closure-compatible completion and a finite core are not proved
to exist.** Open-chain lengths and implication lengths remain unbounded.
At the stronger full minimum over pole positions, a
[physical full cover is excluded](PHYSICAL-LEAF-DEFICIENCY.md).
The incomplete-cover bound FR6 retains its unmatched-leaf parameter.

Use the [joint allocation minimum](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum),
the [graphic-closure certificate](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#9-an-undirected-closure-test-supplies-the-final-bypasses),
and the [physical leaf projection](LEAF-MATCHING-BARRIERS.md#1-the-projection-retains-distinct-edge-objects).
The original graph $`G`$ is simple and cubic. Its two distinct correction
poles are $`p,q`$. The edge-end allocations $`x`$ lie in
$`\{0,1,2,3\}`$, sum to three on each edge, and have vertex totals
$`d_A+\mathbf1_p-\mathbf1_q`$, where $`d_A`$ is two on selected
vertices and seven on unselected vertices. An ordinary vertex is one
other than $`p,q`$.

The flexible graph $`F`$, consisting of the edges with end allocations
$`\{1,2\}`$, is a forest. Ordinary flexible degrees are one or two;
only the poles may branch or be isolated. Other edges are saturated,
with end allocations $`\{0,3\}`$. Let $`Z`$ be the leaves of the
components of $`F`$ containing neither pole, and let
$`E_{\rm leaf}`$ consist of physical saturated edges with both ends in
$`Z`$. Artificial matching objects representing whole flexible paths
are not members of $`E_{\rm leaf}`$.

## 1. The exact directed completion orientation

Orient each saturated physical edge toward its allocation-three end,
and each flexible edge toward its allocation-one end. Call this
orientation $`D_0`$. Its tail allocations are respectively zero and
two, so its arcs are exactly the $`M`$ and $`L`$ traversals of
$`D_+`$. The extra $`D_+`$ arcs are $`N`$ traversals, the reverse
directions of saturated edges. Here $`D_+`$ is the saved modulo-five
increment digraph, not the positive-allocation digraph $`D_x`$.

The ordinary patterns give the exact table:

| Colour | Flexible degree | End allocations | $`(\deg^-_{D_0},\deg^+_{D_0})`$ |
| --- | --- | --- | --- |
| Selected | One | $`(2,0,0)`$ | $`(0,3)`$ |
| Unselected | One | $`(1,3,3)`$ | $`(3,0)`$ |
| Selected | Two | $`(1,1,0)`$ | $`(2,1)`$ |
| Unselected | Two | $`(2,2,3)`$ | $`(1,2)`$ |

Call this table DC1. Selected ordinary flexible leaves are sources, and
unselected ordinary flexible leaves are sinks. Every internal vertex of
a pole-free $`D_0`$ path between such leaves has one $`M`$ and one
$`L`$ path incidence. Arc types therefore alternate along the path.
This concerns path incidences, not a global monochromatic matching.

## 2. Prescribe the physical connector matching

Let $`N\subseteq E_{\rm leaf}`$ be a matching of physical edges.
Each has allocation three at its unselected end and zero at its selected
end. Its $`N`$ direction therefore runs from unselected to selected.
Write $`A_N`$ for the selected heads and $`B_N`$ for the unselected
tails, with $`|A_N|=|B_N|=m`$. Assume $`m\ge1`$ below; the empty
matching has the empty completion.

Form $`D_N`$ from $`D_0`$ by deleting both poles and the $`M`$ arc
of **every chosen physical edge in $`N`$**. The poles and their
incidences remain excluded boundary data. Deleting the chosen reverse
arcs is essential: keeping them would create null physical two-cycles.

The following are equivalent:

1. There is a legal pole-free $`D_+`$ packet with connector set exactly
   $`N`$, every cycle component containing a connector.
2. There are $`m`$ pairwise vertex-disjoint directed
   $`A_N`$-to-$`B_N`$ paths in $`D_N`$, using every terminal once,
   with any endpoint permutation.

Call this equivalence DC2. Cut a packet at its $`N`$ edges to obtain
the paths. They have disjoint vertices, avoid the poles and use no chosen
physical connector. Conversely, append each $`N`$ edge, directed from
its $`B_N`$ end to its $`A_N`$ end, to the linkage. Every used vertex
has one entering and one leaving arc. The result is a collection of
vertex-simple directed cycles. Disjoint routes and the matching
condition prevent physical-edge reuse. Since $`D_N`$ contains only one
direction per remaining edge and no chosen connector, no component is
a physical two-cycle. The endpoint permutation groups routes into cycles;
no prescribed source-to-sink pairing is required.

An arbitrary packet may have additional cycle components with no
$`N`$ edge. Delete those whole components before applying DC2. Their
flexible losses disappear, which can only help graphic closure. They
cannot cross an old negative cut, since every crossing packet cycle has
an $`N`$ entry. Thus this restriction loses no candidate for a
closure-certified packet crossing the negative interface $`J_A`$.
It does not justify deleting arbitrary subwalks.

## 3. The loss constraints remain separate

Put $`B=F\cup N`$. For a linkage let $`L`$ be the physical flexible
edges traversed by its paths. The saved componentwise criterion is
```math
             Q-L\text{ is connected for every component }Q
                         \text{ of }B. \tag{DC3}
```
Every component touched by $`N`$ is a pole-free path or cycle. The
untouched pole components are old flexible trees. Consequently DC3 is
equivalent to the following three requirements:

- $`L`$ contains no edge of a path component of $`B`$.
- Each cycle component of $`B`$ contains at most one $`L`$ edge.
- $`L`$ contains no edge of an untouched component containing a pole.

Call these requirements DC4. The last one is necessary even for a
pole-free packet: a route could traverse an ordinary edge of a pole's
flexible tree. Other untouched flexible paths satisfy the first case.
Together DC2 and DC4 are an exact prescribed-$`N`$ certificate.

An ordinary max-flow linkage need not satisfy DC4. A single capacity-one
gate shared by all $`L`$ arcs of one $`B`$ cycle would allow entering
along one physical edge and leaving along another. Such a gate would
change the actual endpoints and is not used.

## 4. The cut dual for legality alone

There are $`m`$ vertex-disjoint terminal paths in $`D_N`$ exactly
when every vertex separator $`C`$ meeting all such paths has
$`|C|\ge m`$; endpoints may belong to $`C`$. To see this directly,
split each vertex into an input and output joined by a unit-capacity
edge. Give each original arc capacity $`m`$, join a new source to
each $`A_N`$ input and each $`B_N`$ output to a new sink with
capacity $`m`$, and use integral augmenting paths. If augmentation
stops below $`m`$, its reachable cut can contain only unit vertex
edges. Those vertices give $`C`$. Conversely, disjoint paths meet a
separator in distinct vertices. Call this equivalence DC5.

For a separator $`C`$, let $`U`$ be reachable in $`D_N-C`$ from
$`A_N\setminus C`$. It contains these sources, misses
$`B_N\setminus C`$, and has no outgoing $`D_N`$ arc except toward
$`C`$ before deletion. In the original graph, every boundary edge
meeting neither $`C`$ nor a pole and not in $`N`$ points **into**
$`U`$ in $`D_0`$. Its inside allocation is three if saturated and
one if flexible. All other boundary edges are chosen connectors,
incidences to $`C`$, or incidences to $`p,q`$. The number of the
incoming edges is not bounded. DC5 is not an original small-cut theorem
and does not itself contradict cyclic-six connectivity.

## 5. A loss-supporting cycle need not carry the interface

At the negative-family minimum, every physical packet cycle crossing
$`J_A`$ has an $`L`$ edge. Otherwise it is an entirely saturated
physical cycle meeting $`J_A`$, contrary to
[GI8](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#5-saturated-cycles-force-interface-edges-to-be-bridges).
For the present pole-free prescribed-$`N`$ packets, DC4 places that
loss on a cycle component of $`B`$. The matching projection then has
allowed physical edges, but those edges need not themselves belong to
$`J_A`$. A packet permitted to meet poles could instead use a cyclic
pole component. An open $`B`$ path may carry every interface connector.
Call this necessary conclusion DC6; it supplies no completion.

## 6. A physical leaf cover gives an explicit fractional routing

Now impose the stronger hypothesis
```math
 N\subseteq E_{\rm leaf}\text{ is a physical matching covering all }Z.
 \tag{FR1}
```
A perfect matching of the projection using artificial path objects
does not satisfy FR1. Delete all chosen $`N`$ physical edges from
$`D_0`$, and assign weight $`2/3`$ to every remaining $`M`$ arc
and weight $`1/3`$ to every $`L`$ arc. These are nonnegative arc
weights, not a new graph-flow witness. The exact ordinary table is
```math
 \begin{array}{c|cc}
 &\text{incoming weight}&\text{outgoing weight}\\ \hline
 \text{chosen selected leaf}&0&1
 \\ \text{chosen unselected leaf}&1&0
 \\ \text{ordinary flexible internal vertex}&2/3&2/3
 \end{array}
 \tag{FR2}
```
A chosen leaf loses one of its two saturated incidences, leaving one
incidence of weight $`2/3`$ and one of weight $`1/3`$. At internal
vertices DC1 gives the displayed balance.

## 7. The pole exception has weighted boundary at most six

Let $`R`$ contain $`p,q`$ and every ordinary flexible leaf in a
component containing a pole. There are at most six such ordinary leaves,
so $`|R|\le8`$. More precisely, let $`f_p,f_q`$ be the flexible
degrees of the poles and let $`\ell`$ count these exceptional leaves.
The tree degree sum gives $`\ell=f_p+f_q`$ for separate pole
components and $`\ell=f_p+f_q-2`$ when both poles share a component.
Isolated pole components satisfy the first formula. Thus
$`\ell\le f_p+f_q\le6`$.

A pole of flexible degree $`f`$ has weighted incident degree exactly
$`2-f/3`$, while an exceptional ordinary leaf has weighted degree
$`5/3`$. Hence the total weighted degree of $`R`$ is at most
```math
 4-\frac{f_p+f_q}{3}+\frac{5\ell}{3}
       \le4+\frac{4(f_p+f_q)}3\le12. \tag{FR3}
```
No chosen connector meets $`R`$. All other vertices are covered by
FR2, whose sources and sinks have equal total weight $`m`$. Therefore
$`R`$ has net divergence zero and
```math
                  w(\delta^-(R))=w(\delta^+(R))\le6. \tag{FR4}
```
Internal edges count twice in FR3 and do not enter this boundary.
The exceptional ordinary leaves are part of $`R`$ even if a saturated
component containing one of them avoids both poles.

## 8. Integral routing leaves at most six open chains

Identify $`R`$ temporarily to a bookkeeping vertex $`r`$ and discard
its internal loops, retaining other arc weights. This is only for flow
decomposition, not a graph reduction or a statement about flow response.
The vertex $`r`$ balances with throughput at most six. Other internal
vertices balance with throughput $`2/3`$; each chosen source emits
one and each chosen sink receives one.

Add a super-source supplying one to each $`A_N`$ and a super-sink
taking one from each $`B_N`$. Decompose the resulting nonnegative
flow of value $`m`$ into directed paths and cycles: follow positive
arcs until reaching the sink or repeating a vertex, subtract the minimum
positive weight, and iterate. Remove cycle pieces and take the paths
simple. The total weight of paths through $`r`$ is at most six.
Discard them. The remaining paths lift literally to $`D_0-N-R`$,
with total weight at least $`m-6`$ and vertex throughput at most one.

Use the unit vertex capacities of DC5. Integral augmenting paths give
pairwise vertex-disjoint directed terminal paths, with distinct sources
and sinks and number
```math
                         k\ge\max(0,m-6). \tag{FR5}
```
Every chosen connector is absent from this routing graph, so no route
is its direct physical reverse.

Restore **all** $`m`$ connectors in their $`N`$ directions and adjoin
the $`k`$ routes. Every vertex has indegree and outdegree at most one.
A used source has its connector entering and route leaving; an unused
source has only the entering connector. A used sink has its route entering
and connector leaving; an unused sink has only the leaving connector.
Thus the union consists of genuine directed cycles and exactly
$`m-k\le6`$ open chains, each from an unused unselected tail to an
unused selected head. An isolated connector counts as a chain. Routes
are disjoint and avoid every connector edge, so no physical edge is
reused and no cycle is a physical two-cycle.

This bounds the number of chains, not their lengths or flexible losses
on the closed cycles. DC4 may fail even on the closed part.

## 9. The cost of an incomplete physical cover

For an arbitrary matching $`N\subseteq E_{\rm leaf}`$, put
$`u=|Z\setminus V(N)|`$ and include those unmatched leaves in
$`R`$. Each adds weighted degree $`5/3`$. The matched sources and
sinks still balance, and all remaining imbalance is now in $`R`$.
Its incoming and outgoing boundary weights are each at most
$`6+5u/6`$. The same decomposition and integrality give
```math
             k\ge\max\!\left(0,m-\left\lfloor6+\frac{5u}{6}\right\rfloor\right).
 \tag{FR6}
```
The parameter $`u`$ is not bounded here; the missing cover is not a
constant-size exception.

At the [full minimum over pole positions](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md),
the two pole components reduce to isolated vertices or monochromatic
edges. Their smaller boundary improves FR5 to $`k\ge\max(0,m-2)`$
under the same physical full-cover hypothesis. The preceding six-chain
proof remains valid without that additional pole minimization.
The [physical-deficiency continuation](PHYSICAL-LEAF-DEFICIENCY.md)
rules out a full cover at the stronger minimum in the assumed
counterexample. Its unmatched count is at least two but has no upper
bound; FR6 and PT7 retain that cost explicitly.

## 10. Recompute the closed packet before testing its subpackets

Discard the open chains from the construction in Section 8 or 9.
Let $`N_{\rm closed}`$ be **only** the connectors belonging to its
retained genuine cycles, and form
$`B_{\rm closed}=F\cup N_{\rm closed}`$ afresh. Connectors owned by
discarded chains cannot provide bypasses for these cycles. In particular,
the physical full cover assumed in FR1 need not survive this deletion.

The remaining sections apply to that recomputed packet, or to any other
specified packet satisfying their input assumptions. Their $`N`$ and
$`B`$ always denote the connector set and flexible union of the
specified closed packet.

## 11. Physical ownership gives exact logical constraints

Let $`C_1,\ldots,C_t`$ be vertex-disjoint genuine directed
$`D_+`$ cycles avoiding $`p,q`$, with full connector set
$`N\subseteq E_{\rm leaf}`$. Cycles with no connector may remain.
Do not assume graphic closure. Put $`B=F\cup N`$. Every flexible
loss and every connector has a unique packet-cycle owner.

For $`I\subseteq\{1,\ldots,t\}`$, updating precisely these cycles
is still legal. Write $`L_I,N_I`$ for their loss and connector sets.
We ask when
```math
                 F\subseteq\mathop{\mathrm{cl}}_{\rm graphic}
                                  (F-L_I+N_I). \tag{IP1}
```
Construct forbidden indices, conflicting pairs and directed implications:

- An index is forbidden if it owns a loss in a tree component of $`B`$,
  including an untouched pole component.
- It is forbidden if it owns two or more physical losses in one cycle
  component of $`B`$.
- Distinct indices conflict if both own a loss in the same $`B`$ cycle.
- Put $`i\longrightarrow j`$ whenever $`i`$ owns a loss in a
  $`B`$ cycle and $`j`$ owns any connector in that cycle.
  Self-arcs cause no problem.

Then IP1 holds exactly when
```math
 \begin{gathered}
 I\text{ contains no forbidden index and no conflicting pair},
 \\ I\text{ is closed under every implication}.
 \end{gathered}
 \tag{IP2}
```

## 12. Proof of the componentwise selection criterion

In a tree component $`Q`$ of the full $`B`$, removing any old
flexible edge separates its ends even with all connectors retained.
Thus no selected loss is permitted.

In a cycle component $`Q`$, no selected loss means all old flexible
edges remain, so their closure is automatic. If a loss is selected but
a connector of $`Q`$ is omitted, removing that connector has already
made $`Q`$ a tree. The additional loss separates its ends. Therefore
any selected loss requires **all** connectors of $`Q`$. With all
connectors retained, removing at most one loss keeps the required
connectivity; removing two or more does not.

No connection through another full $`B`$ component is possible:
$`F-L_I+N_I`$ is a subgraph of that original full $`B`$. These
alternatives are exactly IP2. The argument first counts physical losses,
including multiple losses with one owner; replacing edge multiplicity
by owner count before the second forbidden-index condition would be
invalid.

## 13. Reachability gives the smallest completion and a failure certificate

For a desired index $`s`$, let $`\mathcal R(s)`$ be its reachability
closure in the implication graph, including $`s`$. It is the smallest
implication-closed set containing $`s`$. Therefore
```math
 \begin{aligned}
 &\text{some closure-certified subpacket contains }C_s
 \\ &\quad\Longleftrightarrow
 \mathcal R(s)\text{ contains neither a forbidden index}
 \\ &\hspace{43mm}\text{nor a conflicting pair}.
 \end{aligned}
 \tag{IP3}
```
If this test passes, $`\mathcal R(s)`$ itself works by IP2. If it
fails, every implication-closed superset retains the same failure.
The obstruction is either an implication path from $`s`$ to a
forbidden index, or two paths from $`s`$ to the members of a conflict.
Each implication retains its witnessing $`B`$ cycle and physical
loss-owner/connector-owner incidences. Paths may have no repeated index,
but their lengths are not bounded independently of $`t`$.

## 14. Consequence at the negative-family minimum

If $`C_s`$ crosses $`J_A`$, any subpacket containing it and satisfying
IP1 would obey the saved simultaneous bypass criterion and strictly
decrease the negative family. Hence at its minimum every such $`s`$
has the obstruction in IP3. Call this consequence IP4.

By DC6 each interface-crossing packet cycle already has a flexible loss.
The implication test records where that loss forces other packet cycles
and eventually meets a tree loss or a second loss. Its loss-supporting
$`B`$ cycle need not meet $`J_A`$; an interface connector can lie
on an open $`B`$ path.

The selection test is restricted to pole-free packets with connectors
in $`E_{\rm leaf}`$. For connectors touching pole components the
general graphic test remains available, but this simple conflict
criterion has not been asserted. A physical cover, suitable routes
respecting the loss constraints, a test-passing interface cycle and
uniform bounds on chain lengths, implication lengths and core order
remain open.

## Written-proof review

The coordinating and independent three-flow researchers each read and
passed the complete DC1–DC6, revised FR1–FR6 and IP1–IP4 drafts. Both
checked the six-unit pole bound, physical reverse-edge deletion,
vertex-capacity integrality, exact ownership constraints and recomputation
after discarding open chains. Both reviewers then read and passed the
complete saved proof and both navigation changes at the reviewed hashes.
Scoped Markdown, local dependency targets, control bytes, EOF and
whitespace checks passed. The final change records only those completed
reviews.
No graph census, numerical test or formal verification is claimed.
