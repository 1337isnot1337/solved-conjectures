# Directed cycle-state packets and exterior-pair debt

Every root-free cycle in the compatible-state graph gives a legal
colour-changing packet. A directed cycle survives on each affected
switchable component, supplying all lost-arc bypasses simultaneously.
At the full minimum the negative family is therefore unchanged, so none
of these cycles meets the negative-cut interface. An exact cost inequality
then bounds their imbalance between the two states by their number of
fixed outside pairs. Equality gives an actual exchange preserving all
four objectives and the physical graph $`F\cup N`$.

Retain the physical graph $`H_*=(V_*,P_*\cup D_*)`$ and contracted
graph $`K_*`$ from the [compatible-state construction](COMPATIBLE-CYCLE-STATE-CHAINS.md#2-exact-residual-edges-and-a-degree-two-graph).
Its roots are the $`u`$ unmatched leaves. Work at the
[full variable-pole minimum](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum),
with the [third and fourth objectives](POLE-REVERSAL-SURPLUS-EXCLUSION.md#1-refine-the-minimum-while-retaining-both-original-objectives).
Use the complete [ZC cycle states](MATCHED-FLEXIBLE-CORRIDOR-EXCHANGES.md#6-a-zero-cost-cycle-preserves-the-whole-matching-response)
and their simultaneous switches. Write $`S=A`$ and $`U=V(G)\setminus A`$
for the selected and unselected colours in a starting state. These results
do not bound $`u`$, force equality in the cost inequality or control the
discarded physical incidences.

## 1. A legal packet and four exact local cases

Let $`C`$ be a root-free cycle component of $`K_*`$. Its physical
expansion is a genuine simple cycle alternating $`P_*`$ pairs and
$`D_*`$ edges. Each pair has one retained incidence at each endpoint;
parallel objects in $`K_*`$ remain distinct physical edges. Orient
every pair from $`U`$ to $`S`$ and every $`D_*`$ edge from $`S`$ to
$`U`$. All these edges are bichromatic, so this orientation is consistent
around the cycle.

In every complete bit assignment this is a legal $`D_+`$ packet in the
[allocation convention GI9](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#6-a-reachability-certificate-for-general-cycle-packets).
An active pair has tail allocation three at its $`U`$ endpoint and is
a packet $`N`$ edge. An inactive pair has tail allocation two there
and is a packet $`L`$ edge. Every $`D_*`$ edge has tail allocation
zero at its $`S`$ endpoint and is a packet $`M`$ edge. Each ordinary
$`U`$ vertex loses three on its incoming incidence and two on its
outgoing incidence, changing total seven to two. Each $`S`$ vertex
gains five, changing total two to seven. The poles lie outside $`V_*`$;
equal colour classes on the cycle give a bisection with the same corrections.

Fix a switchable $`Q_j`$ and its original clockwise ZC traversal. In
bit zero its active $`P_j^0`$ pairs are saturated clockwise, with tail
allocation three at $`U`$ and zero at $`S`$. Its inactive $`P_j^1`$
pairs were the clockwise flexible edges with tail allocation one at
$`S`$ and two at $`U`$. In bit one the active $`P_j^1`$ pairs are
saturated counterclockwise from $`U`$ to $`S`$, while $`P_j^0`$ is
flexible with allocations two at $`U`$ and one at $`S`$. Every remaining
edge of $`Q_j`$ is flexible in both states and is not traversed by the
packet.

Using the **starting** colours in the two allocation columns, the complete
table after the packet is

```math
\begin{array}{c|c|c|c}
\text{pair status}&x'(U)&x'(S)&\text{new edge type}
\\\hline
\text{active, unvisited}&3&0&\text{saturated}
\\\text{active, visited}&1&2&\text{flexible}
\\\text{inactive, unvisited}&2&1&\text{flexible}
\\\text{inactive, visited}&0&3&\text{saturated}
\end{array}\tag{DP1}
```

In bit zero the two saturated cases both point clockwise. In bit one
they both point counterclockwise. Every other edge of $`Q_j`$ has
both arcs in the new positive-allocation digraph. A complete directed
cycle around $`Q_j`$ therefore survives in its bit-dependent direction,
so $`Q_j`$ is strongly connected in the final digraph.

Every lost $`L`$ traversal has both endpoints on such a $`Q_j`$.
Although its own positive arc reverses, the rest of the directed cycle
bypasses it in the required direction. The bypasses may overlap each
other or other packets: GI10 requires only final reachability.

This also holds for any simultaneous selection of root-free cycle
components of $`K_*`$. They expand to vertex-disjoint physical cycles.
Every $`Q_j`$ pair is simply visited or unvisited, so DP1 and the
surviving directed cycle hold for all packets at once.

## 2. Negative-family equality and interface placement

GI10 simulates every old positive-allocation arc in the final digraph,
giving

```math
\mathcal B(A')\subseteq\mathcal B(A).\tag{DP2}
```

The updated allocation is admissible with the same correction signs.
The primary family minimum forces equality. A root-free expanded
$`K_*`$ cycle consequently cannot meet the physical interface $`J`$:
GI10 would make this containment strict. The directed bypass proof needs
no additional undirected graphic-closure certificate.

The uncontracted graph $`H_*`$ also has maximum degree two. Every
retained $`J`$ edge is therefore either a bridge of $`H_*`$ or lies
on a cycle component containing unmatched roots. Such a cycle has an
even positive number of roots: $`H_*`$ is bipartite, its cycle has
even order, and all nonroot vertices on it are covered by its physical
$`P_*`$ pairs. Hence there are at most $`u/2`$ exceptional cycle
components. This concerns retained $`H_*`$ edges only; all discarded
original incidences and all lengths remain uncontrolled.

## 3. The exact cost in every bit assignment

For one root-free $`C`$, let $`f`$ count its fixed outside pairs, and
let $`a_j^0,a_j^1`$ count its visited pairs of the two $`Q_j`$ labels.
In bit $`\epsilon_j`$, the $`a_j^{\epsilon_j}`$ pairs are active and
enter $`F`$, while the other visited pairs leave $`F`$. Every fixed
outside pair is active. Thus

```math
\Delta|F|=f+\sum_j
 \left(a_j^{\epsilon_j}-a_j^{1-\epsilon_j}\right).\tag{DP3}
```

DP2 preserves the primary objective. The second minimum makes DP3
nonnegative for **every** bit assignment, since ZC preserves the
starting four objectives in every assignment. Choosing each active bit
to have the smaller visited count yields

```math
f\ge\sum_j|a_j^0-a_j^1|.\tag{DP4}
```

This first constructs an actual complete ZC state, then uses the legal
packet of Section 1. It assumes no simultaneous extension of independently
allowed matching edges. In particular, a root-free cycle with no fixed
outside pair visits equal numbers of the two pair types on each $`Q_j`$
separately.

## 4. Equality gives a colour-changing four-objective exchange

Suppose DP4 is an equality and choose the smaller visited type active
on each $`Q_j`$. DP3 is then zero, preserving both GI12 objectives.
Let $`a`$ be the total active visited pairs, including the $`f`$
fixed outside pairs, and let $`l`$ be the inactive visited pairs. Thus
$`a=l`$.

Each active visited pair consists of two current pole-free leaves,
which both become flexible-internal. Each inactive visited pair consists
of two current internal vertices, which both become pole-free leaves.
Other leaf memberships are unchanged. No added flexible edge attaches
to a pole component: the added edges were matching pairs of pole-free
leaves, and the deleted edges lie inside the $`Q_j`$. Consequently

```math
|Z'|=|Z|-2a+2l.\tag{DP5}
```

Let $`N_{\mathrm{current}}`$ be the complete maximum matching of the
chosen ZC state. Remove its active visited pairs and insert the inactive
visited pairs, now saturated between new leaves. Every remaining matching
edge has unchanged endpoints outside the packet. This gives an actual
matching $`N'`$ of $`E'`$, with

```math
|N'|=|N_{\mathrm{current}}|-a+l.
```

Its exposed-vertex count is exactly the old $`u`$ by DP5. At zero
cost the new state is a full GI12 minimizer, so tertiary minimality
makes $`N'`$ maximum. Pole components are untouched, preserving the
fourth objective. The cycle colour flip is therefore an actual
$`A`$-changing exchange preserving all four objectives. The two pair
roles are simply swapped between $`F`$ and the chosen matching, so

```math
F'\cup N'=F\cup N_{\mathrm{current}}\tag{DP6}
```

as physical graphs, with the same unmatched physical vertices.

The explicit matching formula also holds before imposing $`a=l`$;
zero cost is what retains the earlier minimum objectives. Nothing here
forces DP4 to be attained, reduces a further parameter or produces an
interface cycle or root-to-root route.

## 5. Scope and written-proof review

The complete directed cycles give a stronger certificate than requiring
the [undirected closure test](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#9-an-undirected-closure-test-supplies-the-final-bypasses)
on these packets. DP2--DP4 constrain all root-free cycle components and
all bit choices without enumerating states. They leave unmatched roots,
fixed outside pairs, discarded physical incidences, lengths and original
response compression open. No finite-core or five-flow proof follows.

A [paired-wire continuation](FINITE-WIRE-RESPONSE-CORE.md) gives a finite
algebraic core at fixed unmatched-leaf count when both poles are reversed.
It retains all open-wire assignments and compresses the closed-wire
support exactly. The count remains unbounded, nonzero-exchange sectors
are outside this representation, and a four-port tensor obstruction
prevents an automatic ordinary-graph replacement.

The author wrote and reread the complete DP1--DP6 draft. The coordinating
and three-flow researchers independently read the full actual draft
against the saved GI, ZC, CG and pole-component conventions and passed it.
They checked both directed orientations, simultaneous bypasses, exact
negative-family equality, root-cycle parity, the independent-bit cost,
the actual matching replacement and preservation of all four objectives.

The author reread the complete saved proof and both navigation changes.
Both independent reviewers then read the entire saved proof and navigation
diffs, verified all three physical hashes and six local dependency targets,
and passed the package. Scoped Markdown, delimiter, control-byte, EOF,
link and whitespace checks passed. No new external theorem, numerical
test or formal verification is claimed.
