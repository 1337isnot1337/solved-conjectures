# The internal matching region reached from a standard pole port

From a specified standard-pole port, the forward-reachable internal
matching region is a tree or a graph with one cycle. Every perfect
matching has the same restriction there, except possibly for one
alternating-cycle flip. This bounds the available internal choices,
but neither the region's order nor its physical boundary is bounded.
No deficiency-reducing exchange is forced.

Retain the [full variable-pole minimum GI12](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum),
the [PT2 pole components](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#2-the-two-pole-components-are-explicit),
and the [physical internal matching domain](INTERNAL-MATCHING-FOREST-OBSTRUCTION.md#1-a-physical-matching-domain-with-fixed-exterior-incidences).
The proof uses the same fixed-demand transport as the
[three-edge pole comparison](THREE-EDGE-POLE-MATCHING-COMPARISON.md#1-a-zero-cost-three-edge-reversal).

## 1. The precise port and directed matching graph

Let $`p`$ be a standard positive pole: selected and isolated in the
flexible graph $`F`$. Suppose its tail-three edge goes to an ordinary
selected flexible leaf $`b`$, whose flexible neighbor $`c`$ is selected,
ordinary, flexible-internal, and belongs to the internal matching set
$`X`$. Thus the first two path edges $`p,b,c`$ have tail allocations
three and two.

Recall that $`M_0`$ consists of the saturated edges joining two ordinary
flexible-internal vertices, $`X`$ is their endpoint set, and $`H=G[X]`$.
The physical edges $`M_0`$ form a perfect matching of the bipartite
graph $`H`$. Orient them from unselected to selected, and every other
$`H`$ edge, which is flexible, from selected to unselected. Denote this
digraph by $`D_H`$, and let $`V_0`$ be its full forward-reachable set
from $`c`$, including $`c`$.

Both $`p,b`$ lie outside $`X`$. The vertex $`c`$ has $`H`$-degree one
or two: its frozen flexible edge $`cb`$ leaves $`X`$, while its
$`M_0`$ edge lies in $`H`$. Its other flexible neighbor need not lie
in $`X`$. If it does not, then $`V_0=\{c\}`$; otherwise $`c`$ has
one outgoing $`D_H`$ edge. No exterior neighbor is silently included
in the matching domain.

## 2. Every reached unselected vertex has a frozen leaf edge

Let $`u`$ be unselected and belong to $`V_0`$. Choose a shortest
directed $`c`$-to-$`u`$ path. It is vertex-simple and its edge types
alternate $`F,M_0,F,\ldots,M_0,F`$. Prepend $`p,b,c`$. This remains
a simple physical path because $`p,b\notin X`$. It avoids the other
pole $`q`$, also outside $`X`$.

Transport the positive correction along the whole path, subtracting one
at every tail and adding one at every head. All new allocations remain
between zero and three; every internal vertex receives and loses one
unit. The corrected demand becomes $`d_A+\mathbf1_u-\mathbf1_q`$.
The bisection and its entire negative family stay fixed.

A tail-three edge enters $`F`$, a tail-one edge leaves $`F`$, and a
tail-two edge remains flexible. The internal path has one more flexible
edge than matching edge. Consequently

```math
\Delta|F|=1+\#\{M_0\text{ edges on the path}\}
              -\#\{F\text{ edges on the internal path}\}=0.
\tag{PA1}
```

The new allocation is therefore another full GI12 minimizer before
invoking PT2 or either matching objective.

At $`u`$, the arriving flexible incidence changes from two to three
and becomes saturated. Its other old flexible incidence remains two.
PT2 for the new unselected positive pole forces this remaining edge
$`ue`$ to be its whole flexible component; $`e`$ is unselected with
allocation one. Already in the old allocation, an ordinary unselected
vertex with a flexible incidence of value one is a flexible leaf.
Neither normalized old pole can be $`e`$. Thus $`e`$ is an old ordinary
unselected flexible leaf, and $`ue`$ is frozen outside $`X`$.

It follows that

```math
\begin{gathered}
\text{every unselected }u\in V_0\text{ has exactly two }H\text{ edges:}
\\ \text{its unique incoming flexible edge and its unique outgoing }M_0\text{ edge.}
\end{gathered}\tag{PA2}
```

This is intrinsic to $`u`$, independent of the shortest path chosen.
A chord causes no gap: the untouched second flexible edge is still
forced to have its old unselected leaf endpoint by PT2.

## 3. At most one matching-domain boundary edge and one cycle

Every selected vertex has exactly one incoming $`D_H`$ edge, its
$`M_0`$ edge. Every selected vertex of $`V_0\setminus\{c\}`$ was
reached through that edge, so its matching partner lies in $`V_0`$.
By PA2, every unselected vertex of $`V_0`$ has its unique incoming
flexible neighbor there. Forward reachability retains all outgoing
$`H`$ edges. Hence

```math
\delta_H(V_0)=\varnothing
\quad\text{or}\quad
\delta_H(V_0)\text{ consists solely of the }M_0\text{ edge at }c.
\tag{PA3}
```

The underlying graph $`H[V_0]`$ is connected. Every vertex other than
$`c`$ has indegree one within $`D_H[V_0]`$. If the matching partner
of $`c`$ is outside, then $`c`$ has indegree zero, giving
$`|V_0|-1`$ edges. Thus the region is a tree directed away from $`c`$.
If the partner is inside, all vertices have indegree one, giving
$`|V_0|`$ edges. The region has exactly one cycle, which is directed
and contains $`c`$: a directed cycle reachable from a root outside it
would have an entry vertex with two incoming edges. Trees are directed
outward from this cycle. The singleton tree case is included.

## 4. The exact rematching freedom in the region

If $`\delta_H(V_0)`$ is the matching edge at $`c`$, it is a bridge
in $`H`$ and belongs to every perfect matching. Indeed $`M_0`$ covers
all of $`V_0`$ except $`c`$ internally, so $`|V_0|`$ is odd and this
is its sole boundary edge. After covering $`c`$ externally, the tree
has the unique internal matching supplied by $`M_0`$. Equivalently,
the symmetric difference with any other perfect matching would require
a cycle in that tree.

If the boundary is empty, $`H[V_0]`$ is a whole component of $`H`$.
Its unique cycle alternates between flexible and matching edges,
because the directions alternate between the two colors. Every
off-cycle edge has fixed matching status: a symmetric difference of
perfect matchings consists of alternating cycles. There are exactly
two internal perfect matchings, the restriction of $`M_0`$ and its
flip on this cycle. Therefore

```math
\text{perfect-matching changes affecting }c\text{ are either absent,}
\quad\text{or the one flip of the unique accessible alternating cycle.}
\tag{PA4}
```

Both choices preserve all four objectives by the saved internal
matching theorem. This describes the choices; it does not assert that
one improves a later pole exchange.

## 5. Physical exits and the remaining question

PA3 counts $`H`$ edges only. Every reached unselected vertex has its
frozen monochromatic edge to an ordinary unselected leaf outside
$`X`$. Selected vertices may have frozen flexible edges to selected
leaves or to unselected internal vertices outside $`X`$. Those latter
vertices have their saturated partner outside the internal matching
domain. These are actual physical boundary incidences of $`G`$.

Neither their number nor the order of the outward trees is bounded.
The initial port is also a substantive hypothesis: a whole two-vertex
opposite-color flexible relay after $`b`$, or a frozen continuation
outside $`X`$, is not covered. A global argument must still relate
these internal choices and physical exits to the exact leaf matching
loss. No improving move, upper deficiency or finite core follows.

A separate [matched-corridor exchange](MATCHED-FLEXIBLE-CORRIDOR-EXCHANGES.md)
handles whole opposite-color flexible relays using one actual maximum
leaf matching. It retains explicit endpoint-exposure and cost conditions;
it does not supply a missing physical exit for this internal region.

## Written-proof review

The author wrote and reread the complete PA1--PA4 proof. The coordinating
and three-flow researchers independently read the full actual draft
and passed it, checking the simple-path and chord guards, full minimum
before PT2, the sole possible incoming boundary edge, both region
structures, and exact rematching freedom. They retained the unbounded
physical exterior and the specific starting-port hypothesis.

The author reread the complete saved proof and navigation change. Both
independent reviewers then read the actual saved proof and README diff,
verified the physical file hashes and dependency targets, and passed the
package. Scoped Markdown, inline delimiters, control bytes, links and
whitespace checks passed. No numerical test, formal verification or
resolution of the five-flow conjecture is claimed.
