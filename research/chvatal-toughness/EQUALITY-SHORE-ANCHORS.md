# Chvátal’s toughness conjecture: small equality shores and cycle anchors

**Status:** size constraints on smallest counterexamples and a conditional
cycle-merging certificate. This does not resolve the unrestricted
conjecture, claim priority, or include independent review.

Fix integer t≥1. Let G be an order-minimal non-Hamiltonian t-tough
graph of order n. For a separator S, write H_i for the components of
G−S, p_i for their minimum path-cover numbers, and δ_i for the
scaled scattering defects used in [separated-shore charge](SEPARATED-SHORE-CHARGE.md).
Then p_i≤δ_i and |S|≥sum δ_i. Call a shore an equality shore
when p_i=δ_i. In particular every equality shore has p_i≥t.

## An order price for equality

For any multiset of 2t+1 equality shores (repetition is allowed),
one can form a t-tough non-Hamiltonian graph of order
```math
t+\sum_j (|H_j|+p_j).
```
Use a clique with t common vertices and disjoint private sets of
p_j vertices, one per shore copy. Join each shore to its own private
vertices and to all common vertices, but not to the other private
sets or shores. The proof of the equality construction in
[exact interface thresholds](EXACT-INTERFACE-THRESHOLDS.md) works
with these different shores: a cut disconnecting any shore from the
remaining clique pays the t common vertices and the full private
quota for each detached shore, and δ_j=p_j pays the resulting
component count including internal deletions. In a Hamilton cycle
each shore must use at least one edge into the common set; otherwise
its p_j private vertices would have their entire cycle incidence
budget occupied by that shore's at least p_j runs. There are only
2t common incidences for 2t+1 shores.

Therefore each equality shore in a smallest counterexample obeys
```math
(2t+1)(|H_i|+p_i)+t\ge n.
```
Moreover no separator can have more than 2t+1 equality shores. If
it has exactly 2t+1, it has no other shores and |S| is at most
sum p_i+t. In fact take the indicated distinct equality shores
as copies. Any omitted component contributes |H_j|+δ_j≥t+1
to the original order bound n≥sum_j(|H_j|+δ_j), making the
constructed graph strictly smaller. If none is omitted, a
separator bigger than sum p_i+t also makes the constructed graph
smaller. These deductions apply even when the original separator
is not a clique and the original interfaces are incomplete.
Thus small enough separated shores carry *strict* path-cover
surplus, and equality is a size-limited obstacle.

## Opening equality cycles toward actual anchors

For the remainder assume S is a clique, t≥2, and each shore is
complete to its own real boundary B_i⊆S. Give a strict shore
p_i+1 assigned separator vertices and an equality shore p_i.
Hall provides all these assignments disjointly, since the demanded
size is at most δ_i and the union of any collection of boundaries
has at least its summed defects. Every strict shore can be woven
as one path between any two different designated vertices of its
assigned set, using all of its assigned vertices and all its cover
paths. Every equality shore can be woven as an alternating
cycle on its shore and its assigned separator vertices; p_i≥2
avoids a one-edge degeneration.

Unused separator vertices are available as singleton anchors with
capacity two. The allocated vertices of any strict shore form a
second kind of anchor: at most two distinct assigned vertices may
serve as anchors, and they can be its designated path ends.
For equality shore i we may open its cycle at an edge between any
specified assigned separator vertex a_i and its adjacent shore
end e_i. The open path has ends a_i and e_i, and e_i sees all of
B_i. Thus i can be appended to a chosen anchor vertex in B_i
with a real edge from e_i. If i instead wants to append to another
equality shore j, choose its anchor from B_i intersected with j's
assigned separator vertices, and open j at that very vertex.
No equality shore can accept two incoming such attachments.

This proves the following certificate. On the equality shores
put arc i→j for i≠j when B_i meets the assigned port vertices
of j. Find a vertex-disjoint directed path cover of the equality
shores, allowing singleton paths, and give every terminal shore an
outgoing anchor from its B_i in an unused vertex or a strict
shore's allocated set. Respect the capacities just described.
Then G is Hamiltonian. To verify, choose arbitrary witness vertices
for the internal arcs of those directed chains. Each chain opens
its equality cycles at their successively specified anchors and
becomes a path ending in a strict object or a formerly unused
separator vertex. Distinct attachments into a strict object use
its two designated ends; attaching two chains to an unused
vertex also makes one path. This yields a covering forest whose
ends are genuine separator vertices. Join the forest components
cyclically through actual clique edges. Only the equality-chain
certificate, not an arbitrary directed ordering, is assumed.

For the special certificate where all chains are singletons,
the exact anchor feasibility test is a capacitated Hall condition.
For every family I of equality shores, count two for each unused
separator vertex in the union of their B_i, and for each strict
shore count the smaller of two and the number of its assigned
vertices in that union. The total must be at least |I|. To see
this, let source-to-demand capacity be one and demand-to-eligible
port capacity unlimited; a strict port has capacity one to its
owner, and that owner has capacity two to the sink. Unused port
capacity is two. For a fixed source-side demand family I, minimizing
the port/owner part of the cut gives exactly the displayed count.
Integral max flow produces the feasible anchors when all such
cuts pass.

There is also a cycle version if there are only equality shores
and S is entirely allocated to them. A directed spanning cycle
of their reach graph gives a Hamilton cycle directly, opening
every shore at its predecessor's chosen witness. The reach
graph is strongly connected: for every proper shore family I,
the actual boundary union has at least sum_{i∈I}p_i+t vertices
by the separated-shore charge, so some actual neighbor lies
in an assigned set outside I. Strong connectivity alone does
not imply a directed Hamilton cycle. Thus this formulation
isolates the remaining global cyclic-order difficulty even
after the local capacities have been paid.
