# Chvátal’s toughness conjecture: exact interface thresholds and maximal projections

**Status:** an exact integer-threshold reformulation for two structured
classes, not for arbitrary tough graphs; additional structure and obstruction
for maximal split projections. No unrestricted resolution, independent
review, or priority claim.

Let U be graphs with a universal separating clique and C be graphs
with a clique separator with each outside component completely joined
to its own actual boundary (different boundaries may overlap).
Let H range over all nonempty finite graphs, π(H) their minimum
path-cover number, and δ_t(H)=max_X(t·ω(H−X)−|X|) as in
[separated-shore charge](SEPARATED-SHORE-CHARGE.md). Use integer t≥1.

* Every t-tough graph in U is Hamiltonian **if and only if**
  π(H)≤δ_t(H) for all H.
* Every t-tough graph in C is Hamiltonian **if and only if**
  π(H)<δ_t(H) for all H.

Thus if U has an integer threshold t, then C has a threshold at
most t+1, sharpening the earlier [factor-3/2 comparison](SPLIT-PORT-DEMAND.md).
Neither threshold is asserted to exist.

## Exact criterion for U

For a graph with universal separating clique of size s and shores
H_i, its toughness condition is s≥sum_i δ_t(H_i), and its
Hamilton condition is s≥sum_i π(H_i), as shown in the shore
charge note. Hence the weak inequalities suffice. If some H has
p=π(H)>δ_t(H), take two disjoint copies of H and join them to a
clique of 2δ_t(H) vertices. Its toughness is at least t and
deleting the clique forces more than 2δ_t(H) paths, so it is
not Hamiltonian. If H is disconnected, one can count its original
components individually; the defining defect is additive over a
disjoint union.

## Exact criterion for C

If p_i=π(H_i)<δ_i=δ_t(H_i) for each component, then δ_i≥p_i+1
by integrality. For every subfamily the physical cut bound gives
at least the summed δ_i distinct separator neighbors in the union
of their actual boundaries. Hall therefore allocates p_i+1
distinct separator vertices per component, disjoint across
components. Choose a minimum cover of H_i and alternate its p_i
paths with its p_i+1 allocated vertices into one actual path with
both ends in the separator; the interfaces are complete.
Join the resulting paths and any unused separator vertices
cyclically using the actual clique edges. This gives a single
spanning cycle. Full 3/2-toughness of a split projection is not
needed; the one extra reservation is per original component,
not per path clone.

Conversely, suppose p=π(H)≥δ_t(H). In particular p≥t. Take
q=2t+1 copies H_i. Make a clique S of q private groups C_i of
size p and a common set R of size t. Join H_i completely to
C_i∪R and to no other separator vertices, and put no edges
between copies. This is in C even if some copies H_i are
internally disconnected.

To verify toughness, for a cut removing T⊆S, every remaining
vertex in an H_i whose boundary is not wholly in T belongs to
the surviving clique component, whenever S−T is nonempty.
If D is the set of groups whose boundary is wholly removed
and D is nonempty, T contains R and the |D| disjoint private
groups. Thus |T|≥t+p|D|. Inside each detached copy let X_i be
the deleted vertices. The bound p≥δ_t(H) gives
p+|X_i|≥t·ω(H_i−X_i). This pays t per resulting component,
with the extra t paying for the surviving clique component.
When S is entirely deleted, every group is detached and the
same inequality is more than enough. If D is empty, any
remaining graph is connected (or has no vertices), so it is
not a separating cut. Consequently this graph is t-tough.

But in any Hamilton cycle group H_i would need at least p
exterior runs. If it used no edge from H_i to R, its runs
would require at least 2p incidences at the p private C_i
vertices. They would saturate every private vertex and
leave the group and its private separator vertices isolated
in the cycle, impossible. Hence every H_i uses an edge to R.
Only 2t such incidences are available, but q=2t+1. The graph
is non-Hamiltonian. This supply-demand argument proves
necessity, not a new unconditional high-toughness example:
existence of H with p≥δ_t(H) at large t is precisely the
structured obstruction left to show or exclude.

If U holds at t, the weak inequality for every H implies
δ_{t+1}(H)≥δ_t(H)+1≥π(H)+1: use a maximum for δ_t with at
least one survivor. Thus C holds at t+1. At the same
integer t it holds exactly when all those weak inequalities
are strict.

## Edge maximality is preserved by exact split projection

If G is edge-maximal non-Hamiltonian among graphs of its order,
its exact [split projection](SPLIT-PORT-DEMAND.md) Q at a
complete-interface clique separator is also edge-maximal
non-Hamiltonian. Add a missing edge between a clone of H_i
and a separator vertex, or between clones from two different
groups. Add the corresponding one edge between actual vertices
in G. By maximality that graph is Hamiltonian. Collapse its
shore runs as usual, retaining the one special run endpoint
in each touched group through shortcutting down to p_i clones;
the new edge is then exactly the desired one in Q (identical
clones may be relabeled). An added edge within a clone group
can occur only if p_i≥2. Then H_i has a missing edge; adding it
in G gives a Hamilton cycle whose number of runs in H_i must
be p_i−1: one edge can lower the path-cover number by at most
one (delete it from a new minimum cover), and p_i or more runs
would have given the original Q a Hamilton cycle. Collapse this
cycle, then split one of its p_i−1 clone occurrences into two
consecutive clones using the newly added clone edge. This yields
the required Hamilton cycle after that missing edge is added
to Q. These are all possible missing edges since S is complete.

For example, the Bondy–Chvátal degree-sum closure condition in
an edge-maximal non-Hamiltonian Q yields, for any missing edge
between clone u and separator vertex v,
|B_u|+deg_I(v)≤|I|. Indeed their total degree sum must be
at most |V(Q)|−1. This constrains the crossing witness but
does not eliminate it.

## Large additive slack is possible even in maximal split projections

The additive-slack example from the split projection note is
already **edge-maximal** when q=2h+1, the common clique has h
vertices, and all private pairs of independent/clique groups
have the same size p≥2. A normal private group has an alternating
spanning path with one independent end and one clique end,
and either end can be chosen arbitrarily within its own side.
Two such groups can be paired by using a common R vertex between
their independent ends, giving one path with both ends in the
clique. A collection of such paths can be joined cyclically using
the actual clique edges.

If the new edge joins independent vertices from different groups,
it joins two normal groups into one clique-ended path without
R. Of the remaining 2h−1 groups, pair 2h−2 through h−1 common
vertices and attach the last independent end to the last common
vertex (which itself becomes a clique end). If the new edge
joins an independent vertex to another group's private clique
vertex, choose those as the ends of their normal group paths,
then the combined path uses one independent end and one clique
end. There are now 2h such paths, pairable through all h common
vertices. If the new edge joins two independent vertices of
the same group, use it in a spanning path with two clique
ends in that group: alternate except for the one adjacent
independent pair. Then pair the other 2h normal groups.
In every case there is one spanning cycle after joining the
remaining ends. Thus neither edge maximality nor arbitrarily
large additive Hall surplus alone repairs cycle connectivity.

This strengthens the obstruction to purely projected arguments,
not the known toughness threshold lower bound. Primary context:
[Chvátal on maximal non-Hamiltonian graphs](https://kam.mff.cuni.cz/~chvatal/ham.pdf)
and [Kratsch–Lehel–Müller on split graph toughness](https://doi.org/10.1016/0012-365X(95)00190-8).
