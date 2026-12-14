# Chvátal’s toughness conjecture: split projection of component port demands

**Status:** exact reduction for a complete component interface, a
Hamiltonicity criterion, and an obstruction to using only additive Hall
slack. Not a general resolution, independently reviewed result, or
priority claim.

Let G be a finite t-tough graph with a clique separator S and q≥2
components H_i after deleting S. Assume every H_i is joined completely
to its actual B_i=N_G(H_i)⊆S: each vertex of H_i sees all of B_i.
The B_i need not coincide or be disjoint. Put p_i=π(H_i) and
δ_i=δ_t(H_i) as in [the separated-shore charge](SEPARATED-SHORE-CHARGE.md).
Build the split graph Q on S and p_i independent clones for each
component i, each of those clones with neighborhood exactly B_i.

## Exact Hamiltonicity transfer

The original graph G is Hamiltonian if and only if Q is Hamiltonian.
One direction is direct: in a Hamilton cycle of Q substitute the
p_i paths of a minimum cover for the p_i clones, using the actual
complete interface on both ends of every path.

For the reverse, a Hamilton cycle of G induces r_i≥p_i paths
inside H_i. Collapse each such path to a single occurrence that is
adjacent to both preceding and succeeding separator vertices.
The resulting cyclic sequence is a Hamilton cycle of the larger
split graph with r_i clones for group i. Delete any r_i−p_i clone
vertices of each group from that cyclic sequence. Every deleted
clone had two separator neighbors; replace the traversed two-edge
segment with their actual clique edge. Since p_i≥1 for q≥2,
the final sequence has at least three distinct vertices. It is a
Hamilton cycle of Q. There is no assumed spanning cycle on an
individual torso. For the sufficient direction, complete adjacency
is needed only at the two ends of each chosen cover path; the shore's
internal vertices need not see every port.

## Projected toughness and a usable 3/2 criterion

For any T⊆S that contains B_i for all i in a nonempty subfamily I,
physical toughness yields
* |T|≥sum of δ_i over I plus t if S−T is nonempty;
* |S|≥sum of all δ_i when T=S.
Indeed one deletes T and an independent maximizing cut inside each
selected component, leaving their isolated components and, for
proper T, at least one further component represented by S−T.
Unselected components need not remain mutually separate here.
For T=S all q original shores are mutually separate. The maximizing
cuts leave at least one survivor in each used shore; thus every
cut used for these inequalities is disconnecting.

A cut in Q leaving some clique vertices has one component carrying
those vertices, plus at most the sum of p_i for groups with
B_i⊆T, where T is the deleted subset of S. Deleting independent
clones only decreases this additional component count. When the
whole clique is removed, at most the sum of all p_i survive
isolated. It follows that if t≥3/2 and δ_i≥3p_i/2 for every i,
then Q is 3/2-tough. By
[Kratsch–Lehel–Müller (1996)](https://doi.org/10.1016/0012-365X(95)00190-8),
Q is Hamiltonian, and so is G.
In particular this holds whenever each component has a path cover
of size at most 2t/3, since δ_i≥t. The criterion permits distinct
and overlapping actual attachment sets and nontraceable shores.

## Two actual slots are guaranteed in the integer-minimal setting

For t≥2 assume δ_i≥p_i for all i, as in the integer order-minimal
setting. There is a choice of two different vertices of B_i
for each clone of i, with every separator vertex used at most
twice overall. Use the bipartite demand flow: each clone needs two
units, a clone–separator edge has unit capacity, and every separator
vertex has capacity two. For a source-side separator set Y⊆S,
a clone with x available neighbors outside Y contributes a
deficit max(0,2−x). Let I0 be the groups with no neighbor outside Y
and I1 those with exactly one outside neighbor. The required bound
on the total deficit (for any subset of clones) is
```math
2\sum_{i\in I_0}p_i+\sum_{i\in I_1}p_i \ \le\ 2|Y|.
```
There is nothing to show if both families are empty. Enlarge Y
by adding their at most |I1| outside neighbors. The physical-cut
bound gives |Y|+|I1|≥sum of δ_i over I0∪I1
(the possible extra t is not needed; if the enlarged set is all S,
use the global bound). For i in I1, 2δ_i−2≥p_i since δ_i≥max(t,p_i)
and t≥2. For i in I0, 2δ_i≥2p_i. Summing proves the desired
flow inequality. Thus in this case endpoint *slot capacity* is
not the immediate barrier. What is not guaranteed is that those
choices form one cycle with the clique edges.

## Additive surplus does not solve cycle connectivity

For every integer h≥1 and p≥2 there is a split graph with
|N(X)|≥|X|+h for every nonempty set X of its independent vertices
that is not Hamiltonian and satisfies the two-slot condition above.
Take q>2h independent groups U_i of size p and a clique of
disjoint private groups C_i of size p plus h common vertices R.
Each vertex of U_i sees exactly C_i∪R. The Hall surplus is
immediate. The two-slot allocation can be realized by an alternating
cycle on U_i∪C_i for every i. But any overall Hamilton cycle
would have to use a U_i–R edge for each i: otherwise U_i uses both
incidences of every vertex of C_i, forming a closed union of cycles
with no exit from that group. The h common vertices can supply at
most 2h incidences. Thus there is no spanning cycle.
This is an obstruction in the projected split graph, not a
high-toughness counterexample. A valid proof still needs actual
cycle connectivity, not just additive separator reserves and
feasible endpoint capacity.

## Threshold reduction to universal clique separators

Let U be the class of graphs with a separating clique universal to all
outside vertices, and C the complete-component-interface class above.
If all s-tough graphs in U are Hamiltonian for some integer s≥1, then
every nonempty graph H satisfies π(H)≤δ_s(H). Otherwise take two disjoint
copies of H and join them both to a clique of size 2δ_s(H). Any separating
cut deletes the clique, and the two independently maximized δ_s
charges certify toughness s. Deleting the clique from a Hamilton
cycle would need 2π(H)>2δ_s(H) outside paths. This is an s-tough
non-Hamiltonian graph in U, a contradiction. The copies need not
be connected; deleting the nonempty clique separates them.

For any t≥3s/2, δ_t(H)≥(t/s)δ_s(H): use an s-maximizing deletion
and note that the removed-vertex cost is subtracted once rather
than multiplied by t/s. Hence δ_t(H)≥3π(H)/2 for every H.
The split projection above proves all t-tough graphs in C Hamiltonian.
Since U⊆C, the existence of a bounded toughness threshold is
therefore equivalent for these two structural classes. This
equivalence is not an implication for arbitrary tough graphs:
the proof neither forces the complete interface nor proves
that U has any finite threshold.

## Laminar boundaries close the projected cycles at toughness one

There is a stronger conclusion if the distinct B_i form a laminar
family: any two are nested or disjoint. Every 1-tough split graph
with laminar independent-vertex neighborhoods is Hamiltonian (order
at least three). Thus at integer t≥1 an order-minimal counterexample
cannot have a clique separator with complete component interfaces
and laminar boundaries. This includes the universal case while
allowing many different physical attachment sets.

Here is a direct alternating-forest proof. Write S for the clique,
and for a neighborhood B let P(B) count the independent vertices
whose neighborhoods are contained in B. For proper B⊊S that is
itself a neighborhood, deleting B isolates those P(B) vertices
and leaves the nonempty clique remainder. Hence
|B|≥P(B)+1. For B=S, deletion gives |S|≥P(S) whenever
P(S)≥2; if P(S)=1 the necessary inequality is immediate, and
1-toughness in order at least three forces its degree at least two.
Every independent vertex has a nonempty neighborhood.

Process the laminar sets from the smallest upward. At B the maximal
proper descendant sets are pairwise disjoint, so take their already
constructed alternating path forests and the unused B-vertices as
singleton separator paths. All these paths start and end in the
clique. If there are P_child independent vertices already covered
in the descendants, the current path count is |B|−P_child, since
each alternating path has one more clique vertex than independent
vertices. For every independent vertex with exact neighborhood B,
take two different current paths and insert that vertex between an
end of one and an end of the other. Both edges really exist.
Each insertion lowers the path count by one and preserves
alternation. The inequality |B|≥P(B)+1 guarantees sufficient
paths throughout and at least one at the end. The only exception
is the top set B=S when |S|=P(S). Then perform all but the final
insertion as stated, and use the final independent vertex to
join the two ends of the unique remaining path. That path has
distinct ends because the total graph order is at least three.
This closes a spanning cycle. In all other cases take the
forests from the maximal sets and include any unused clique
vertices as singleton paths; join the path ends cyclically by
actual clique edges. If there is only one nontrivial path, its
two ends are distinct and closing gives a genuine cycle; if every
path is a singleton the graph is complete.

Finally, for a complete-interface separator at integer t in the
minimal setting, the separated-shore charge gives δ_i≥p_i. The
projected toughness calculation above, with 1 in place of 3/2,
shows Q is 1-tough. The laminar conclusion then lifts. This is
constructive and does not claim more for crossing boundary sets.
