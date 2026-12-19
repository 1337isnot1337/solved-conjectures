# Chvátal’s toughness conjecture: a defect-tolerant interface transfer

**Status:** structural Hamiltonicity criteria for incomplete physical
interfaces. No unrestricted resolution, independent review, or priority claim.

Let G be t-tough, t≥1, and let S be a separator with at least two
components H_i of G−S. Put B_i=N_G(H_i)⊆S,
p_i=π(H_i), and δ_i=δ_t(H_i) as in
[the separated-shore charge](https://github.com/1337isnot1337/solved-conjectures/blob/47118c8c24f9a9554032551071246543959b00a0/research/chvatal-toughness/SEPARATED-SHORE-CHARGE.md).
Fix a minimum path cover in each component. Assume that each endpoint
of that cover is nonadjacent to at most d_i members of its **actual**
boundary B_i. Internal vertices need not have that property. All
missing-neighbor bounds below refer to actual edges, not completed
copies of S.

## Allocation with local defects

If S is a clique, a sufficient condition is δ_i≥p_i+d_i+1
for every i. More generally put b_i=p_i+d_i+1. It suffices that
|S|≥sum b_i and sum_i max(0,b_i−δ_i)≤t.
Indeed for nonempty index set J, let T be the union of its actual
B_i. If T≠S, remove T and δ-maximizing vertex sets in the corresponding
components. At least one vertex of S survives and gives one
additional component; the selected shores' residual components
are cut off from it. Hence |T|≥sum_{i∈J}δ_i+t≥sum_{i∈J}b_i.
If T=S the total-space condition suffices. Under the stronger
componentwise condition δ_i≥b_i, no separate total-space check
is needed: the all-shore deletion gives |S|≥sum δ_i.
These are precisely Hall's inequalities for allocating disjoint
sets S_i⊆B_i of size b_i, by expanding each component demand
into b_i slots.

Every endpoint in H_i has at least b_i−d_i=p_i+1 real neighbors
in S_i. Orient the p_i paths arbitrarily. Hall assigns distinct
entrance ports, and the fixed-orientation part of
[shared clique port slack](https://github.com/1337isnot1337/solved-conjectures/blob/ce91357df4e2be1b6e105a7d7a88631da51b3822/research/chvatal-toughness/CLIQUE-PORT-SLACK.md) lifts all those
paths into one cycle on H_i∪S_i. Since |S_i|>p_i, at least one
cycle edge lies inside S_i: the outside paths consume exactly
2p_i cycle incidences at S_i, leaving some incidences for
separator edges. Open this cycle at a separator edge to obtain
a spanning path with both ends in S_i. Join the resulting paths
cyclically through the real S clique, including unused separator
vertices as singleton paths. No separator vertex is used twice.

In particular, suppose a finite integer threshold s exists for the
universal-clique class in
[exact interface thresholds](https://github.com/1337isnot1337/solved-conjectures/blob/0e770d3f3833dc3056b77bd75a15cb354d0edfa1/research/chvatal-toughness/EXACT-INTERFACE-THRESHOLDS.md).
Then every (s+d+1)-tough graph of the present type with d_i≤d
is Hamiltonian. Indeed π(H_i)≤δ_s(H_i) by that equivalence.
Use an s-maximizing deletion with a nonempty survivor to get
δ_{s+d+1}(H_i)≥δ_s(H_i)+d+1≥b_i.
Conversely the universal-clique class is included (d=0), so for
every fixed d the existence of a bounded threshold is equivalent,
as a statement about these structured classes. This does not
establish the existence of either threshold independently of
the general problem.

The one additional allocated vertex in the local statement
cannot in general be discarded without more hypotheses.
For p=1, use a three-vertex path a−b−c and a clique of d+1
ports with a distinguished port z. Both a and c see exactly z,
while b sees the entire clique, so it is the genuine boundary.
Both endpoints miss exactly d ports. A spanning path with
endpoints in the clique would need a and c to use both of their
two incident edges, which forces the closed 4-cycle
a−b−c−z−a instead of a path. This literal port obstruction
is not a high-toughness counterexample.

## A separator that is itself incomplete

Suppose instead that each vertex of S misses at most h≥1 other
vertices of S. Put b_i=p_i+max(4h+2,d_i+h), and assume
δ_i≥b_i and |S|−sum b_i+q≥2h+2, where q is the number of shores.
The same cut-Hall allocation works; it never used adjacency
inside S. Each allocated S_i still misses at most h per vertex,
and every outside cover endpoint sees at least p_i+h allocated
ports. Use the flexible-orientation case of
[nearly complete separator slack](https://github.com/1337isnot1337/solved-conjectures/blob/6e98dc4e72b4c07ef28187e5b5e91b2acc650cde/research/chvatal-toughness/DENSE-SEPARATOR-SLACK.md),
with local excess at least 4h+2, to obtain a real local cycle.
As before open a separator edge in each local cycle. Treat each
resulting path and each unused separator singleton as one object;
there are k=q+|S|−sum b_i≥2h+2 such objects. Orient these objects
arbitrarily and put a directed arc i→j for i≠j when the end of i
sees the start of j by a real separator edge. Their starts are
distinct and their ends are distinct. Minimum in- and out-degree
are each at least k−1−h≥k/2. The Ghouila-Houri theorem
(as recalled [here](https://web.mat.bham.ac.uk/D.Kuehn/cyclesurvey3.pdf))
gives a directed Hamilton cycle on the objects (the semidegree
bound ensures strong connectivity). Expanding it yields the
spanning cycle in G. The full theorem charges both local port
incompleteness and global separator incompleteness.

These are sufficient separator certificates. Nothing here forces
a small-defect interface or a nearly complete separator in a
general t-tough graph.

## Weaving without using any local separator edge

There is another local quota that does not require a nearly complete
S_i. Put
```math
b_i=p_i+\max(2d_i-1,d_i+1).
```
Given b_i exclusive allocated ports, choose any ordering and
orientation of the p_i paths. Make p_i+1 separator positions: one
before the first path, one after the last, and one between each
consecutive pair. A middle position can use any common neighbor of
the preceding exit and following entrance, so its list has at least
b_i−2d_i≥p_i−1 ports. An end position has at least b_i−d_i≥p_i+1
ports. Hall applies: a subset of only middle positions has at most
p_i−1 members, and a subset containing an end position sees at least
p_i+1 ports. Thus distinct ports fill all positions, making one
actual path, with both endpoints in the separator, that covers
the full component and exactly p_i+1 separator vertices. No
separator–separator edge is used in building that path. This also
covers d_i=0 (quota p_i+1) and d_i=1 (quota p_i+2).

Use the same cut allocation for these quotas. The remaining
individual separator vertices are singleton objects. If S misses
at most h neighbors per vertex and the resulting
k=q+|S|−sum(p_i+1) objects satisfy k≥2h+2, apply the same
directed semidegree closure to these objects. This gives a second
sparse-interface criterion. One can even choose separately per
shore between a local cycle/opening that uses all its allocated
ports and a weave that may leave unused ports. Only the number
of actual objects left matters at the final closure.

## Asymmetric ports: one end of each path may be very sparse

For the clique-separator conclusion one need not bound the number
of missed ports at both endpoints. Orient each minimum cover path.
Assume every exit in H_i misses at most d_i actual boundary ports,
and each *entrance* has internal degree at most t−1 in H_i.
Entrances may miss arbitrarily many boundary vertices.
With b_i=p_i+d_i+1, the same sufficient budget as above works:
either δ_i≥b_i separately, or |S|≥sum b_i and the sum of positive
deficits max(0,b_i−δ_i) is at most t.

To prove the allocation, each entrance requests one slot from its own
actual S-neighborhood. Give each component d_i+1 further generic
slots, all with list B_i. For a Hall test, let Y be the union of
the chosen lists and let J index components with any chosen generic
slot. For i∈J, we have B_i⊆Y and may count its δ_i by deleting a
local maximizing set. Chosen entrances outside J form an independent
set X: entrances from two different paths of a minimum cover cannot
be adjacent, or those two paths could be joined. Delete their internal
neighbors, at cost at most (t−1)|X|. All vertices of X now survive
as isolated vertices when Y is removed, because their actual S-lists
lie in Y. Other deletions were confined to components in J, disjoint
from X. If Y≠S, a surviving vertex of S gives one extra component;
the Hall test is nonempty so this is a disconnecting cut. It follows
that |Y|≥sum_{i∈J}δ_i+|X|+t≥sum_{i∈J}b_i+|X|. If Y=S, use
the total-space condition (which follows from δ_i≥b_i in the
componentwise version). Hence all entrance and generic slots can
be assigned to distinct actual vertices. Each exit sees at least
b_i−d_i=p_i+1 of the assigned ports; the assigned entrance slots
are already a matching. The fixed-orientation local lift and
spanning-path assembly finish exactly as before.

The internal-degree assumption is used only to pay isolation of
chosen entrances, not for exits or all vertices of H_i. For
h-missing separator edges one can similarly use the
fixed-orientation near-clique upgrade with
b_i=p_i+max(4h+1,d_i+h+1), and impose enough final directed objects
as in the preceding construction. This is an endpoint-specific
charge; it is related to the earlier
[separator attachment flow](../../SEPARATOR-ATTACHMENTS.md) but the
generic slots here are paid by the scaled shore defect and the
local closing criterion needs only exit density. It does not
prove the existence of an appropriate minimum cover in arbitrary
tough components.
