# Checkpoint 09: flexible spoke assignment within cycle pairs

The child-endpoint policy of checkpoint 08 is sufficient but not
necessary. Stay with at most two cuts per Hamilton cycle and use
only the unused x-spokes. For a one-cut cycle, build one slot whose
eligible labels are the two endpoints of its cut. For a two-cut
cycle, the cut graph on the old labels has two path components.
Build one slot per component, eligible for the endpoints of that
component (one label when a component is a singleton). A matching
of all slots to distinct eligible labels outside N_R(x) gives
valid replacements: a one-cut cycle becomes a path by appending x,
and the two components of a two-cut cycle join via x into a path.
If there is a singleton component, there is also a valid alternative:
drop the singleton and give both slots the distinct endpoints of
the nontrivial component (forced as a set). For odd m≥3 these are
all options under the policy of placing spokes at cut endpoints: for disjoint
cuts, a choice putting both spokes into one segment leaves the
other nontrivial segment separate and produces a cycle or branching,
neither of which can be covered by a single path. The two resulting
nonempty components cannot be covered by two paths. With adjacent
cuts, that reasoning fails exactly when the isolated singleton
is unused.

## Exact structural reformulation for the endpoint-only policy

For a fixed choice of which adjacent-cut cycles drop their
singleton, form a multigraph H on the m old vertices, with one
edge per slot joining the two eligible labels, and a loop for a
singleton slot. Keep labels in N_R(x) as forbidden vertices. An
assignment is equivalent to orienting every edge of H towards a
distinct nonforbidden endpoint. Total edges are m-|N_R(x)|.
For a connected component C on v vertices with a forbidden labels,
the count e≤v−a is necessary. Global equality forces equality in
every component. Since e≥v−1, the only possibilities are trees with
one forbidden vertex (orient away from the forbidden vertex) and
unicyclic components with none (orient the cycle cyclically and
off-cycle branches away from it). This includes isolated forbidden
vertices, double-edge cycles and loops.

In the default two-cut case the operation on R−x is a 2-switch,
reconnecting the cut endpoints along the respective remaining
segments instead of along the removed edges; for adjacent cuts
this replaces a wedge with an edge and a loop. One-cut edges stay
unchanged. Dropping singleton instead gives two parallel edges
between the nontrivial segment's endpoints. Thus exact matching
in this policy has a linear-time graph criterion for a fixed set
of singleton choices and a fixed top labeling. It may bypass
disjoint pairs whose orientations oppose under the rooted
child policy.

Correction/scope: the endpoint-only restriction is part of this
criterion. If spokes attach at internal vertices, the resulting
pair of paths could share a branching vertex (and need not be
a single path or cycle). The preceding necessity observation
therefore covers endpoint-only choices, not arbitrary placements
of new spokes after the cycle chops. Likewise, a spoke to an
unrelated old label inside a different segment is outside the
endpoint-only slots.

## Strict gain over the child policy

At m=5 and x=5, use top edges 01,02,03,24,35. In cycle order
from the companion script, cycle 0 has opposed disjoint cuts
3→0 and 2→4, so the child-spoke rule fails for this labeling.
Give that cycle spokes to 2 and 4 instead; give cycle 1 spokes
to 0 and 1. The new top uses only spoke 35. The checker
reconstructs each modified cycle or spanning path, verifying
disjointness and all 15 edges. This is a strict separation for
a fixed top labeling, not an assertion about all its labelings.

## Removing the singleton branching in polynomial time

For adjacent cuts let the three relevant labels be the isolated
old vertex u and the two endpoints a,b of the other segment.
With x replacing u, choose {a,b}; with x connecting that segment
to u, choose {u,a} or {u,b}. Thus any two distinct labels from
the same triple suffice. Give this cycle two identical slots
with all three labels eligible before deleting N_R(x). One
bipartite matching now captures every choice, without branching.

There is also a compressed exact test. Form a multigraph from the
ordinary two-option slots only (one-cut cycles and disjoint two-cut
cycles). A component with v vertices, e edges and a forbidden
vertices must satisfy e+a≤v. If it is tight, orient it internally
as above, leaving nothing available to the triple slots. The only
loose component is a tree with no forbidden vertex; its one unused
label can be any vertex, by orienting away from that vertex.
Contract each loose component to a single available unit. Each
adjacent-cut cycle then claims two distinct units represented
among its three labels. A second matching decides this condition.
The original counts force exactly as many loose units as slots.

On 7,000 seeded labeled Prüfer trees at even orders 4–16, 2,320
pass the imposed two-cut cap. All 2,320 gave identical decisions
by complete singleton branching, the single slot matching, and
the compressed test; 1,942 were feasible for their fixed labels.
The over-cap labels were not tried under this criterion.

The companion replay script also checks all four saved checkpoint
08 certificates directly from their labelings, without rerunning
the search. At n=100 it independently recounts 1,735 direct
lower-to-lower transfers from the complete reconstructed partition.
