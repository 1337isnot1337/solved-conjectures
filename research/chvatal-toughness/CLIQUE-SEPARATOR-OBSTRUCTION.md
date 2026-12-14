# Chvátal’s toughness conjecture: clique-separator gluing obstruction

**Status:** obstruction to a proposed reduction, not a resolution of the
general conjecture or a new lower bound for its toughness threshold.
Uses the published Bauer–Broersma–Veldman construction essentially.
Direct self-audit only; no independent review or priority claim.

For every ε>0 and every fixed integers k≥1 and h≥0, there is a
non-Hamiltonian (9/4−ε)-tough graph G with an actual clique separator S
and exactly two connected shores of equal order. Each shore torso, obtained
by contracting the opposite shore to one mandatory vertex, is spanning
k-linked even after deleting any h vertices of S (or fewer). In particular,
being able to span either torso with even strongly prescribed endpoints
does not by itself allow the two cycles to be combined.

Write π(F) for the minimum number of vertex-disjoint paths partitioning
V(F), allowing singleton paths. The following elementary capacity facts
make the obstruction transparent.

1. If s≥2 and F is nonempty, K_s joined completely to F is Hamiltonian
   exactly when π(F)≤s. A Hamilton cycle loses at most s paths when the
   clique is deleted. Conversely arrange a minimum path cover cyclically
   between distinct clique vertices, using remaining clique vertices
   consecutively. The resulting cycle has at least three vertices, and
   if π(F)=1 there are at least two clique vertices.
2. For s≥π(F)+3k, the same join is spanning k-linked for any k prescribed
   disjoint pairs of terminals. Delete the b terminals in F from an initial
   path cover; the remaining F vertices lie on at most π(F)+b paths.
   Route the first k−1 pairs immediately, through an unused clique vertex
   only when both endpoints lie in F. This uses at most k−1 extra clique
   vertices. Reserve all 2k−b clique terminals. At least
   s−(2k−b)−(k−1)≥π(F)+b+1 free clique vertices remain. Between
   the last two terminals put the leftover paths in any order, with
   one free clique vertex in each gap and any surplus put consecutively
   in such a gap. This spans the graph even if there are zero leftover
   paths, when the free clique vertices give one path between the last
   terminals. The two endpoints and all intervening path units are
   distinct, and every inter-unit edge meets the clique.

## Two connected shores

Fix a target real τ with 0<τ<9/4 and choose a connected τ-tough graph H
of path-cover number p≥3k+h+2 (and hence p≥5). The existence of H is
explained below. Create G by joining a clique of size s=2p−1 completely
to the disjoint union of two copies of H, with no edges between the copies.

The union without the clique has path-cover number 2p, so G is
non-Hamiltonian by Fact 1. It is τ-tough. A separating cut must delete
the universal clique. If its remaining cut in copy i is U_i and
c_i=ω(H−U_i), then when c_i≥2 the cut pays |U_i|≥τ c_i.
For c_i≤1, half the original clique budget, s/2≥τ, pays τ c_i.
Summing gives |S|+|U_1|+|U_2|≥τ(c_1+c_2) for every separating cut.
The two shores are connected. Their equal order is at least the order
of the chosen H, which can be arbitrarily large, and they have no cross
edges even though both see every separator vertex.

Contract either copy to z. This gives K_s joined completely to the
remaining copy of H together with the isolated z in the nonclique side.
That side's path-cover number is p+1 and s−h≥p+1+3k. Thus Fact 2
applies even after h separator vertices are deleted. Also the graph
obtained by deleting a shore entirely rather than contracting it has
the advertised spanning linkage, by the same calculation with q=p.
Despite both robust torsos, an original cycle would need two sets of
p visits to the same 2p−1 separator vertices; that global capacity is
what is lost in the two torso tests.

## Source of the shores

Use Bauer–Broersma–Veldman, [Not every 2-tough graph is Hamiltonian](https://research.utwente.nl/files/6708998/Bauer00not.pdf),
Theorem 4, for H=G(L,u,v,ℓ,m) in their notation. It is built from m
gadget copies with a common clique on their two designated ports and then
joined to a universal ℓ-clique. The gadget L has no spanning u–v path;
its nontraceability obstruction is their Theorem 3.

The endpoint proof gives the following path-cover version. A cover of H
by p paths leaves at most p+ℓ paths after the ℓ universal vertices are
deleted. Every gadget copy must contain an endpoint of one of these paths:
otherwise, the intersection of the cover with that copy consists of
path segments whose ends must be ports. A singleton port could have two
crossings, but two distinct segments would then both have to be singleton
ports, since only two ports exist. They would leave the other gadget
vertices uncovered. Thus there is exactly one segment, a spanning u–v
path, contrary to the choice of L. Therefore
m≤2(p+ℓ) and p≥ceil(m/2)−ℓ.

Choose a fixed P≥3k+h+2 and let m=2ℓ+2P as ℓ→∞. The path-cover bound
gives p≥P. Theorem 4 gives toughness (ℓ+4m)/(2m+1) tending to 9/4.
For all sufficiently large ℓ the copies of H are τ-tough. This produces
the obstruction for τ arbitrarily close to 9/4, with no claim above the
published lower-bound range. If ε≥9/4, a construction at any positive
τ<9/4 is enough. This does not obstruct the expander-core lift, which
used one complementary spanning linkage in the original graph rather
than two independent clique-boundary contractions.
