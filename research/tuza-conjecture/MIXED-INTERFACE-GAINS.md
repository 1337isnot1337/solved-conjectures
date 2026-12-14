# Tuza: mixed matroid and pair-synergy interfaces

**Scope:** exact factor-two gluing theorem under structural packing-profile assumptions. No resolution of unrestricted Tuza, independent review, formal verification, or priority claim.

Use the notation of the [interface-rank proof](INTERFACE-RANKS.md): each piece i has baseline b_i and normalized packing gain f_i(T) when it can use the shared edges in T. Private edges are disjoint, every triangle is local to a piece, and every local interface deletion satisfies Tuza. The glued graph has packing number B plus the maximum sum of gains on disjoint port allocations, where B is the sum of baselines.

## Mixed transfer

Allow two types of pieces.

* A matroid piece has a matroid rank gain function on the common interface.
* A signature piece has a fixed family H_i of nonempty port subsets, with f_i(T) equal to the maximum number of disjoint members of H_i contained in T. In particular its gain may have pair synergy and need not be submodular.

Write H for the union of the signature families. The glued graph satisfies Tuza if each signature uses at most two ports. A more general compatible-cover version is given below. The two types of pieces may appear together in arbitrary numbers.

Take a maximum disjoint family of g_H signatures of H and assign each selected signature to any piece that owns it. When several are assigned to one piece they are still disjoint, so its gain on the allocated ports is at least their number. Choose a transversal C of H of size at most 2g_H. We need C to be compatible with a packing for the lower bound, so the following argument applies when C can be chosen inside the union of a maximum disjoint signature family. This compatibility holds automatically for signatures of size at most two: use the whole union of the chosen signatures, which meets every signature by maximality and costs at most 2g_H.

More generally, to avoid that compatibility issue one can replace g_H by the size of a disjoint signature family whose union contains such a transversal C. On the remaining ports outside C the signature profiles vanish. To obtain the packing lower bound, remove all ports of the selected signature family, not merely C, before allocating matroid gains; if these sets are different the proof below uses their entire union in the cut. Consequently the sufficient hypothesis actually used is that the union of the selected maximum signatures has size at most 2g_H, or a stronger matching/cover compatibility statement that guarantees equal matroid-union rank outside C and outside the union. We make no unconditional claim for arbitrary signature families merely satisfying the auxiliary cover bound.

For the stated at-most-two-port theorem, put C equal to the union of the chosen maximum signatures. Apply Edmonds' matroid union to the matroid pieces restricted to the complement of C. Write g_M for its rank, and choose a cut D in that complement with
g_M = |D| + sum over matroid pieces of f_i(S minus (C union D)).
The signature allocation on C and the matroid allocation outside C combine into a global packing of at least B+g_H+g_M. To cover, buy C and D. Signature pieces now have only baseline packing; matroid pieces have the gains in the displayed rank cut. Apply their local Tuza covers and unite them. The cost is at most
|C| + |D| + 2B + 2(g_M−|D|) ≤ 2(B+g_H+g_M) ≤ 2nu.
No assumption of optimality for the two-stage allocation is needed.

In the more general compatible case let U be the union of the selected signature family, require C contained in U to hit all signatures with |C|≤2g_H, and require that the restricted matroid-union ranks on S minus C and S minus U are equal. Drive the cover cut with the former rank and the packing allocation with the latter; the same inequalities prove factor two. In general the cover bound has an explicit additive penalty twice the difference between those ranks.

## The first higher-order barrier

The at-most-two-port assumption is real. Form a cone on an ordinary path of five edges, and make the three alternating nonadjacent path edges the ports. Each triangle of this graph consists of a path edge and its two apex spokes, so a triangle packing is a matching in the path. With only the two unmarked internal path edges, the baseline is two. Allowing any proper subset of the three marked path edges cannot produce a perfect matching on six vertices, because the full path has a unique perfect matching using all three marked edges. Allowing all three raises the packing count to three. This is an actual triangle-packing profile with pure three-port synergy, neither a matroid rank nor a packing profile of one- and two-port signatures. It shows the transfer hypothesis is not automatic, not that the conjecture fails.

## Audit and provenance

The mathematical inputs are the exact packing decomposition in the preceding research note and [Edmonds' matroid-union rank cut](https://www.researchgate.net/profile/Jack-Edmonds-2/publication/226200830_Matroid_Partition/links/0deec51d1e5ee4de7b000000/Matroid-Partition.pdf). [Vuong's recent general result](https://arxiv.org/abs/2612.12882v1) proves 8/3 rather than two. The direct audit distinguishes a cheap global signature transversal from the union of the signatures actually packed, since confusing the two invalidates the extension. It also checks that several signatures assigned to one piece contribute simultaneously under the exact profile assumption. Targeted prior-art screening did not locate the mixed profile transfer; priority is unverified.
