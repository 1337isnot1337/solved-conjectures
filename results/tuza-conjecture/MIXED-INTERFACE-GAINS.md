# Tuza: mixed matroid and pair-synergy interfaces

**Scope:** exact factor-two gluing theorem under structural packing-profile assumptions. No resolution of unrestricted Tuza, independent review, formal verification, or priority claim.

Use the notation of the [interface-rank proof](PROOF.md): each piece i has baseline b_i and normalized packing gain f_i(T) when it can use the shared edges in T. Private edges are disjoint, every triangle is local to a piece, and every local interface deletion satisfies Tuza. The glued graph has packing number B plus the maximum sum of gains on disjoint port allocations, where B is the sum of baselines.

## Mixed transfer

Allow two types of pieces.

* A matroid piece has a matroid rank gain function on the common interface.
* A signature piece has a fixed family H_i of nonempty port subsets, with f_i(T) equal to the maximum number of disjoint members of H_i contained in T. In particular its gain may have pair synergy and need not be submodular.

Write H for the union of the signature families. The glued graph satisfies Tuza if each signature uses at most two ports. A more general compatible-cover version is given below. The two types of pieces may appear together in arbitrary numbers.

Take a maximum disjoint family of g_H signatures of H and assign each selected signature to any piece that owns it. Let U be their union. The allocation realizes at least g_H gain, since all assigned signatures for each piece are disjoint. When each signature uses at most two ports, U is a transversal of H because the family is maximal, and |U|≤2g_H.

Apply Edmonds' matroid union to the matroid pieces restricted to S minus U. Write g_M for its rank and select a minimizing cut D in that complement, so that
g_M = |D| + sum over matroid pieces of f_i(S minus (U union D)).
The signature allocation on U and the matroid allocation outside U combine into a global packing of at least B+g_H+g_M. To cover, buy U and D. Signature pieces now have only their baseline packings, and matroid pieces have the gains in the displayed cut. Unite the local Tuza covers. The cost is at most
|U| + |D| + 2B + 2(g_M−|D|) ≤ 2(B+g_H+g_M) ≤ 2nu.
The two-stage allocation need not be globally optimal.

For arbitrary signatures let C be any transversal of H. Write g_M(C) and g_M(U) for the matroid-union ranks outside C and U respectively. Use the cut formula on S minus C for the cover and still allocate the signature packing on U and the matroid packing outside U. With D a minimizing rank cut outside C, the excess over 2nu is at most
|C|−2g_H + 2(g_M(C)−g_M(U))−|D|.
In particular, |C|≤2g_H and g_M(C)≤g_M(U) suffice. If no matroid pieces exist, the rank terms vanish and a cheap signature transversal alone suffices. When there are matroid pieces, ignoring the rank gap would not be justified.

## The first higher-order barrier

The at-most-two-port assumption is real. Form a cone on an ordinary path of five edges, and make the three alternating nonadjacent path edges the ports. Each triangle of this graph consists of a path edge and its two apex spokes, so a triangle packing is a matching in the path. With only the two unmarked internal path edges, the baseline is two. Allowing any proper subset of the three marked path edges cannot produce a perfect matching on six vertices, because the full path has a unique perfect matching using all three marked edges. Allowing all three raises the packing count to three. This is an actual triangle-packing profile with pure three-port synergy, neither a matroid rank nor a packing profile of one- and two-port signatures. It shows the transfer hypothesis is not automatic, not that the conjecture fails.

## Audit and provenance

The mathematical inputs are the exact packing decomposition in the preceding research note and [Edmonds' matroid-union rank cut](https://www.researchgate.net/profile/Jack-Edmonds-2/publication/226200830_Matroid_Partition/links/0deec51d1e5ee4de7b000000/Matroid-Partition.pdf). [Vuong's recent general result](https://arxiv.org/abs/2612.12882v1) proves 8/3 rather than two. The direct audit distinguishes a cheap global signature transversal from the union of the signatures actually packed, since confusing the two invalidates the extension. It also checks that several signatures assigned to one piece contribute simultaneously under the exact profile assumption. Targeted prior-art screening did not locate the mixed profile transfer; priority is unverified.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/70b32e2e3a8f94ff5c6c93f9cce9a651e983aa27/research/tuza-conjecture/MIXED-INTERFACE-GAINS.md), blob `1d0b4e546d1a1a7afd52020d647ee8634aa7c8e6`.
