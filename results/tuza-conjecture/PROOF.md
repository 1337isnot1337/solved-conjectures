# Tuza's conjecture: edge-interface packing profiles

**Status:** exact gluing criteria, not a solution of unrestricted Tuza. Direct written self-audit only; no independent review, formal verification, or priority claim.

## Setting and exact packing optimization

Write nu(G) for the largest edge-disjoint triangle packing and tau(G) for the least size of an edge set meeting all triangles. Let a finite simple graph G have edge subgraphs G_i covering its edges, with common shared edge set S, all private edge sets pairwise disjoint, and every triangle of G contained in at least one piece. The pieces share vertices freely. For T contained in S write G_i[T] for the edge subgraph retaining precisely the interface edges in T (and every private edge of the piece). Define b_i=nu(G_i[empty]) and f_i(T)=nu(G_i[T])−b_i, and put B=sum_i b_i.

The functions are nonnegative, monotone, normalized, integer valued, and increase by at most one when one interface edge is added. Indeed, deleting one edge from a packing destroys at most one triangle. For pairwise disjoint interface subsets T_i put g=max sum_i f_i(T_i). Then nu(G)=B+g. In one direction, unite optimum local packings using the respective T_i, since their private edges and available interface edges are pairwise disjoint. In the other, assign each triangle of a global packing to any containing piece and let T_i consist of the interface edges used by triangles assigned to piece i. These sets are disjoint and the assigned count is at most b_i+f_i(T_i). A triangle entirely in S can still be assigned to just one piece, so no special multiplicity convention is needed.

If each G_i[T] obeys Tuza, then for any T contained in S,
tau(G) ≤ |S minus T| + 2B + 2 sum_i f_i(T).
To see this, first take every edge of S minus T into the cover, then unite local triangle covers of the remaining pieces. Every surviving triangle still belongs to a piece.

## Matroid-union and quantitative transfer

If all f_i are submodular, then each is a matroid rank function: normalization, monotonicity, integrality and the unit-increment bound are precisely the rank bounds and axioms. Edmonds' matroid-union theorem gives
g = min over T contained in S of (|S minus T| + sum_i f_i(T)).
Indeed choosing disjoint subsets in the packing optimization is equivalent to choosing disjoint independent subsets of the corresponding ranks, because each chosen subset can be replaced by a basis without losing its contribution. At a minimizer T, the cover inequality gives
tau(G) ≤ 2nu(G) − |S minus T|.
Thus the exact conjectured factor transfers over an interface of arbitrary cardinality.

There is also a certificate without submodularity. Define q as the same minimum, and let T attain it. The general weak inequality g≤q follows from f_i(T_i)≤f_i(T_i intersect T)+|T_i minus T| and disjointness of the T_i. The cover construction gives excess over 2nu(G) at most 2(q−g)−|S minus T|. In particular, a cut whose size is at least twice the profile-union gap is sufficient even for non-matroid profiles.

Submodularity does not hold automatically, even in a simple chordal graph. Start with a triangle abc and add edges ax,bx,by,cy with x and y distinct new vertices. The only extra triangles are abx and bcy. Take S={ax,cy}. Each singleton alone leaves packing number one, but allowing both gives the two extra triangles as a packing. The gain function is zero on the singletons and one on the pair.

## Small adhesions without matroids

Suppose again each local interface deletion obeys Tuza. If |S| is at most two, Tuza transfers without a rank hypothesis. If g=0, every full piece has its baseline packing count, so unite covers costing at most 2B. If g≥1, buy all edges of S and use baseline covers, costing at most |S|+2B≤2nu(G).

Tuza also transfers if S is exactly the three edges of one triangle. Here g≥1 since that triangle can be appended to all baseline packings. If g≥2 the cover buying all three edges suffices. Assume g=1. Call an interface edge active in a piece when its singleton raises the packing count there. If some edge is inactive in every piece, leave only that edge available and buy the other two; the surviving local packing counts are all baseline. Otherwise every edge is active somewhere. Two different edges cannot be active in different pieces, since combining the corresponding singleton packings would give gain two. It follows that one piece i has all three edges active and all other pieces have none. No other piece j can gain on any proper subset T of S: an edge of S outside T active in i could be packed simultaneously, again giving gain two.

A minimum cover of the full piece i includes at least one edge s of S, because it covers the common triangle. It costs at most 2(b_i+1). With s already covered, every other piece can use a cover of its interface deletion G_j[S minus {s}], whose packing count is baseline, so the total is at most 2B+2. This proves the claim, in particular giving a clique-triangle gluing rule when the pieces and their interface deletions satisfy the factor-two inequality.

The small-adhesion rule also preserves the stronger property that every edge subgraph obeys Tuza. If all original pieces have that property, delete any set of edges from their union and restrict the pieces accordingly. A two-edge interface stays of size at most two. A triangle interface either survives as the same triangle or becomes a set of size at most two. The restricted pieces, including further interface deletions, still satisfy the local premise. Induction therefore allows repeated edge or clique-triangle gluing of pieces with the edge-subgraph property. This closure observation does not claim novelty for familiar graph classes obtained in that way.

## Iterating the rank transfer

Suppose the interface has two disjoint parts, S to be forgotten after gluing and O to be retained as ports for a subsequent gluing. Assume the local profiles on S union O are matroid ranks and every local interface deletion satisfies Tuza. Let M be the union of these matroids. If just the outer ports in T contained in O are retained, the exact packing optimization gives nu = B + rank_M(S union T). The cover argument on that restriction gives the factor-two bound for every T. Relative to the new baseline with no outer ports, the new gain is rank_M(S union T)−rank_M(S), exactly the rank after contracting S in M and restricting to O. Thus the two required properties, the local factor-two cover inequality for all port deletions and a matroid rank gain profile, both survive gluing and forgetting internal ports. The criterion can be applied repeatedly, without assuming the intermediate profiles anew. Absent ports in one piece can be treated as loops in its profile. At every stage the triangle-containment and private-edge-disjointness hypotheses still have to hold.

## Prior art and audit

The original target is the inequality of [Tuza](https://doi.org/10.1007/BF01787705), and [Vuong, arXiv:2612.12882v1](https://arxiv.org/abs/2612.12882v1) gives a general 8/3 bound, not two. The ingredient used for the normalized submodular profiles is [Edmonds' matroid-union rank formula](https://www.researchgate.net/profile/Jack-Edmonds-2/publication/226200830_Matroid_Partition/links/0deec51d1e5ee4de7b000000/Matroid-Partition.pdf), not a new matroid result. [Tsujimura's overlap-core density theorem](https://arxiv.org/abs/2611.11128v2), the [earlier repository overlap argument](https://github.com/1337isnot1337/solved-conjectures/blob/d3d7f68677c6e6846adca4ad4e1383084253308c/research/tuza-conjecture/OVERLAP.md), and the [recent separator and prescribed-page notes](https://gist.github.com/Magicalliuning/3a38273c2bfae8c5ea9998a1a2f754f4) concern related but different reductions. A bounded search did not identify the stated rank-defect criterion. No novelty is claimed for the elementary small-interface subcases, which should be compared with graph-separator reductions before any attribution claim.

Audit checked private edge disjointness, duplicate interface-only triangles, distinction between omitting and buying interface edges, the upper and lower packing inequalities, and the all-three-active case. No computation, independent audit, or general factor-two conclusion is claimed.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d3d7f68677c6e6846adca4ad4e1383084253308c/research/tuza-conjecture/INTERFACE-RANKS.md), blob `5771f459b62ef5ba8146e7d29775b5cf397d5239`.
