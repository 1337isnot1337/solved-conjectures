# Kelly–Ulam: small ordinary decks reconstruct bounded-clique apex graphs

19 December 2026, 02:21 UTC. Restricted ordinary reconstruction theorem, written self-audit. No general resolution or priority claim.

**Theorem.** Suppose a finite simple graph G has a vertex whose deletion leaves a disjoint union of cliques of maximum order at most b, where b≥1. If n≥K=max(12,3b+10), the ordinary K-vertex induced-subgraph deck determines G up to isomorphism among all n-vertex graphs. The bound depends on the clique sizes, not on the number of cliques, the apex degree, or the size of the connected component containing it. By complement the same holds for an apex over a complete multipartite card with each part of order at most b.

Here a K-vertex deck records one occurrence for each subset kept, not for each K-subset deleted. It yields counts of all induced subgraphs on at most K vertices by double-counting extensions of subsets.

## Recognize and anchor the apex set from bounded patterns

A graph is a disjoint union of cliques if and only if it has no induced three-vertex path P3. In the P3-free case, no graph with the same K-deck has an induced P3. Also G has no clique of order b+2, because deleting an apex could remove at most one vertex of a clique. Thus every component of any mate is a clique of order at most b+1. The counts of cliques of each size determine component multiplicities by descending triangular subtraction.

Otherwise let S be the intersection of the vertex sets of all induced P3s in G. It is exactly the set of possible apex vertices and has size a in {1,2,3}. If an arbitrary graph has P3s but their intersection is empty, this is witnessed on at most 12 vertices: choose one P3, and for each of its three vertices choose a P3 avoiding it. Conversely, if the full intersection is nonempty, choose an initial P3 and for each vertex of it not in S choose a P3 avoiding that vertex. Every chosen P3 contains S. The union has size at most 3+(3−a)(3−a), because each subsequent P3 adds at most 3−a vertices. This is at most seven. On the induced graph on that union the P3 intersection is exactly S: the chosen paths already have that intersection and every additional induced P3 contains S.

Consequently from the induced counts up to 12 one can read off a as the minimum intersection size among observed patterns containing a P3, including the value zero if that case occurs. Any mate has the same positive a. Fix one observed pattern M on at most seven vertices attaining a and let A_M be its intrinsically defined P3 intersection. In every induced occurrence of M, the image of A_M is exactly the full graph's apex set: that set lies in every P3 of the occurrence and the two sets have the same cardinality. This works without mixing up embeddings, distinguished vertices, or choices of apex.

## Recover the joint local signatures of up to three apex vertices

For each unlabelled motif F of order at most b+2 and each v in S, let x(v,F) count induced occurrences of F containing v. Set L_v(z)=sum_F z_F x(v,F) in independent formal variables z_F. We recover the power sums P_j=sum_{v in S} L_v(z)^j for all 1≤j≤a. For any ordered list F_1,...,F_j the requisite coefficient can be computed by counting configurations:
- choose a vertex subset inducing M;
- choose v in that occurrence's intrinsic A_M;
- for each i choose an induced copy of F_i on a vertex subset containing v.

Copies may overlap or coincide; the union of all involved vertices has at most 7+j(b+1)≤3b+10 vertices. To count exactly, enumerate the possible unlabelled induced graph on that union, weighting its number of occurrences by the number of configurations on the pattern using all its vertices. Every configuration is counted once by its union. Divide by the positive count of M, since in every copy the allowed distinguished vertices are precisely S. This yields sum_{v in S} product_i x(v,F_i). Expanding P_j gives the desired power sums with their built-in ordered multiplicities.

Newton identities produce the monic polynomial product_{v in S}(T−L_v(z)). Factorization over the fraction field in the z_F therefore determines the multiset of the linear forms, with multiplicity, and hence the full joint signatures. There is no need to associate a globally named vertex to a particular signature.

## Reconstruct from any one recovered apex signature

Fix a signature in this multiset. For any parent with that K-deck there exists v with that signature and with G−v a cluster graph. By the count of K_(b+2), which is zero, all clique components of G−v have order at most b+1 (even if v is not the initially promised apex). Subtract the number of K_s containing v from the graph's total K_s count to get the count on G−v for s≤b+1. Descending triangular subtraction determines the component size multiset.

The [clique-union attachment decoder](CLIQUE-UNION-CARD-EXTENSION.md) takes this multiset and the counts through v of an explicit list of motifs: cliques, almost-cliques, P3, and a clique with a pendant edge. Each has order at most one plus the largest component size in the card, hence at most b+2. The decoder's input is therefore fully specified by the selected signature and the global counts. For completeness, its key moments are sum_i binom(a_i,l)binom(s_i−a_i,h), where s_i is component size and a_i its number of apex neighbors. When l≥2 the induced almost-clique cannot meet more than one component after deleting the apex; when l=1 its pendant-clique count has a cross-component case in which the apex is the cut vertex, which is subtracted using already determined pure clique moments. For the P3 case subtract copies with the apex as middle vertex and endpoints in different components, again from clique moments. Binomial expansion gives the multiset of (a_i,s_i−a_i) for positive a_i; component sizes recover the unattached cliques. Thus the same chosen signature yields the same parent in every possible full graph with the given K-deck, completing ordinary reconstruction.

## Comparison and audit

[Ma–Shi–Spinoza–West](https://dwest.web.illinois.edu/pubs/krecon.pdf) and [the smaller-deck survey](https://dwest.web.illinois.edu/pubs/krecsurv.pdf) study connected components and complete multipartite parents in smaller ordinary decks; disconnected components of bounded order are an earlier setting. [Groenland–Johnston–Scott–Tan](https://doi.org/10.1007/s11856-025-2858-3) develop deletion bounds for trees and recognition and degree information in smaller decks. This result uses a bounded P3 witness and joint signature moments; the parent can have an arbitrarily large connected component with a large apex degree. A bounded exact-scope search for smaller-deck reconstruction of apex cluster graphs found no match. This is not a claim of priority or of optimal K. Written audit checked recognition against arbitrary mates, one-to-three apex ambiguity, counting overlaps and complementing full ordinary cards. No computation or independent review. Keep on research; the unrestricted named problem is still open.
