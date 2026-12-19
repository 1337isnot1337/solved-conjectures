# Kelly–Ulam: recovering the apex over a disjoint union of cliques

**2026-12-18, #1643. Restricted research.** The ordinary full deck determines a graph if one of its ordinary cards is a disjoint union of cliques. Equivalently it determines any graph with a complete multipartite card, by taking complements. This note gives a motif-count certificate with no global survivor alignment. No priority over the literature on separable graphs is claimed.

## Data to recover

Fix the visible card C=G−v. Its clique component sizes s_i are known; let a_i be the number of vertices joined to the apex v in component i, and b_i=s_i−a_i. It suffices to recover the multiset of pairs (a_i,b_i), since inside a clique all subsets of the same size are symmetric.

If C has a single component, the omitted degree already gives the answer, including small n. Otherwise max s_i≤n−2. For l≥1 and k≥0 define

    T_(l,k) = ∑_i binom(a_i,l) binom(b_i,k).

Use T_(l,k)=0 whenever l+k>max s_i. We show every remaining T_(l,k) is ordinary-deck visible. For any motif with fewer than n vertices, its induced copies meeting v are counted by the total motif count from [Kelly's lemma](https://doi.org/10.2140/pjm.1957.7.961) minus the motif count in C. This fixes the chosen apex without needing a rooted card.

## Extract the binomial moments

**No nonneighbors (k=0).** An induced K_(l+1) containing v takes all other vertices from one clique component, so its count is T_(l,0). In particular these moments give the total Y=∑ a_i. They also give ∑ a_i²=2T_(2,0)+Y.

**At least two neighbors and at least one nonneighbor (l≥2, k≥1).** Use the motif consisting of a clique on l+k vertices and an extra vertex adjacent to exactly l of its vertices. This motif stays connected when any vertex is deleted, since l≥2 and l+k≥3. Thus every copy containing v, after v is removed, stays inside one clique component of C. The remaining vertices then form a clique; counting the edges incident with v shows it sees exactly l of them. Conversely each such sample yields the motif. Hence its apex-containing copy count is T_(l,k); it is immaterial if the abstract motif has multiple possible choices of its extra vertex.

**One neighbor and at least one nonneighbor (l=1, k≥1).** Use a clique of size k+1 with one pendant edge. For k=1 the motif is P₃. The cases where v is an endpoint contribute T_(1,1); when v is the middle vertex, its two neighbors lie in different components. Subtract ∑_(i<j) a_i a_j=(Y²−∑ a_i²)/2. For k≥2 the possibilities are: v is the pendant vertex, contributing T_(1,k), or v is the clique vertex at the pendant edge, contributing

    ∑_i binom(a_i,k)(Y−a_i) = (Y−k)T_(k,0)−(k+1)T_(k+1,0).

Indeed if v occupied any other clique position, removing it would leave a clique of size k with a pendant edge, which is not a disjoint union of cliques, so that position is impossible. In the cut-vertex case the remaining k clique vertices belong to one component and the pendant neighbor of v belongs to another. The equality follows by a·binom(a,k)=k·binom(a,k)+(k+1)binom(a,k+1). Subtract the indicated contribution from the ordinary motif count containing v. Every motif used for l+k≤max s_i has size at most n−1, and out-of-range binomial terms above are zero.

## Invert and reconstruct

The finite polynomial ∑_(l≥1,k≥0) T_(l,k) u^l w^k equals

    ∑_i [(1+u)^(a_i)−1](1+w)^(b_i).

Substitute u=U−1, w=W−1. For A≥1 the coefficient of U^A W^B counts exactly the components with (a_i,b_i)=(A,B). The remaining components have a_i=0 and their sizes are determined by subtracting the recovered sizes from the clique census of C. A graph with the same ordinary deck has C as an available card and reconstructs the same pairs, hence is isomorphic to G.

## Prior art and audit status

[Ma, Shi, Spinoza and West](https://dwest.web.illinois.edu/pubs/adrncm.pdf) treat degree-associated reconstruction of multipartite graphs themselves and their complements, rather than this exact motif inversion from a multipartite card. [Vince](https://people.clas.ufl.edu/avince/files/Reconstruction.pdf) studies reconstruction of branches of separable graphs; existing results in that literature can overlap with parent classes here, and subsumption by all such theorems has not been checked. This checkpoint records a direct mechanism, not a claim that the class is newly settled. The technique does not infer an apex over arbitrary blocks and leaves ordinary Kelly–Ulam open. Direct written check of the P₃ double count, the one-clique boundary, and motif orders; no independent review, formalization or main promotion.
