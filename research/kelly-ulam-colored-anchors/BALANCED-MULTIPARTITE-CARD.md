# Kelly–Ulam: balanced multipartite components in a card

18 December 2026, 17:21 UTC. Restricted ordinary reconstruction theorem with written self-audit. General Kelly–Ulam remains open.

## Theorem

Let G be finite and simple, with n at least 3. Suppose some card C is a union of isolated vertices and connected balanced complete multipartite components. A nonsingleton component has q≥2 parts of size p≥1, hence internal vertex degree d=(q−1)p; a singleton has degree zero. Assume each degree appearing in C specifies a unique component type, and distinct degrees appearing in C differ by at least two. Repeated components of each type are allowed. Then the ordinary deck determines G up to isomorphism. The same conclusion holds if the complement of G has such a card.

More precisely, one such unlabelled card and the joint multiset of each deleted vertex's incident edge, clique, and four-cycle counts suffice. Only proper-order motifs are needed: for a type with q parts use cliques through order q+1 and, if p≥2, four-cycles. The exception where a requested motif would span the parent is handled below. A four-cycle here is counted as a subgraph, not necessarily induced.

## Obtain local records without aligning the cards

Choose a shared card C=G−v. For each motif F of order f<n, its total count in G is the sum of the counts over all cards divided by n−f. Subtracting the count on a particular card gives exactly the number of copies through its omitted vertex, joined into a record across all the motifs for that card. Delete one occurrence of the record for v. Every survivor w has degree d or d+1 according as it is not joined or joined to v. The spaced degree values in C make the ranges {d,d+1} disjoint, hence determine its type and whether it is joined to v. Type means the parameters (q,p), or singleton. No assignment of w to an individual component of that type is required.

## Recover the full attachment pattern from each joined record

In a component of type (q,p), let a_1,...,a_q count apex neighbors part by part. Fix a joined w in part i. Above the baseline for a vertex of its type in C, the number of cliques of size j+2 containing w increases by the jth elementary symmetric polynomial of the q−1 numbers a_h for h≠i, for 1≤j≤q−1. Indeed each new clique uses v and picks one vertex from each of j distinct parts other than i; a selected vertex must be joined to v. The baseline is known from C and the component is vertex-transitive. Consequently the roots of the monic polynomial with those elementary coefficients give the multiset of all a_h outside part i, including zeros. In particular the sum B of those counts is known.

When p=1, the joined vertex's own part has a_i=1. Otherwise use the increase L in the number of four-cycles through w. Any such new cycle contains v and stays in this component after removal of v. If w is opposite v in the cycle, there are binom(B,2) choices of the two common neighbors. If w is adjacent to v along the cycle, write it uniquely as v,w,y,z,v. For z in part i there are a_i−1 choices and d choices of y; for z in any other part there are B choices and d−p choices of y. Therefore
`L = binom(B,2) + d(a_i−1) + (d−p)B`.
As d>0, this determines a_i. The enumeration counts cycles by their edges, so chords neither invalidate a cycle nor duplicate its representation. An isolated w joined to v directly gives its singleton component's attachment.

Thus each joined record identifies the entire unordered vector of attachment counts for its component. If a vector has total A>0, exactly A records per such component identify that vector; divide its frequency by A. For each known component type, subtract the number of components thus recovered from the multiplicity in C to get the number with zero attachment. This determines the rooted extension: permute equal parts and the vertices within each part to match every recovered vector, and match components of the same type and vector. All observations and outputs are invariant under the choice of identification of the common card.

## Boundary and audit

For p≥2 the component has qp≥4 vertices and n≥5, so four-cycles are proper. A requested clique has at most q+1 vertices; equality with n can occur only if p=1 and C is just that single complete component. In that case all vertices of C are interchangeable and the degree of v from the edge count suffices, including n=3. The case of a card consisting only of isolated vertices is reconstructed by the same degree argument (the number of neighbors determines the apex star). The proof works with n=3 without needing triangle totals. Complementation here is at the ordinary deck level, not an assertion about adjacency polynomial decks.

[Ma–Shi–Spinoza–West](https://doi.org/10.11650/tjm.19.2015.4850) treat complete multipartite parents and their complements, not this hypothesis on one card. Bondy's [separable theorem](https://msp.org/pjm/1969/31-2/pjm-v31-n2-p02-s.pdf) already applies to connected separable parents without leaves. [Vince–Yang](https://people.clas.ufl.edu/avince/files/Reconstruction.pdf) recover branches at the pruned center outside a stated exceptional case; their result is relevant but answers a different intermediate question. A bounded primary-source screen for multipartite cards, including unions of complete bipartite components and one-cut-vertex classes, did not locate this local-record criterion. No claim of priority or that the graph class escapes all earlier ordinary reconstruction results. The new checkpoint provides an explicit attachment decoder even when many components of the same type have the same total apex degree. Written audit only; no independent review or computation; not promoted to main.
