# Reconstruction from bounded cards after cluster vertex deletion

December 19, 2026. Kelly–Ulam campaign, issue #1643. Restricted ordinary-deck theorem with a written self-audit. No independent review, formal verification, priority claim, or general Kelly–Ulam resolution.

## Statement

Let d≥0 and b≥1 be integers, and put
`B(d)=3(1+3+...+3^d)`, `L(d)=d!3^d`, and `K=B(d)+L(d)(b+d)`.
If an n-vertex simple graph G, n≥K, has a set of at most d vertices whose deletion leaves a disjoint union of cliques of sizes at most b, then its ordinary K-deck identifies G against arbitrary simple graphs. The K-deck counts isomorphism types of all K-vertex induced subgraphs, with multiplicity. The result also holds for complements. For fixed d this is a bound linear in b and independent of n, the maximum degree, and the number of residual cliques. It generalizes the number of deletions in SMALL-DECK-CLUSTER-APEX-RECONSTRUCTION.md; it does not improve the one-apex card-size bound there.

## 1. Witnesses for all minimum modulators

A cluster graph is exactly a graph with no induced three-vertex path P3. Indeed, a connected noncomplete component contains such a path as the first three vertices of a shortest path between nonadjacent vertices. Let r be the minimum size of a set meeting all induced P3s.

For a depth budget j, build a tree of chosen sets, starting with the empty set. At a node with chosen set D, if an induced P3 is disjoint from D, record one such triple and, below depth j, branch on its three vertices. At depth j record the triple but do not branch. A node without an uncovered triple is a valid deletion set and need not branch. All selected triples together use at most B(j) distinct vertices. Any set of size at most j meeting those recorded triples can follow a path by choosing one member from each next uncovered triple; the chosen set stays inside it and grows by one each time. It must reach a valid node: otherwise at depth j the chosen set already equals the candidate and the recorded triple is disjoint from it.

If r>j, the induced graph on the recorded vertices therefore has deletion number >j. If j=r>0, the induced graph M on the recorded vertices has deletion number exactly r and has exactly the original minimum deletion sets, as subsets of its own vertex set: the walk proves one inclusion and also shows that every global minimum set lies entirely in M. Global minimum sets hit all recorded triples and therefore also all P3s in M. At most 3^r valid size-r leaves exist, so the number m of minimum sets is at most 3^r.

## 2. Intrinsically finding an anchor

The K-deck gives n from its cardinality and all induced counts of orders s≤K by counting each s-subset in binom(n−s,K−s) cards. The previous witness, used with j≤d, shows that r is the largest deletion number seen among the induced subgraphs of size at most B(d) when r≤d; it also proves that a mate cannot have r>d. The deck rules out K_(b+d+1), as every clique loses at most d vertices to the promised deletion. Thus deleting ANY minimum set from either graph leaves cliques of sizes at most c=b+d. If r=0, the counts of cliques of sizes 1 through c give the component multiplicities by descending triangular inversion, so suppose r>0.

Among observed isomorphism types of order at most B(r) and deletion number r, choose M with the smallest number of minimum deletion sets. In ANY induced occurrence of M in the parent, intersecting a global minimum set with the occurrence hits every P3 there, so all r of its vertices lie in the occurrence. Hence the intrinsic family of minimum sets of that occurrence contains the global one. The witness in section 1 attains equality, so the chosen minimum is m, and in every occurrence the intrinsic and global families coincide. This rule also applies in any same-deck mate. Merely choosing a small pattern of deletion number r, without minimizing the family cardinality, would not justify the converse inclusion.

## 3. What the ordered signatures record

For each ordered tuple a listing a minimum deletion set, record the adjacency bits inside a. Color each other vertex by its 0–1 adjacency word to a. For every nonzero multi-index k of total size at most c, record x_k(a): the number of subsets outside a that induce a clique with exactly k_alpha vertices of each color alpha. This works for singleton subsets as well. Writing n_{C,alpha} for the count in residual component C, we have
`x_k(a)=sum_C prod_alpha binom(n_{C,alpha}, k_alpha)`.
Consequently sum over nonzero k of x_k(a) u^k, after substitution u_alpha=z_alpha−1, equals `sum_C z^{n_C} - (#components)`. Nonconstant monomial coefficients give the multiset of nonempty colored component types exactly. Together with the internal adjacency bits, this signature determines the whole graph up to isomorphism: glue each colored clique to the ordered tuple as specified, with no edges between cliques.

## 4. Recover the multiset without labeled cards

There are N=r!m ordered tuples. To recover their signatures it suffices to extract all homogeneous power sums of degrees 1 through N of their linear forms in separate indeterminates, one per coordinate. Equivalently, extract sums over all ordered tuples of every product of j coordinates, 1≤j≤N.

Count configurations consisting of an induced copy of M (a subset), one ordered tuple listing an intrinsic minimum set of that copy, and j coordinate tests. An adjacency-bit test checks the specified edge in the tuple; a clique-coordinate test selects a subset of at most c vertices outside the tuple, with the required clique and color word counts. Different tests may choose overlapping or equal subsets and may use non-tuple vertices of M. Count each configuration on the exact union of the copy and all chosen subsets. On each induced graph of order at most B(r)+jc the number of such configurations with union the whole graph is an isomorphism invariant, obtained by local enumeration alone. Multiplying by the induced counts and summing gives the global count, with no unlabeled symmetry factor. By section 2 each occurrence sees the same global ordered tuple family, so division by the nonzero number of occurrences gives the desired coordinate-product sum. The union is within the deck bound since N≤L(d).

Newton identities over the rational polynomial ring recover the monic polynomial whose roots are the N linear forms. Its monic linear factors with multiplicity are unique (or factor over the rational function field). Read any one signature and reconstruct by section 3. A mate has the same anchor and sums, so gives the same graph. Complementation commutes with taking induced cards.

## Audit and literature boundary

Checked the depth-r invalid leaves, global versus local minimum-set equality, recognition against an unrestricted mate, empty-cluster and singleton cases, the constant discarded in binomial inversion, and the overlaps permitted in counting products. No numerical or formal checks were used; the argument is symbolic. K may be larger than necessary; no optimality claim. The result does not handle residual cliques of unbounded size for fixed card size or prove general reconstruction.

Branching on an uncovered induced P3 is standard in [Hüffner–Komusiewicz–Moser–Niedermeier](https://www.hmoser.info/cluster-vertex-deletion-tocs08.pdf) and [Boral–Cygan–Kociumaka–Pilipczuk](https://doi.org/10.1007/s00224-015-9631-7). The witness is used here to identify ALL minimum solutions intrinsically, rather than to compute one solution in a labeled input. [Spinoza–West](https://dwest.web.illinois.edu/pubs/krecon.pdf) study reconstruction from smaller decks, including connectivity and degree bounds, while [Ma–Shi–Spinoza–West](https://dwest.web.illinois.edu/pubs/adrncm.pdf) use a different information model (degree-associated full cards) for complete multipartite graphs and their complements; [Kostochka–West, §6](https://dwest.web.illinois.edu/pubs/krecsurv.pdf) includes bounded cluster/component cases. [Groenland–Johnston–Scott–Tan](https://doi.org/10.1007/s11856-025-2858-3) treats smaller decks for trees, connectivity and degree sequences. The earlier apex note on this branch uses the same anchored-moment idea. Bounded searches on cluster vertex deletion, vertex integrity and smaller-deck reconstruction did not establish an exact prior theorem with the stated hypotheses and bound; precedence remains unresolved. No catalogue or main-branch promotion pending independent review of a consolidated package.
