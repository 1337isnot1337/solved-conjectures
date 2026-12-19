# Kelly–Ulam: a sharp cycle witness for all distinct port loads

**2026-12-16. Restricted research result for #1643.** In both middle-layer selector families, for arbitrary distinct nonnegative port loads and any common marker load, there is a connected unicyclic graph whose homomorphism count distinguishes the two placements and whose cycle has length exactly g=h+1. Its pendant trees have depth at most three. In particular the [exact cycle threshold](MIDDLE-LAYER-HOM-CHORDALITY.md) holds without a degree gap. Unlabeled joint-multiset 2-WL also distinguishes within ceil(log₂ g)+2 rounds for every such pair. The [earlier faster bound](MIDDLE-LAYER-WL-ROUNDS.md) still applies under degree separation.

## 1. Recognize positive ports without a degree gap

Only appended leaves have degree one, since each core vertex is in a clique of size at least four. Define L(v) to be the number of degree-one neighbors of v. Only the designated port or marker representatives with positive loads have L(v)>0, and there L(v) is the precise load. A leaf itself has L(v)=0 because its neighbor lies in the core. Write d for the common degree of a port vertex in the bare core and b for the core order. The bare marker is universal, whereas a bare port misses every other port clique, so d<b−1.

For a positive port load j, the pair of local statistics (L(v),deg(v))=(j,d+j) selects exactly the port representative with load j in both hosts. Another port cannot share that load. The marker would be a candidate only at marker load j, but then its degree is b−1+j, not d+j. No argument comparing d+j against all the background degrees is needed.

Tag each state by the positive port labels it sees. If all loads are positive, its neighbors among representatives are its full support. Otherwise only one port has zero load. Label that coordinate by 0. A state sees h or h−1 positive labels; recover the full support by adding 0 exactly in the latter case. A nonstate vertex cannot impersonate any support: port-clique vertices or leaves see at most one positive label, and marker-clique vertices see all positive labels, numbering at least t−1>h. Here h−1≥3 for the families under consideration. This gives uniform recognition over both parents using only the unordered load list, the core degree d and local graph statistics.

## 2. Turn the recognition into an unweighted homomorphism witness

In these two finite hosts, interpolate a polynomial D_1 in the degree with value one at degree one and zero at every other degree appearing in either host. For any function f on host vertices write Af(v) for the sum of its values over all neighbors of v. Then L=A(D_1(deg)). For every positive load j, similarly choose polynomials P_j and Q_j with respective indicator values for L=j and deg=d+j on the finite sets of values occurring in either host. The indicator of the representative labeled j is

    B_j(v) = P_j(L(v)) Q_j(deg(v)).

The function N_j=AB_j takes values zero or one and detects adjacency to that representative. Exact state support recognition is the product of N_j for the positive labels present in the specified support and 1−N_j for the other positive labels. By section 1 it recovers the original state fibers, including those containing the unmarked zero-load coordinate.

Use this recognition to count the closed walks that follow the specified shortest negative support cycle, in its specified order. The same sign-matching argument as in the [earlier degree-separated proof](MIDDLE-LAYER-WL-SEPARATOR.md#2-a-colored-closed-walk-test) gives 2·4^g walks in one host and zero in the other. All supports in the cycle are distinct, and there are exactly two sign sequences in the admissible placement, with four choices at each position.

To eliminate the indicators, use rooted-tree homomorphism functions evaluated at a prescribed image of the root. The constant one is represented by the single-vertex tree. The degree function is a rooted edge count. Multiplying two rooted-tree functions glues disjoint copies of their trees at their roots; applying A adds a new root by one edge. These operations work on linear combinations by linearity and distributivity, with no injectivity requirement. Thus a polynomial in the degree uses trees of depth at most one, L uses depth at most two, and B_j still uses depth at most two. Applying A once more to B_j gives depth at most three for N_j. Products of these functions and their complements remain linear combinations of rooted-tree functions of depth at most three.

Attach the resulting rooted-tree terms to each vertex of the source cycle. Summing their product over cycle homomorphisms gives a finite linear combination of ordinary homomorphism counts from connected unicyclic graphs whose unique cycle is that exact length g. The combination differs between the two hosts, so at least one term distinguishes. The [matching lower bound](MIDDLE-LAYER-HOM-CHORDALITY.md) already holds for these loads: a source with all induced cycles shorter than g cannot distinguish. The threshold is therefore exact without degree separation.

## 3. Ordinary pair refinement at arbitrary loads

In joint-multiset 2-WL, at round one a pair color determines adjacency and the two endpoint degrees. At round two the pair color determines the two L-values by aggregating the neighbor degrees across the joint multiset. At round three it can count, for each endpoint and each positive load j, neighbors with the round-two profile (L,degree)=(j,d+j). This recovers state support labels for both endpoints. The two paths splitting the negative support cycle then give the [balanced matrix-product test](MIDDLE-LAYER-WL-ROUNDS.md#3-two-paths-give-the-exact-enriched-upper-bound) in another ceil(log₂ g)−1 rounds. In total, at most ceil(log₂ g)+2 rounds suffice. The earlier enriched lower bound remains ceil(log₂ g)−1, so the arbitrary-load case is pinned down to a three-round window.

## Scope and attribution

[Lovász Meets Weisfeiler and Leman](https://arxiv.org/abs/1802.08876) supplies the broader homomorphism and refinement context; the rooted-tree identities above are elementary and do not require its classification theorem. [Ivanov](https://arxiv.org/abs/2608.11930v1) supplies the preceding parity-overlap mechanism. The restriction to the middle-layer structures matters throughout. No general reconstruction result, independent review, formal verification or claim of priority is asserted. Direct written audit checked zero port load, marker-load collisions, state-tag uniqueness and the depth of every attached tree.
