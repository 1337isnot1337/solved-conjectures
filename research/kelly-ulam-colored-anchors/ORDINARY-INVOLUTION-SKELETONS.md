# Kelly–Ulam: prime skeletons with vertex orbits of size at most two

2027-01-02. **Research only. General conjecture OPEN.** This is a restricted reconstruction criterion, not a solution, no independent review or mechanization. The critical-half-graph application is explicitly anticipated in earlier literature; do not present it as new. The wider criterion below is a direct self-audited derivation; priority is unverified.

## Statement

Let K be a finite simple prime graph of order at least four, with every orbit of Aut(K) of size at most two. A proper inflation G=K[I_v] replaces each v by a nonempty arbitrary graph, joins distinct fibers completely precisely at skeleton edges, and has at least one nonsingleton fiber. Write p_H(x)=det(xI-A_H). For each two-point orbit choose representatives v_i^+,v_i^-.

Form a signed graph on the two-point orbits: the edge ij has weight B_ij=A(v_i^+,v_j^+)-A(v_i^+,v_j^-), when nonzero. Put B_ii=-A(v_i^+,v_i^-). Then:

1. Every proper inflation with at least three nonsingleton fibers is reconstructible, without any further condition.
2. Every inflation with exactly two nonsingleton fibers is reconstructible except possibly if both have order two, lie in different two-point orbits i,j of the same signed-component, and (B^k)_ij=0 for every k>=0. In particular, if each signed component is balanced (one can change signs at vertices so all edge weights are positive), or if each pair in a component has a unique shortest path, then *all* two-nonsingleton inflations are reconstructible.
3. Every inflation with exactly one nonsingleton fiber of order at least three is reconstructible. For one fiber of order two, it suffices that the ordered pair (p_{K-v},p_{complement(K)-v}) separates distinct vertex orbits of K. Separation by ordinary skeleton degree alone suffices as well. Consequently, the combination of the indicated single- and two-site conditions proves reconstruction of every proper inflation of K.

Reconstruction throughout is against arbitrary graphs with the same ordinary unlabeled vertex-deleted multiset, not just a class-reconstruction statement.

## Published inputs and prior art

Brignall, Georgiou and Waters (BGW), *Modular decomposition and the Reconstruction Conjecture*, J. Combinatorics 3 (2012), DOI 10.4310/joc.2012.v3.n1.a6, https://arxiv.org/pdf/1112.1509 (v2): Theorem 3.2 recognizes the skeleton K, Lemma 3.3 gives fiber graph-type multisets in original automorphism orbits when there are at least two nonsingleton fibers, Lemmas 3.4–3.5 identify the unique nonsingleton fiber type in the other cases. Theorem 4.1 reconstructs if a nonsingleton fiber has a vertex deletion type absent in its original orbit, provided |K|<=|G|-2. Section 4 explicitly mentions reconstructibility of inflations of critical graphs by case analysis in the discussion of Theorem 4.4; Section 5 isolates the hereditary orbit obstruction. Thus the half-graph case below is a proof of an earlier observation, not a priority claim.

Schmerl and Trotter, *Critically indecomposable partially ordered sets, graphs, tournaments and other binary relational structures*, Discrete Math. 113 (1993), 191–205, https://doi.org/10.1016/0012-365X(93)90516-V, classify critical prime graphs. The half-graph description is also explicit in the primary 2026 paper *Decomposability dimension of graphs*, https://www.sciencedirect.com/science/article/pii/S0012365X2600405X.

Sathiyabama and Monikandan, *On the reconstruction number of generalized join of graphs*, https://doi.org/10.1016/j.disc.2025.114881, study generalized joins, including reconstruction number three when all fibers are nonsingletons and class-reconstruction results with singleton fibers. The accessible publisher text did not establish the present signed-component criterion; full text access was unavailable. Skums, Suzdal and Tyshkevich, https://doi.org/10.1016/j.disc.2009.03.007, prove a different operator-decomposition criterion for specified hereditary pairs. The group observation below is an elementary special case of 2-orbit closure, not a novel general group theorem; see https://doi.org/10.1007/s10801-021-01060-8. The spectral quotient and determinant identities used here are standard linear algebra. Direct searches also included twin-vertex duplication, rooted generalized cospectrality (https://arxiv.org/abs/2408.02488), and the spectral reconstruction problem. No priority assertion for the wider criterion is justified by this nonexhaustive search.

## Proof

### A. All possible orbit flips

Each automorphism fixes all singleton orbits and acts by either identity or flip on each two-point orbit. Between any two such orbits the projected group on the two flip bits is a subgroup of C2 x C2, surjective on each coordinate. It is either the full product or the diagonal. In either case the cross adjacency block has form [[a,b],[b,a]], a,b in {0,1}; if the projection is full then a=b. Edges to a singleton orbit have identical entries from the two vertices. Edges inside a pair impose no constraint on its flip.

For a nonconstant cross block (a!=b), preserving adjacency is equivalent to flipping both pairs or neither. For constant blocks there is no constraint. Hence the entire Aut(K) is exactly the product of independent simultaneous flips on connected components of the signed graph: every automorphism obeys these edge constraints, and every choice obeying them preserves *all* adjacencies and is an automorphism. This includes isolated pair vertices. No additional parity relation among components is possible. Changing choice of representatives conjugates B by a diagonal sign matrix, so its zero-power-entry criterion is invariant.

### B. Ordinary deck reduces to orientation

BGW recognizes K and all fiber type histograms used below. If there is only one nonsingleton fiber of order >=3, BGW Theorem 4.1 applies (its own orbit has no other nonsingleton and no fiber of the deletion type), or recover the fiber by Lemma 3.4 and inflate the unique nonsingleton position in a skeleton-preserving card.

For two or more nonsingletons, assume Theorem 4.1 does not apply. Then in every orbit containing a nonsingleton, its nonempty induced deletion types must already be present in that orbit. Repeatedly descending deletion types shows the orbit contains a singleton. An orbit has size <=2, so it contains precisely one nonsingleton, and that nonsingleton must have size two (otherwise its immediate deletion has size between 2 and its own size and is absent). Thus all nonsingletons have order two, one in each of M distinct two-point orbits. In every active orbit the actual type (edge or independent pair) is known. The unknown information is a bit specifying which of the two positions contains the nonsingleton. By A the assignment is determined up to independent common bit flips in signed components by the relative bits for pairs of active orbits in each component.

For M>=3, fix any two active orbits and delete a vertex in a third nonsingleton. The resulting card has skeleton K, because every fiber remains nonempty, and loses precisely the nonsingleton in that third orbit. Comparing any deck mate gives a card with the same skeleton and same unique missing active orbit. BGW histograms identify the orbit; a singleton deletion could not preserve the skeleton of order |K|, since the remaining graph is an inflation of K minus that singleton site and has skeleton of order <=|K|-1. The matching cards are isomorphic, so their surviving bits agree up to an automorphism of K. In particular the relative bits of our chosen pair in a common component agree. Vary the third orbit for every pair. All relative bits in each component are determined, so the two parents are isomorphic by A. This proves 1. If M=2 and they lie in different components, the independent flips already determine the assignment; no additional card needed.

### C. Two-site characteristic polynomial

Now let M=2 with two active orbits i,j in one component. Write u=v_i^+, v=v_j^+, v'=v_j^-; normalize one chosen orientation at u. The two possible assignments use (u,v) or (u,v'). The fiber at each site is a two-vertex edge if l=1, independent pair if l=0; use l_u,l_v in {0,1} fixed by the histograms.

Within each doubled fiber the difference vector has eigenvalue -l, and its orthogonal complement of fiber-constant vectors has adjacency matrix Q=D A_K D+L, with D_uu=D_vv=sqrt(2), others 1, L_uu=l_u, L_vv=l_v and other entries zero. This follows by using normalized fiber indicators as basis. Factor D from both sides of xI-Q and expand the determinant in the two diagonal perturbations. For parent G with those two sites:

p_G(x) = (x+l_u)(x+l_v) [4p_K(x) - 2(x+l_u)p_{K-u}(x) - 2(x+l_v)p_{K-v}(x) + (x+l_u)(x+l_v)p_{K-u-v}(x)].

The one-site analog is p_G=(x+l_u)[2p_K-(x+l_u)p_{K-u}]. All factors are nonzero polynomials. The ordinary deck determines p_G: p'_G=sum_{cards C}p_C by the principal-minor derivative identity, and the constant coefficient follows from the Sachs expansion using all smaller subgraph counts plus spanning terms? **Do not use that faulty integration step.** Instead use the standard reconstruction theorem for characteristic polynomials from the ordinary graph deck only if established, or the following direct coefficient argument, which suffices here.

Indeed, because the two parents share the two known factors and the two possible p_{K-u-v} terms differ at degree at most |K|-4 (both monic, zero x^{|K|-3} coefficients), the difference of their parent polynomials is (x+l_u)^2(x+l_v)^2 times the difference of the two deleted-pair polynomials. The derivative is known from the ordinary deck, so that difference is constant. The displayed product has a nonconstant factor and cannot be nonzero constant. Thus equality of deck forces *exactly* p_{K-u-v}=p_{K-u-v'}. The single-site analog works the same way with factor (x+l_u)^2. Apply to the complemented parent as well if desired; it also has a known doubled fiber type.

Let R(x)=(xI-A_K)^(-1). Jacobi's principal-minor identity gives
p_{K-u-v}/p_K=R_uu R_vv-R_uv^2.
Since v and v' are automorphic, R_vv=R_v'v'. Thus equality of the pair polynomials implies R_uv^2=R_uv'^2 over the rational functions. At sufficiently large positive real x the resolvent entries between distinct vertices are sums of nonnegative walk counts times x^{-k-1}; both strictly positive since K is connected (prime of order >=4). Hence their sums cannot vanish identically and R_uv=R_uv'. The Laurent series at infinity implies (A_K^k)_{uv}=(A_K^k)_{uv'} for all k>=0.

Let f_i=(e_{v_i^+}-e_{v_i^-})/sqrt(2). Their span is invariant under A_K: cross blocks have the form in A, singleton rows vanish on differences. In this orthonormal basis the restriction is precisely B, including B_ii=-a(v_i^+,v_i^-). The quantity (A_K^k)_{uv}-(A_K^k)_{uv'} equals (B^k)_ij by the same block symmetry (or by applying A_K^k to f_j). Therefore deck equality forces all indicated entries to vanish.

If the signed component is balanced, a diagonal sign conjugation makes all its off-diagonal nonzero entries positive. At shortest-path distance d from i to j, every contributing term of (B^d)_ij uses exactly d off-diagonal moves; no diagonal step can contribute. All products have same sign, at least one exists, and hence (B^d)_ij!=0. If the shortest path is unique, exactly one nonzero product contributes even without balance. This proves 2.

### D. One doubled site

BGW identifies the fiber type l. The one-site formula in C and the derivative equality imply p_{K-u}=p_{K-w} for any other proposed position w. Taking complements implies the corresponding complement polynomials agree too. Orbit separation makes u,w automorphic. Alternatively the reconstructible total edge count satisfies e(G)-e(K)-l=deg_K(u); distinct degrees across orbits suffice. This proves 3.

## Critical graphs and connected bipartite shore-swapping case

For the half-graph H on a_1,...,a_r,b_1,...,b_r with a_i b_j iff i<=j, r>=2, the bipartition is unique up to exchange, degrees are distinct on either shore, and reflection a_i<->b_{r+1-i} is an automorphism. Thus the group has exactly two elements; each two-site orbit has a different degree. For any distinct pair orbits fix u on the a-shore and compare v on that shore with v' on the other. Since H is connected, there is some walk from u to v of even length; no even walk reaches v'. Therefore they have distinct cross-walk sequences, and case C eliminates the ambiguity. By classification and complement duality all proper inflations of critical prime graphs reconstruct. This recovers the observation in BGW, not a new resolution.

The same parity argument works for any connected bipartite prime skeleton all of whose orbits have size <=2 and a shore-swapping automorphism. Every orbit is then a two-point pair spanning the shores. It proves all inflations except the sole order-two fiber case, where the orbit-separating degree or spectral assumption is still needed. This is not limited to chain graphs or a fixed skeleton order.

## Audit and scope

Self-audit: the reduction uses recognizable original skeletons and ordinary cards only, not preassigned labels on cards. All pair bits refer to full automorphism orbits of K, never accidental automorphisms of K-v. The graph group step checks every kind of edge, so does not assume independence of arbitrary flips. The M>=3 pair test always has a distinct active orbit to delete. The polynomial argument explicitly uses derivative equality and common nonconstant factors, avoiding the unresolved polynomial-deck integration issue. Jacobi is applied only over rational functions where xI-A is invertible, and the resolvent sign is justified by positive walk counts. The degree case uses total edges, not hidden vertex identities. Complement leaves prime skeleton and automorphism orbits unchanged. No finite numerical enumeration is needed.

Remaining obstruction even for orbits of size <=2: two marked pairs in a connected unbalanced signed component whose every cross-power vanishes by cancellation, or one marked pair at a vertex whose two deleted characteristic polynomials do not separate its orbit. These are possible failures of the test, not claimed hypomorphic pairs. Next: use ordinary singleton cards to distinguish these candidates; investigate signed-component cancellation and complementary subgraph statistics. General Kelly–Ulam remains open; this belongs on research under #2397 pending a consolidated materially significant independent review.
