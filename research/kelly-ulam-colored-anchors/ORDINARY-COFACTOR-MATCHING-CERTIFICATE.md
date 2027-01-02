# Kelly–Ulam: a polynomial cofactor-matching reconstruction certificate

2 January 2027. **Research checkpoint; general Kelly–Ulam remains OPEN.** Self-audited, no independent review or Lean verification; no priority claim. This is an arbitrary-order sufficient reconstruction criterion and an exact characterization of possible generalized spectral extensions, not a universal reconstruction theorem. It extends the previous [disjoint signed response obstruction](ORDINARY-DISJOINT-SIGNED-RESPONSE-OBSTRUCTION.md) by using the actual ordinary cards rather than their spectra alone.

## 1. Inputs and identities

Let G be a simple graph of order N≥3. Write p_H=det(xI−A_H), R_H=(xI−A_H)⁻¹, B_H=p_H R_H 1, and s_H=1ᵀ B_H. All equalities are over Q(x); no evaluation at eigenvalues is required. The ordinary deck determines e(G) by summing card edge counts and dividing by N−2. It determines p_G and p_complement(G) by Tutte's theorem (or Hagos's theorem from the paired adjacency/complement polynomial deck). The identity

    s_H = (−1)^|H| p_complement(H)(−x−1) − p_H

follows from det(xI−A_H+J)=p_H+s_H. Thus s_G is known. For each occurrence D=G−z the polynomial B_G(z) can be recovered without any labels common to cards. Indeed, the block inverse identity for principal deletion gives

    1ᵀR_G1 − 1ᵀR_D1 = ((R_G1)_z)² / (R_G)_{zz},
    B_G(z)² = p_D s_G − p_G s_D.

The first equality follows by subtracting the Schur-complement inverse on the remaining vertices from the lower-right block of R_G and summing, including the omitted row and column. Since R_G has leading term I/x, B_G(z) is monic of degree N−1; there is a unique such polynomial square root. This is the standard Godsil–McKay rooted walk reconstruction in polynomial form. The complementary B data follow identically.

Choose any occurrence C=G−r; fix an arbitrary vertex numbering of C. The right-hand objects are the other N−1 **occurrences** D in the ordinary deck, distinct even when isomorphic. For y a vertex of C define

    Δ(y,D) = p_C p_D − p_G p_(C−y).

For the true D=G−z corresponding to y=z in this copy of C, Jacobi's complementary minor identity yields

    Δ(y,D) = Q(y,D)²,
    Q(y,D) = adj(xI−A_G)_(r,z).

Indeed R_rr R_zz−R_rz²=p_(G−r−z)/p_G. Since the Laurent series R_rz=Σ_{k≥0}(A_G^k)_rz x^(−k−1) has nonnegative coefficients, Q is either zero or has positive leading coefficient. Its degree is at most N−2, with coefficient of x^(N−2) equal to the adjacency bit a_y=A_G(r,z). These statements hold for disconnected graphs as well; Q=0 is permitted. The sign of a nonzero square root is uniquely fixed.

All Δ are computed from available graphs: the order N−2 graph C−y is an actual induced subgraph of the chosen C, not an asserted correspondence between two unlabeled cards.

## 2. Local tests and theorem

Form a bipartite graph F on the vertices y of C and the other deck occurrences D. Include an edge if:

1. Δ(y,D) has a square root Q in Q[x], zero or with positive leading coefficient, of degree at most N−2 (zero has no degree restriction). Its coefficient a of x^(N−2) belongs to {0,1}.
2. e(G)−e(D)−deg_C(y)=a.
3. The same polynomial-square test on the three complementary graphs gives a root Qbar with bit 1−a.
4. The following polynomial equality holds and also its complement version:

       p_G B_C(y) = p_C B_G(z) − Q B_G(r).

   The expression B_G(z) is the deck-derived value associated with occurrence D. This identity follows from R_C1=(R_G1)_C−R_Cr (R_G1)_r/R_rr, where R_Cr here denotes the column of R_G restricted to C (not an entry of the smaller inverse).

Label the edge by a. Any actual realization of the deck in which the chosen card is identified with C gives a perfect matching of F, and selects exactly the neighborhood bits on its matched edges. Proof: identify each vertex y of C with the vertex z of the parent, match it to the occurrence deleting z, and apply the identities above. If some occurrence is isomorphic to C, choose a bijection between isomorphism-class occurrences and the actual deleted vertices taking our selected occurrence to r; existence is ensured by multiplicity. No canonical alignment or assumption of distinguishable card types is used.

**Certificate theorem.** If, for at least one chosen card C, for each vertex y all edges incident to y that belong to some perfect matching of F have the same bit, then G is reconstructible. More generally it suffices that the neighborhoods encoded by all perfect matchings form a single orbit under Aut(C).

Proof: any graph realizing the same deck has a deletion isomorphic to C, and hence a corresponding matching and encoded neighborhood. In the first case this neighborhood is the same subset of C for every matching. In the second case an automorphism of C takes the neighborhoods to one another and extends to an isomorphism fixing the new vertex. Add one vertex with that neighborhood to reconstruct. The argument uses only a necessary test and does not assume every perfect matching corresponds to a realization.

The bit-invariance version can be checked in polynomial time after computing p_G and p_complement(G); these too are polynomial-time deck functions by the truncation argument below. To identify edges occurring in a perfect matching, take any perfect matching M, orient unmatched edges left-to-right and matched edges right-to-left. A matched edge is allowed; an unmatched edge is allowed precisely when its endpoints lie in the same strongly connected component. This follows from the decomposition of the symmetric difference of two perfect matchings into alternating cycles, and conversely flipping a directed alternating cycle. Alternatively force each edge and test for a matching on the remaining vertices. Testing all cards is polynomial in the deck input size; polynomial arithmetic is exact, with polynomial coefficient bit sizes from determinant bounds. One can omit any subset of the necessary filters, making a weaker but still sound certificate.

### Audit of polynomial-time parent reconstruction

Hagos's Theorem 3.1 is stated as uniqueness, not explicitly as a complexity theorem. Here is the effective version needed above, using his identities (1)–(3) and Lemma 2.3. Put f_H(t)=t^|H| p_H(1/t). Write W=1ᵀ(I−tA_G)⁻¹1; let W_D be the corresponding total walk series of a card. For each occurrence D=G−z write w_z=((I−tA_G)⁻¹1)_z. Then

    w_z² = (f_D/f_G)(W−W_D),       w_z(0)=1,
    W = N + t Σ_z d_G(z) w_z.

The first equation is the deletion identity above in reciprocal variables; the second comes from (I−tA)⁻¹=I+t A(I−tA)⁻¹. By p'_G=Σ_D p_D, all coefficients of f_G through degree N−1 are known. Starting from W(0)=N, iteratively compute W through degree N: w_z through degree k−1 uses only W and f_G through degree k−1 and known card data. The square root has constant 1 so the coefficient recursion divides by 2. Thus the second equation gives the coefficient of degree k in W for 1≤k≤N. Finally

    f_G = Σ_D (W−W_D) f_D / (W+t W').

For completeness, Σ_z w_z²=W+tW' because the resolvent is symmetric and differentiating W gives 1ᵀ(I−tA)⁻²1=W+tW'. Multiply the first rooted identity by f_G and sum. The denominator has nonzero constant N; its coefficients and those of the numerator through degree N are now known. Division yields the missing coefficient of f_G. Apply the same method to the complementary deck. All walk counts up to length N are bounded by N^(N+1); the intermediate formal series operations have polynomial bit complexity. This supplies a constructive polynomial-time computation using ordinary cards.

## 3. An exact global spectral-extension test

For a perfect matching of F assemble the vector q=(Q(y,D_y)) indexed by C, and the bit vector a. With M_C=xI−A_C, require

    M_C q = p_C a,
    x p_C − aᵀ q = p_G.

Require the analogous equations for complement, using qbar and 1−a. These are necessary from the adjugate equation for the column indexed by r and the Schur determinant formula.

Conversely let L be the graph obtained by adding r to C with neighborhood a. The first equation gives q=p_C M_C⁻¹a, and the second implies p_L=p_G. The Schur-inverse formula gives, for y in C,

    (R_L)_yy = p_(C−y)/p_C + q_y²/(p_C p_G)
              = p_D_y/p_G.

The second equality is exactly the defining square identity. Consequently p_(L−y)=p_D_y and p_(L−r)=p_C. Complement equations prove the same paired statement for complements. Thus these global conditions are necessary and sufficient for a matching to produce an extension with the prescribed paired generalized spectral deck and parent generalized spectrum. With local test 4, a true such extension automatically has its derived root walk values too. They need not give ordinary deck equality: one must still test actual isomorphism types for each card (or prove uniqueness using necessary conditions). They may nevertheless prune matchings that survive all isolated edge tests.

## 4. Reproducible exact example on the preceding obstruction

Use K on vertices 0,…,13 with edges
(0,4),(0,6),(0,12),(1,5),(1,7),(1,12),(2,8),(2,10),(3,9),(3,11),
(4,8),(4,11),(4,13),(5,9),(5,10),(5,13),(6,9),(6,10),(7,8),(7,11),(8,13),(9,13).
In both parents add vertex 14 as a false twin of 0 and vertex 15 as a false twin of m, where m=2 or 3. These are the paired spectral shadows from the previous note. Take C to be the card deleting vertex 1. Both choices of m give the same following independent counts:

- The degree test alone admits 112 edges, and 13 of 15 rows admit both bits.
- Adding the adjacency cofactor-square test leaves 19 edges and **zero** rows with both bits.
- The adjacency open-response check, complement square test, and complement open-response check each leave all 19 edges.
- The allowed right occurrence indices at each y, in original vertex-number order excluding 1, are singleton {y} except {0,14} at both 0 and 14, and {m,15} at both m and 15. The nonsingleton rows all have bit 0. The unique positive-bit rows are 5,7,12.

These counts were computed directly in exact integer arithmetic; all true matching edges were retained. In particular this is a reconstruction certificate for each parent separately, not merely a distinction between the two proposed candidates. The card has at least two linearly independent nonmain eigenvectors from the two false-twin pairs, so it is neither controllable nor almost controllable. We do not claim that other cards fail all previous sufficient criteria.

Reproduction pseudocode for the polynomial computations: for a matrix A of size n, start T=I, p=[1]. For k=1,…,n, record T1 as coefficient of x^(n−k) of B; put U=AT, c=−tr(U)/k, append c to p and set T=U+cI. This is Faddeev–LeVerrier and all divisions are exact. Calculate p for G, each card, and each C−y; repeat for complements. For each (y,z) use degree difference first, subtract polynomial products for Δ; remove leading zeroes. If Δ is zero, take Q=0. Otherwise degree must be even, its leading coefficient must be a positive integer square; start q0 with its positive square root and solve the successive coefficient equations 2q0 q_i=Δ_i−Σ_{j=1}^{i−1}q_j q_(i−j) until the root degree is exhausted. Multiply Q by itself and compare all coefficients exactly. A rational square root of an integer polynomial is integral (Gauss's lemma). Then test the bit and open-response identities by polynomial multiplication. The calculation used direct parent p and B from the displayed graphs for convenience; Section 1 proves these exact same data are available from the ordinary deck, rather than requiring the unknown parent's adjacency matrix.

## 5. Source and scope audit

The general conjecture remains open in the primary literature tracked in issue #1643. Related primary work checked on 2 January:
- Tutte, *All the king's horses: a guide to reconstruction* (1979), and Hagos, [EJC 7 R12 (2000)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r12), establish the requisite parent polynomial reconstruction.
- Godsil–McKay, [Spectral conditions for the reconstructibility of a graph (1981)](https://doi.org/10.1016/0095-8956(81)90046-0), supplies the rooted-walk framework.
- Wang–Wen–Guo, [arXiv:2408.02488](https://arxiv.org/abs/2408.02488), Theorems 3, 4 and 6 use generalized cospectrality and regular orthogonal matrices, with controllable and selected almost-controllable cards. The present sufficient test uses actual two-vertex deletion polynomials from a chosen card instead, with no rank hypothesis.
- Sciriha's work on adjacency inverse/adjugate and [Recovering the characteristic polynomial of a graph from entries of the adjugate matrix](https://www.um.edu.mt/library/oar/bitstream/123456789/137225/1/Recovering_the_characteristic_polynomial_of_a_graph_from_entries_of_the_adjugate_matrix%282022%29.pdf) analyzes adjugate entries and their walk coefficients; Jacobi's identity itself is classical.
- Lv–Wang–Wang–Zhang, [LAA 729 (2026), 1–23](https://doi.org/10.1016/j.laa.2025.09.020), studies hypercospectral reconstruction, particularly controllable graphs and characteristic polynomials with two irreducible factors. This checkpoint additionally uses actual cards, not only parent and card spectra.

Exact cofactor/Jacobi square and matching queries returned related spectral literature but no identical matching certificate in the material inspected. This is not an exhaustive priority determination. The identities are classical and the matching condition is elementary. The unresolved step is to classify or eliminate all decks for which every card still permits distinct neighborhood patterns, using global compatibility or richer invariants. No claim that the sufficient criterion holds universally; no claim of a new resolved conjecture. Publication to main is blocked pending a consolidated materially significant result and independent review under #2397; research only.
