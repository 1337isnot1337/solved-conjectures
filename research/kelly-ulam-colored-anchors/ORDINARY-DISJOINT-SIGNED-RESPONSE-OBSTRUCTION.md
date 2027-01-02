# Kelly–Ulam: disjoint signed response obstruction and a boundary-degree test

2027-01-02. **Research only; general Kelly–Ulam OPEN.** This is an exact limitation of the spectral and rooted-walk tests in [ORDINARY-INVOLUTION-ROOTED-WALK-TRANSFER.md](ORDINARY-INVOLUTION-ROOTED-WALK-TRANSFER.md), together with a further ordinary-deck test. The infinite family below has *different ordinary decks*, so is not a counterexample to Kelly–Ulam (nor a counterexample to reconstructibility of the characteristic polynomial from its polynomial deck). Self-audited; no independent review, no Lean verification, priority unverified.

## Statement

Use a prime skeleton K whose full automorphism orbits have size at most two. Let B be the signed antisymmetric restriction of A_K to the difference basis f_k=(e_{k+}−e_{k-})/sqrt(2), as defined in the preceding notes. Write S(x)=(xI−B)^(-1) over the rational functions. Suppose distinct pair orbits i,j belong to the same connected signed component, but the two signed resolvent columns have disjoint coordinate supports:
 
P_i={k:S_ki not identically 0}, P_j={k:S_kj not identically 0}, P_i intersect P_j is empty.

Let G be the ordinary inflation doubling representatives u=i+,v=j+ with fixed internal edge indicators l,m, and G' the alternative doubling u and v'=j− with the same indicators.

1. G and G' are nonisomorphic yet have the same adjacency and complement characteristic polynomials. There is a *single bijection of parent vertices* matching both adjacency and complement characteristic polynomials of every paired vertex-deleted card. Under the same bijection, every rooted open and rooted closed walk sequence agrees in each of the two graph/complement comparisons. Thus the orbit-resolved spectral and walk tests alone cannot decide this obstruction.
2. After pairing the graphs by this bijection, the only differing edges are matching blocks between unmarked pairs on opposite sides of the signed support cut P_j. The parent's degree vector agrees under the pairing. At any identified singleton-deletion pair k with response in P_i or P_j, ordinary-deck equality further imposes the signed boundary neighborhood-degree identity in Section D. It need not hold merely because the paired polynomial decks agree.
3. There is an explicit infinite family of connected nonisomorphic such pairs, obtained from a prime 14-vertex skeleton by arbitrarily extending a fixed singleton along a pendant path and doubling two specified sites. Their paired generalized polynomial decks and rooted walk profiles agree as above, but the reconstructible neighborhood-degree multiset distinguishes the ordinary decks at every order.

This is a structural limitation, not a claim that general spectral non-reconstruction is new.

## Prior art and attribution

Schwenk, *Spectral reconstruction problems* (1979), https://doi.org/10.1111/j.1749-6632.1979.tb17779.x, describes classical cospectral examples for vertex spectral reconstruction, including regular cospectral graphs with failures of the spectral vertex-deletion information. Godsil–McKay, https://doi.org/10.1016/0095-8956(81)90046-0, gives root walk reconstruction and sufficient spectral conditions. Their standard switching construction (https://users.cecs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf) is a precedent for regular orthogonal similarities and cospectral graphs. Lv–Wang–Wang–Zhang, https://doi.org/10.1016/j.laa.2025.09.020 (2026), study hyper-cospectral mates, including complement equivalence for a specified noncontrollable class and non-SRC examples. Sciriha–Stanić, https://doi.org/10.1016/j.disc.2023.113349, distinguish the polynomial reconstruction problem (recovering the polynomial itself) from reconstructing the graph. The present example has equal parent polynomials and is not a counterexample to that problem. BGW modular composition https://arxiv.org/pdf/1112.1509 provides the canonical prime skeleton interpretation. The reconstructible neighborhood degree census is classical Nash-Williams (1978), cited in Arvind–Köbler–Verbitsky https://arxiv.org/pdf/2406.09351 Lemma 4. These known counterexample and switching constructions mean no priority assertion for the general phenomenon is appropriate; the exact signed-support criterion and special prime-inflation construction below are only directly derived and not exhaustively checked against the literature.

## A. Matching skeleton resolvent data

Let A=A_K, R=(xI−A)^(-1). The all-pairs simultaneous flip is an automorphism of K, so diagonal entries of R agree for two representatives of an orbit, and for any fixed vertex its R entries to an orbit agree. Between two pair orbits the cross block of R has form [[a,b],[b,a]], and a−b=S_kl. In particular i in P_i and j in P_j (diagonal leading term 1/x), so S_ij=0 and R_uv=R_uv'. 

Define π on skeleton vertices to swap both vertices within each pair indexed by P_j, fixing all other skeleton sites. It fixes u and sends v to v'. This is not in general a K automorphism, but for every skeleton site w the following holds:
 
R_ww=R_{π(w),π(w)}, R_wu=R_{π(w),u}, R_wv=R_{π(w),v'}.

Indeed if w is in an orbit k of P_j, S_ki=0 by disjoint support, so swapping w leaves its R entry to u the same. Swapping w and v simultaneously preserves their entry by the global flip. If w is not in P_j, it remains fixed and S_kj=0; its R entry to v equals its entry to v'. Fixed vertices are handled by the global flip. This includes the marked sites themselves and their unmarked partners. The plus orbit-sum components need no further condition.

## B. Full paired polynomial decks

For G, write D for the diagonal matrix with entry sqrt(2) at the doubled sites, 1 otherwise, and L diagonal with entries l,m at those sites, 0 otherwise. Its adjacency matrix decomposes orthogonally into the fibre-constant quotient Q=DAD+L on normalized fibre indicators and two one-dimensional within-fibre difference spaces of eigenvalues −l,−m. This gives (as in the first involution note)

p_G=(x+l)(x+m)[4p_K−2(x+l)p_{K-u}−2(x+m)p_{K-v}+(x+l)(x+m)p_{K-u-v}].

The same holds for G'. Jacobi's principal-minor formula p_{K-u-v}/p_K=R_uu R_vv−R_uv², together with A, gives p_{K-u-v}=p_{K-u-v'}. Also p_{K-v}=p_{K-v'} by automorphism, so p_G=p_G'.

For the characteristic polynomials of the deleted cards, compute the full resolvent diagonal, not merely the parent polynomial. Factoring D on both sides gives

(xI−Q)^(-1)=D^(-1)(R^(-1)−U T U^T)^(-1)D^(-1),

where U is the rectangular matrix of coordinate columns e_u,e_v, T=diag((x+l)/2,(x+m)/2). By the Woodbury identity,

(R^(-1)−UTU^T)^(-1) = R+ R U M U^T R,
M=(T^(-1)−U^T R U)^(-1).

All expressions exist over rational functions: T invertible, the quotient resolvent invertible, and T^(-1)−U^T R U has leading diagonal 1/x times I with off-diagonal O(x^-2). The matrix M is exactly the same for the two candidates when the second marked site is replaced by v', by A. For a skeleton site w put q_w=2 at a doubled site, 1 otherwise. The quotient diagonal is

[(xI−Q)^(-1)]_ww = (1/q_w) [R_ww + (R_wu,R_wv) M (R_uw,R_vw)^T].

The bijection π maps fibre sizes and internal edge indicators to those of G', and A gives equality of this quotient diagonal at w and π(w).

For the actual parent vertex a inside fibre w of size q_w, the normalized fibre indicator contributes (1/q_w) times the quotient diagonal. If doubled, its within-fibre difference vector contributes 1/(2(x+l_w)), where l_w is its fixed internal edge indicator; if not doubled there is no such term. Thus the diagonal of the actual parent resolvent is equal for paired vertices. Explicitly this comparison includes both members of each doubled fibre. Cramer's rule gives
p_{G-a}=p_G [(xI−A_G)^(-1)]_aa,
so the parent equality and diagonal matching give equality of each paired deleted-card polynomial.

For completeness, the identical pairing works for the complemented parents. Complementing switches l,m to 1−l,1−m, keeps the automorphism orbits the same, and restricts on the difference span to B_bar=−I−B (since J annihilates the difference vectors). Its signed resolvent is −S(−x−1); hence both column supports and the choice π are unchanged. Sections A and B repeat verbatim for the complement, with the complemented labels. We therefore match both spectra of each actual deleted card and its complement under one single vertex bijection.

Moreover the paired idiosyncratic/generalized adjacency polynomial data det(xI+yA+zJ), for arbitrary scalar variables y,z, agree, on both parents and respective cards: the matrix determinant lemma expresses a rank-one J perturbation in terms of the characteristic polynomial and the all-ones resolvent sum, and the latter follows from the complement characteristic polynomial. Scaling in y gives the general statement as a polynomial identity (first for y nonzero, then identically).

## C. All rooted open and closed walk responses

The equality of every resolvent diagonal at paired vertices is equivalent to equality of all rooted closed-walk counts by Laurent expansion. For open walks apply the Godsil–McKay identity from the preceding note: if R_H=(xI−A_H)^(-1), c_H=1^T R_H 1, and b_H=R_H1, then
(b_H)_a²=(R_H)_aa(c_H−c_{H-a}).
Each right-hand term is equal under the pairing by B and the complement determinant identity. The unique rational square root with leading term 1/x gives equal b_H values and hence all rooted open-walk counts, including for complements. Alternatively the earlier fibre response formula directly gives equal open responses under π, precisely because the column supports are disjoint.

If K is prime and i,j in one connected signed component, proper inflations G,G' cannot be isomorphic: the unique modular prime skeleton and its assigned fibers are preserved by every isomorphism, each orbit is preserved, and every skeleton automorphism must flip all paired orbits of that signed component together. Changing the position of the marked pair j without changing i is not such a flip. This completes 1.

## D. A further boundary-degree test

Relabel G' using the pairing φ induced by π so that the doubled sites correspond to u,v in both graphs. The only edges that differ are those arising from nonconstant matching blocks between paired skeleton orbits k,t on opposite sides of P_j. Constant blocks are unchanged by either flip. No differing block is incident to either marked orbit: if B_tj≠0 then S_tj has a nonzero Laurent coefficient, so t belongs to P_j; if B_ti≠0 then t is in P_i disjoint from P_j. Fixed vertices have equal adjacency to both members of each pair, so their incidences also remain unchanged. All affected fibers therefore consist of singleton vertices. The degree vector d_G is identical under φ by the rooted open-walk equality (length one).

For unmarked paired orbit k, put Z_k(z)=z^{d_G(k+)}−z^{d_G(k−)}. Let Boundary(k) denote the paired indices t on the other side of P_j from k. For the vertex k+, the exact difference (relabeled G' minus G) of neighbor-degree generating polynomials is

− Σ_{t in Boundary(k)} B_kt Z_t(z).

This is because if B_kt=+1 the matching changes the neighbor t+ to t−, and if B_kt=−1 the reverse occurs. B_kt=0 gives no change. The root k− has the opposite difference. In particular, if k's pair is a recognizable singleton cohort in the sense of the previous note and k belongs to P_i union P_j (unmarked), its root open-walk functions are distinct: their difference is one nonzero signed response factor times its nonzero marked-root response. Ordinary deck equality must consequently match the two cohort cards by exactly φ, rather than their alternative pairing. The neighbor-degree histogram for each such deleted vertex is reconstructible from its card and the parent's degree sequence (Nash-Williams). Thus the displayed boundary polynomial is then forced to be identically zero. The same necessity holds when the root open-walk function is uniquely identifiable among all parent vertices. Without those identification assumptions, the whole joint multiset of open-walk functions and neighbor-degree profiles remains a valid test, but individual profiles cannot be arbitrarily aligned.

For t outside the marked two orbits the degree difference between its two members in G is B_ti+B_tj. Disjoint support ensures at most one summand nonzero. For instance if k belongs to P_j and t belongs to its boundary, B_tj=0, so adjacency to v is either both or neither, denote common value a_tj. If B_ti nonzero then the matching adds exactly one extra neighbor at one of the two members, yielding
Z_t(z)=(z−1) B_ti z^{d_K(t)+a_tj}.
If B_ti=0, Z_t=0. Thus at such a recognized k the ordinary deck would require
Σ_{t outside P_j} B_kt B_ti z^{d_K(t)+a_tj}=0.
This refines the cancellation condition by neighbor degree and constant-block shift. It can prevent signed boundary cancellation even when all rooted open and closed walks and all paired spectral cards agree. Reverse the two roles for a k on the other side in P_i. No sufficiency of simultaneous vanishing is asserted.

## E. An infinite family with different ordinary decks

The following base skeleton has 14 vertices 0,...,13, with pair orbits indexed in order (0,1),(2,3),(4,5),(6,7),(8,9),(10,11), and fixed vertices 12,13. Edges are:

0-4, 0-6, 0-12, 1-5, 1-7, 1-12,
2-8, 2-10, 3-9, 3-11,
4-8, 4-11, 4-13, 5-9, 5-10, 5-13,
6-9, 6-10, 7-8, 7-11, 8-13, 9-13.

Its signed block on pair indices i,j,a,b,c,d in that order consists of + edges i-a,i-b,j-c,j-d, signed cross block [[+1,−1],[−1,+1]] between (a,b) and (c,d), and no other blocks or diagonal entries. The signed support is connected. In the pair index space, B e_i=e_a+e_b and B(e_a+e_b)=2e_i; B e_j=e_c+e_d and B(e_c+e_d)=2e_j. The two cyclic spaces therefore have disjoint coordinate supports {i,a,b} and {j,c,d}. Hence the same is true of the corresponding resolvent columns, by the Laurent series expansion (or solving the two-dimensional invariant restriction). The marks are vertices 0 and 2 versus 0 and 3.

To check the original orbit sizes, skeleton degrees in label order are (3,3,2,2,4,4,3,3,4,4,3,3,2,4). The degree-four profiles (4,5),(8,9),13 are distinguished by neighbor-degree multisets {3,3,4,4},{2,3,4,4},{4,4,4,4}. Degree-two profiles (2,3),12 are distinguished by {3,4} vs {3,3}. The remaining degree-three classes (0,1),(10,11) both have neighbor degrees {2,3,4}, but only the first is adjacent to the distinguished 12. Degree-three (6,7) instead has profile {3,3,4}. Thus automorphisms preserve all listed pairs and fix 12,13. Nonconstant blocks in one connected signed component force all flips together, so the global flip and identity are the entire group.

The base skeleton is prime by the exact pair-closure certificate: for every unordered starting pair, repeatedly append all outsiders having mixed adjacency to the current subset. Direct execution for this listed graph gives 91/91 closures of size 14, each within at most four nonempty rounds. Any proper nontrivial module must contain a starting pair and its closure, so none exists. Pseudocode:
```
for each unordered pair {i,j}:
    S = {i,j}
    repeat:
        T = { x not in S : {A[x,y] : y in S} == {0,1} }
        if T empty: break
        S = S union T
    assert size(S)==14
```
This finite check certifies the example's structural hypothesis; the general implication A–D is algebraic, not computational.

Double vertices 0 and 2 (or 0 and 3) by independent pairs. The two 16-vertex parents satisfy 1. As an additional exact direct check, computed integer open and closed walk counts for each vertex and each length 0 through 16, using the ordinary adjacency matrix and its complement, and paired vertices by swapping pairs at indices j,c,d, fixing others, and matching the added copy to its counterpart. All 544 scalar checks per graph/complement comparison agree. This is redundant corroboration, not the general proof.

Nevertheless the neighbor-degree profile (own degree 3, neighbor-degree multiset {3,3,5}) occurs once for the parent doubled at (0,2) and zero times for (0,3). This was directly checked from the edge list. For the first, the sole contributing vertex is 7. Thus the ordinary decks differ because the entire neighbor-degree histogram is reconstructible. The distinction is not a statement of hypomorphism or a counterexample to Kelly–Ulam.

To obtain arbitrarily large orders, attach a pendant path of any length L>=0 at the fixed vertex 12 of K before inflating. The following elementary lemma proves that every resulting skeleton is prime. Adding a leaf p to a prime graph H of order at least four preserves primality if its neighbor t has no existing leaf neighbor. A proper nontrivial module in the enlarged graph either omits p, in which case it is a module of H and cannot be all of H (p sees only t), or contains p, in which case its intersection with H is a module of H. The only possible proper nontrivial case is {p,w}; if w=t then t would be isolated, and otherwise w would be a leaf of H attached to t. Neither is allowed. The initial K has minimum degree two; each later append attaches to the unique terminal leaf, which has no leaf neighbor, so induction applies. The added terminal leaf is unique (and previously the base has none); any automorphism fixes it and restricts to an automorphism after deleting it. The original global flip extends by fixing all added vertices, since 12 is fixed. Hence the listed pair orbits remain exact, all new vertices are fixed, and B remains identical. All generalized paired polynomial and rooted-walk equalities therefore persist for every L.

The differing neighborhood-degree count persists for the two independent-pair parents. Attaching the path at 12 changes only parent degrees at 12 and new vertices, and neighbor-degree profiles of original neighbors 0,1 and added copy of 0. None of those affected old degree-three vertices acquires the target {3,3,5}: for L>=1 the profiles at 0 and its copy become {4,4,5}, and at 1 become {3,4,4}; vertex 12 itself now has degree four. New vertices have degree at most two. All other original profiles remain unchanged. Thus exactly one versus zero at every L. This is an all-order infinite family, with a finite base certificate but no computational assumption for subsequent extensions. The construction only addresses limitations of the spectral method, not general reconstruction novelty.

## Audit and scope

The root pairing is defined from rational-function supports that are invariant under complement, not independently optimized matchings of different polynomial decks. The quotient scaling includes both normalized-indicator and within-fibre contributions at doubled vertices. The parent and paired card characteristic polynomials are shown equal, so no assumption about unresolved polynomial-deck integration is involved. Prime modular uniqueness, not equality of helper labels, proves nonisomorphism. The ordinary decks are distinguished by a classical invariant, so no general counterexample is claimed. The boundary test assumes card-root identification before comparing individual neighbor profiles. Remaining cases need ordinary-deck information beyond these spectra and local profiles; disjoint response support alone does not say the ordinary decks coincide. General Kelly–Ulam OPEN; this belongs on research under #2397 pending consolidated review.
