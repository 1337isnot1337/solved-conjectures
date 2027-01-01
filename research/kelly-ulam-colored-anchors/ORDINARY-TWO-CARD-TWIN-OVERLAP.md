# Two-card twin-overlap inversion and a paired spectral obstruction

1 January 2027, 21:21 UTC cycle. Research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). **Exact reduction of each rooted two-card branch to linear integer overlap constraints, and an infinite obstruction to replacing the rest of the ordinary deck by even its paired adjacency/complement polynomial and degree inventories.** The general ordinary reconstruction conjecture is not solved. No independent review, Lean verification or claim of priority.

## 1. Two actual cards and the correct group action

Let C=G−v be an actual card of an n≥3 simple graph. Give C arbitrary coordinates and select an actual surviving vertex j. Let D=C−j, with known adjacency M, and let a be j's known neighbor vector on D. The missing vertex v has unknown neighbor vector c' on D and unknown bit e at j.

For a candidate surviving deletion occurrence A_j from the deck (different occurrence from the chosen C), use its characteristic polynomial p_j, the full known p=det(zI−A_G), and p_C to apply the ordinary [square matching](ORDINARY-CARD-SQUARE-MATCHING.md) test at row j. If retained, it determines a unique rational response f_j and bit e=[z^−1]f_j. Write R=(zI−M)^−1, and let H_j^C be the j diagonal of the resolvent of C (known and nonzero). The block inverse in C gives the exact scalar cross transfer
```text
W = aᵀ R c' = f_j/H_j^C − e.                        (1)
```
Thus W and e are determined before aligning the two cards. For any deck mate the tests are necessary. If using paired open/closed signatures, also impose the previous open-response filter.

Enumerate possible vertices w of the candidate other actual card A_j such that A_j−w is isomorphic to D and deg_{A_j}(w)=deg_G(v)−e. All data are intrinsic to ordinary cards. Choose one isomorphism of A_j−w with D and transport its known w-neighbor marking to a vector c. The possible c' are exactly the orbit of c under Γ=Aut(D). A different chosen isomorphism changes only the orbit representative. The local extension of C fixing j and v is classified up to automorphisms of C fixing j by
```text
Stab_Γ(a) \ Γ / Stab_Γ(c).
```
Indeed the orbit of c is Γ/Stab(c); two members are equivalent exactly by an element preserving a, which extends to C and fixes j. This is an elementary double-coset description, not a novelty claim. Equation (1) and the other spectral filters then constrain these classes. In particular, taking arbitrary independently permuted classes of marked neighbors without accounting for the common automorphism action is not valid.

## 2. Intrinsic twin cells of the actual double card

Use the maximal twin classes B_r of D (vertices whose transposition preserves D), with sizes m_r. These are literal classes of the actual double card, not supplied full-graph labels. Each class is a clique or independent set; different classes join completely or not at all. The classes are preserved as a partition by every automorphism, and each independent permutation within a class is an automorphism. For singleton cells set the internal contrast eigenvalue δ_r=0 by convention; otherwise δ_r=−1 for clique cells and 0 for independent cells.

Let A_r=Σ_{x∈B_r}a_x. For each possible image of the count vector (Σ_{x∈B_r}c_x)_r under the automorphism group of the typed, size-labelled twin quotient, let C_r denote the resulting count vector. The quotient permutations lift to actual automorphisms of D, since their cells have matching sizes, internal types and complete/empty joins. There is no need to enumerate permutations of vertices inside a cell. For fixed such count vector the only remaining parameters of the two-root extension, up to permutations inside cells preserving a, are
```text
h_r = |{x∈B_r:a_x=c'_x=1}|,
max(0,A_r+C_r−m_r) ≤ h_r ≤ min(A_r,C_r), h_r integral. (2)
```
Every such h is realized: pick h_r of the A_r marked points and C_r−h_r of the unmarked points in each cell. Two choices with equal h are related by independent permutations of marked and unmarked points within each cell, preserving C and fixing j. Since the count vector C came from a permitted quotient permutation, the constructed c' is in Γc. Thus it gives the two specified rooted cards, not just matching spectra. Additional quotient automorphisms preserving a can identify further solutions, so the number of h solutions is an upper bound on the number of isomorphism types, not necessarily equal.

This representation does not require a global bound on the number of cells, cell sizes, adjacency rank, or the size of Γ. The action on the weighted quotient must still be computed or represented exactly.

## 3. Full scalar and local spectral data become linear in the overlap counts

Let Z be the indicator matrix of the cells, N=diag(m_r), Q=N^−1 Zᵀ M Z the row-sum quotient, K=(zI−Q)^−1. Write A=(A_r)_r and C_*= (C_r)_r, and let R_D denote R. The constant-cell subspace and the individual zero-sum cell subspaces are invariant. Consequently
```text
R = Z K N^−1 Zᵀ + Σ_r (z−δ_r)^−1 (I_{B_r}−1_{B_r}1_{B_r}ᵀ/m_r).
```
Here the contrast projectors are supported on the indicated cells. This is an exact rational matrix identity, without square root normalization. In particular
```text
W = Aᵀ K N^−1 C_* + Σ_r (h_r−A_r C_r/m_r)/(z−δ_r).  (3)
```
The self transfers aᵀRa and c'ᵀRc' are known from the cell counts by the same formula with A_r=C_r=h_r replaced by the appropriate one-vector count (its own overlap equals its count). Thus (3) is just an exact rational linear equation on h. It imposes at most two independent sum conditions after checking the known quotient part: the contrast poles are 0 and −1. Singleton contrast contributions are zero automatically by (2).

The two-root Schur matrix, in root order j,v, is
```text
S = [[z−aᵀRa, −e−W], [−e−W, z−c'ᵀRc']].
```
All entries are now known functions. Check det(zI−M) det S=p, and let H=S^−1. Reject branches with inconsistent root responses; the two deletion characteristic polynomials are already fixed by the two rooted cards. For paired open/closed data also check the two root open-responses: with y=R1=ZK1,
```text
g = [1+aᵀy, 1+c'ᵀy]ᵀ, root open responses = H g.
```
Both g entries are fixed by the cell counts.

For a vertex x in B_r of status (u,s)=(a_x,c'_x) in {0,1}² set
```text
t_a = (K N^−1 A)_r + (u−A_r/m_r)/(z−δ_r)
t_c = (K N^−1 C_*)_r + (s−C_r/m_r)/(z−δ_r)
d_r = K_rr/m_r + (1−1/m_r)/(z−δ_r)
t = [t_a,t_c]ᵀ
F_{r,u,s} = (p(d_r+tᵀ H t),  y_x+tᵀ H g).
```
The first component is the original deleted characteristic polynomial, by the full surviving diagonal cofactor; the second is the original full open-walk response. This follows by block inversion of the complete two-root extension. Crucially, **for fixed branch and W, the four possible labels F_{r,u,s} can all be computed without knowing h_r**. The quotient contribution knows only the cell counts, the contrast contribution knows only the local status, and the common H is known from (1). Including an impossible status causes no problem: its count is forced to zero by (2). If only polynomial data are being used, discard the second component throughout.

Let c_F be the observed multiset count of type F after removing exactly the two selected deletion occurrences. Allow the type index set to include any calculated label absent from the inventory, with count zero. Then the inventory imposes the following integer linear equations, one per distinct F:
```text
Σ_r [
 h_r 1{F_{r,1,1}=F}
 +(A_r−h_r)1{F_{r,1,0}=F}
 +(C_r−h_r)1{F_{r,0,1}=F}
 +(m_r−A_r−C_r+h_r)1{F_{r,0,0}=F}
] = c_F.                                               (4)
```
In particular the column for h_r is +e_{F11}+e_{F00}−e_{F10}−e_{F01}, with coincidences counted algebraically.

**Exact branch theorem.** For a fixed retained rooted two-card branch and fixed quotient count image, the integer solutions of (2)–(4), subject to the root and full determinant checks above, are exactly the possible overlap vectors for binary extensions having the two rooted ordinary cards and the stated full spectral inventory. Each solution gives at most one isomorphism type with the present cell names. Every ordinary-deck mate appears among the resulting branches and solutions. Proof of necessity is the calculation. For sufficiency realize h as in (2); it has the two actual rooted cards, (3) ensures the prescribed W and S, determinant check ensures p, and (4) gives exactly the required surviving fingerprint multiset via the cofactor calculation. Root checks restore their two occurrences. Conversely all these conditions hold for an actual extension. No assertion that these two cards and the spectral inventory imply the other ordinary cards.

If the column matrix (4) stacked with contrast sum equations (3) has full column rank on the unresolved h variables after substituting fixed bounds, there is at most one solution in that branch; endpoint capacity conditions can force uniqueness even without full rank. More generally use exact bounded integer linear feasibility, not a claim that its linear relaxation is integral. If all branches leave only one graph isomorphism type, G is reconstructible. If there are more, one must still compare their *actual full ordinary decks*. This is an exact reduction from all binary subset alignments inside arbitrarily large twin cells to one bounded integer variable per cell. It complements the earlier [actual-card coupling](ORDINARY-CARD-RECIPROCAL-AND-TREEWIDTH-COUPLING.md), which used individual bijections and did not eliminate their within-cell factorial cost.

## 4. Direct illustration: the closed polynomial inventory can improve the scalar transfer and degrees

Take D as the independent two-fold blowup of P5 (five distinct cells of size two), attach adjacent roots j,v with one marked neighbor per cell each, and make the two marks coincide in exactly one cell. Write h=e_r for the chosen overlap cell index. All five choices give both the same rooted cards and the exact same p and root polynomials, by (3), since δ_r=0 and Σ h_r=1. The choices r=2,3,4 also have identical degree multisets: the overlap occurs at an interior cell of quotient degree two. The complete deleted-polynomial inventory, however, distinguishes the center r=3 from the two near-end positions r=2,4.

Exact integer characteristic-polynomial checks for the order-12 example, ascending coefficient arrays:
```text
p=[0,0,0,0,256,-128,-400,104,176,-18,-27,0,1]
p_j=p_v=[0,0,0,0,0,-128,32,100,-8,-21,0,1]
p_{overlap,2}=[0,0,0,32,24,-176,16,108,-8,-21,0,1]
p_{overlap,3}=[0,0,0,128,-32,-256,40,124,-8,-21,0,1]
```
The overlap has degree six, uniquely among the surviving D vertices (remove the two known root occurrences first). The degree sequences for r=2 and r=3 in sorted order coincide exactly:
```text
3,3,3,3,4,5,5,5,5,6,6,6
```
The five polynomial-deck equivalence classes are {1,5}, {2,4}, {3}; this was checked with exact integer characteristic polynomials for all per-vertex deletions via Faddeev–LeVerrier. Thus in the fixed two-root branch with known marks, overlap at the center survives alone. The example is not a finite-size conjecture claim.

The separation has an all-size proof for independent t-fold blowup of P5, t≥2, with the same one-neighbor-per-cell and one overlap construction. Among D vertices the interior overlapped point is uniquely highest degree, 2t+2. The two interior positions have equal quotient degree and identical scalar transfer; their D diagonal closed walk length four differs by t³ because (P5^4)_{33}=6 and (P5^4)_{22}=5. At an overlapped point the two root response functions coincide, with Laurent coefficients at z^−1, z^−2 equal to 1,2 respectively and the z^−3 coefficient differing by t between center and near-end (the adjacent quotient degree sums are 4 and 3). Since H=z^−1 I+O(z^−2) is the same for both, the correction tᵀHt to the full diagonal differs at order z^−5 by 4t (two responses, each square difference 2t). Hence the full rooted closed walk length four differs by t³+4t>0. This separates the polynomial inventories at all these orders, even with the entire degree sequence, both rooted cards, full adjacency and complement polynomials held equal (the full total open response depends only on S and g).

## 5. Infinite obstruction: even paired adjacency/complement polynomial decks and two distinct ordinary cards can be insufficient

Here is a family where the preceding linear constraints genuinely cannot distinguish the overlaps. Let the base graph L be d-regular on N_0 vertices and walk-regular, meaning every power of its adjacency has constant diagonal. It may be disconnected. Form D as the independent t-fold blowup of L. Choose positive integers k,l with k+l≤t. Add adjacent roots j,v. In each of the N_0 cells attach j to k points and v to l points, choosing both markings disjoint except in one designated cell r, where their intersection consists of exactly one point. Denote the parent G_r. The two rooted vertex-deleted cards are independent of r: after deleting either root the unchanged twin cells see just a uniform count of the one remaining marking, and internal permutations give a rooted isomorphism.

**Claim.** All parents G_r have identical full adjacency and complement characteristic polynomials, identical multiplicity-paired adjacency and complement deletion polynomial inventories and identical corresponding deleted-card degree multisets. This does not imply identical ordinary decks.

Proof: use (3) with Q=tL, all δ_r=0, A_r=k, C_r=l, Σ h=1. Since L is regular, K1=(z−td)^−1 1. The scalar cross transfer is N_0 kl/[t(z−td)]+(1−N_0 kl/t)/z. The two self transfers are respectively N_0 k²/[t(z−td)]+N_0(k−k²/t)/z and the corresponding l expression. Thus S and g, both root responses, p and the full total response
```text
S_G = 1ᵀ R1 + gᵀ H g
```
are independent of r. On a D vertex the mean responses to a,c and y are independent of its cell; the contrast corrections depend only on its own status (u,s). Walk-regularity of L implies K_rr independent of r as well. Therefore F_{r,u,s} is independent of r for each status. Their counts are fixed: 11 occurs once, 10 occurs N_0 k−1 times, 01 occurs N_0 l−1 times, 00 occurs N_0(t−k−l)+1 times. This proves the full paired open/closed inventory equality. For any omitted vertex x, writing H_x=(zI−A_G)^−1_xx and r_x its open response, block inverse gives total response of G−x as S_G−r_x²/H_x. The rank-one determinant lemma gives the complement polynomial of any graph B of order m as (-1)^m p_B(-z−1)(1+S_B(-z−1)), where S_B is its total response. This proves full complement and matched deletion complement polynomial equality, not merely independent multiset equality.

For degree inventories, D vertices have full degree td+u+s; roots have degrees N_0 k+1 and N_0 l+1. When a D vertex x in cell q is deleted, the decremented degrees of its D neighbors depend only on whether the designated overlap cell r is adjacent to q in L, because each neighboring nonoverlap cell has the same four status counts and the one overlap cell has its known alternate status counts. The two root degrees decrement according to (u,s). The removed vertex's full degree is also determined by (u,s). The joint distribution of ((u,s), 1{q~r}) is independent of r: exactly d neighboring cells are nonoverlap, exactly N_0−d−1 other nonoverlap cells are not adjacent to r, and the overlap cell itself is not adjacent to r. Hence the card degree multisets match jointly with the paired spectra, whose labels depend only on (u,s) for core deletions. The two root-deletion cards themselves are already fixed. ∎

### Explicit nonisomorphic connected parents of every order 32t+2, t≥12

Take L to be the disjoint union of the 4×4 rook graph Rook and the Shrikhande graph Sh. Both are connected (16,6,2,2) strongly regular graphs. For self-contained verification: the rook graph has rows and columns as cliques and each pair of distinct vertices has exactly two common neighbors. Sh is the Cayley graph on Z4² with difference set ±(1,0), ±(0,1), ±(1,1). The counts of elements common to this set and its translate, at shifts (i,j), i,j=0,1,2,3, are
```text
6 2 2 2
2 2 2 2
2 2 2 2
2 2 2 2
```
verified directly from these six differences. Its neighborhood of zero induces the six-cycle (1,0),(1,1),(0,1),(3,0),(3,3),(0,3),(1,0), again direct difference check. Thus Sh contains no K4, whereas Rook has K4. Both adjacency matrices satisfy L_i²=4I+2J and L_i J=6J. Every power belongs to the span of I,L_i,J with the same coefficients in either component, so all diagonal walk counts match across the disjoint union. In particular L is 6-regular and walk-regular.

Set k=1,l=2 and t≥12. In one parent G_R the unique overlap lies in a Rook cell, and in G_S it lies in a Sh cell. Both parents are connected (each root reaches every cell). Their two roots are recognizable even without labels: degrees 33 and 65, while all D vertices have degree at least 6t≥72. The overlap vertex is their unique common neighbor. Any graph isomorphism preserves the two roots, thus their common neighbor, and induces an isomorphism of D. The component containing the common neighbor has a K4 for G_R and no K4 for G_S (independent blowup preserves clique existence). Therefore the parents are nonisomorphic. They share **two nonisomorphic actual ordinary cards**, one deleting each root: the card edge counts differ because root degrees are 33 and 65.

Their full ordinary decks are *different*, as they must be for this construction not to be a counterexample. In any core-deletion card both roots still have degree at most 65 and all remaining core vertices have degree at least 6t−1>65. Thus these cards are identified intrinsically as exactly those with two low-degree vertices; root-deletion cards have just one. In every core-deletion card other than deletion of the overlap itself, the two roots still have one common neighbor. Remove the roots and look at its component. Every Rook blowup retains a K4 after one vertex deletion (each blown cell still nonempty); every Sh blowup lacks K4. Consequently there are 32t−1 core-deletion cards with a common neighbor in a K4-containing component for G_R, and zero for G_S. This explicitly separates the ordinary decks. No claim of a counterexample to Kelly–Ulam is made.

The result is an unconditional family at unbounded orders, not a numerical instance: it disproves the auxiliary hope that two actual cards (even distinct) and full paired adjacency/complement spectral and per-card degree inventories always suffice. It establishes a concrete obstruction to the preceding spectral-only candidate algorithms.

## 6. Prior art and self-audit

The ingredients of twin quotient spectra, Schur complements, orbit classification and determinant reconstruction are classical; see [Dalfó–Fiol, arXiv:1901.08048](https://arxiv.org/abs/1901.08048) for regular-partition local spectra, [Shrikhande, 1959, DOI 10.1214/AOMS/1177706207](https://doi.org/10.1214/AOMS/1177706207) for the association-scheme example, and the explicit elementary check above. [Reconstruction number of generalized join of graphs](https://www.sciencedirect.com/science/article/pii/S0012365X25004893) concerns lexicographic sums and few-card reconstruction, not a priority basis for the present two-root overlap calculation. [Lv–Wang–Wang–Zhang, LAA 2026, DOI 10.1016/j.laa.2025.09.020](https://doi.org/10.1016/j.laa.2025.09.020) studies hyper-cospectral mates, credits prior counterexamples, and proves complement statements for special two-factor families. Hyper-cospectral nonisomorphic graphs themselves are known; the claim here is the more specific combination with two *distinct actual cards*, corresponding degree inventories and explicit ordinary-deck separation. [Sciriha–Borg, 2024](https://doi.org/10.1016/j.laa.2023.08.009) one-card spectral invariants remains close work with inaccessible full text. Bounded direct checks did not establish priority for these combinations. Current [FormalConjectures](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Wikipedia/ReconstructionConjecture/) and Rutz aiXiv 2612.12018 still distinguish the universal open statement and the restricted distinct-walk claim.

Audit: all alignments use two actual cards and one isomorphism followed by the full automorphism group of the actual double card; no assumed full labeling. Cell counts and relative overlaps are integral and feasible by (2); unknown root adjacency comes from the cofactor-square candidate, not from an unlabelled pair of cards alone. Contrast poles include singleton cancellation. Both actual root cards and all paired polynomials are checked, but the rest of the ordinary deck is stronger. For the obstruction the original graph is connected, low-degree roots remain recognizable in core deletions, and the two shared cards are genuinely different isomorphism types. The explicit separating statistic uses only ordinary cards, not externally marked roots. No independent review or Lean; research only.
