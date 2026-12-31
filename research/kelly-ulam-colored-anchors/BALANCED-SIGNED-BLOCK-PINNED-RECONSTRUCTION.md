# Ordinary reconstruction with a balanced signed block and arbitrary support

31 December 2026. Partial research for Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This combines the [non-equitable class-balanced reduction](RANK-TWO-PAIR-TRANSPOSE-AND-PINNED-PATHS.md) and [simultaneous marked pinned paths](PINNED-PATH-SUPPORT-PEELING.md), using the first observable obstruction to separate cycle signs from pin signs. The matching/sign support may be **arbitrary**, not chordal, sparse, or a forest. There is no walk-corank, order or discrepancy-rank bound. The conjecture itself remains open. Credit to [Rutz's 28 Dec primary TeX](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex) for the Section 2 ordinary weighted homomorphism lemma, and classical signed-balance theory cited in the previous file.

## 1. Statement

Let A,B be ordinary graph deck mates with common full response x, whose classes all have size one or two. Assume their adjacency difference annihilates the class-constant subspace S. (For an actually aligned rank-two discrepancy this can always be arranged by the previously proved literal pair-transposition reduction, but the theorem does not require rank two.) Work in the orthonormal class/signed-pair basis:

    A=[[C,M],[M^T,F]],  B=[[C,M],[M^T,F']].

The shared off-diagonal support H of F,F' is a simple graph on the m paired classes. Edge magnitudes agree, the signed diagonals agree, and the ratio rho_ij=F'_ij/F_ij is ±1 on H. Let s be the number of singleton classes, n=2m+s, r=m+s. Let k be the number of pins i (nonzero mixed columns M_i), and ell_i the least positive exponent a for which U_i(a)=f_a^T M_i is nonzero, with f_a(C0)=sqrt(|C0|) x_C0^a. As above, ell_i<=r_i−1 where r_i=|supp(M_i)| in class coordinates.

Assume the **off-diagonal signature of F is balanced**, meaning every simple cycle in H has positive product of F edge signs. No condition on diagonal entries (which are equal for A and B) is imposed. Then A and B are isomorphic under the sufficient condition

    ell_i+ell_j+k−1 <= r=m+s                                 (1)

for every two distinct pins in the same component of H. In particular, **pairwise disjoint supports of all nonzero mixed columns suffice**. The balanced-signature hypothesis concerns F, not the ratio signature, which we prove to be balanced along with every required pin path.

## 2. Two first obstructions and the ordinary spectrum

Let L be the least length of a simple cycle with negative rho product, infinity if none. Let h be the least length of a nonzero F walk between pins (allowing the same endpoint and repeated steps) with negative rho product, infinity if none. Diagonal steps, if present, have ratio +1 because the diagonals agree. If both lengths are infinite, the pinned sign criterion of the earlier file gives a literal pair-swap isomorphism.

First suppose L< h+2 and L is finite. Compare tr A^L and tr B^L, known equal because the ordinary deck determines the full characteristic polynomial. Expand in the orthonormal block bases. A closed walk with some S-coordinate positions can be cut cyclically at one such position and decomposed into quotient steps and excursions from S into D and back. If its product differs between A and B, some excursion must have an F walk with negative rho product, starting and ending at pins. Its length including the two mixed steps is at least h+2>L. Thus every mixed trace term agrees; pure quotient terms agree too. The remaining possible differences are pure F closed walks of length L with negative ratio product. Decompose a nonsimple closed walk into shorter closed walks, backtracks, and diagonal loops; each would have positive rho product by minimality of L. Therefore the only changed terms are orientations and starting positions of simple L-cycles.

On each changed L-cycle the F edge product is strictly positive by the balanced-signature hypothesis. The F' product is its negative. Since edge magnitudes agree, every such term contributes a strictly negative number to tr B^L−tr A^L. At least one does, and no term of the opposite sign remains. Contradiction to equality of traces. This step requires neither equitability nor weighted counts.

## 3. The shortest pinned-walk branch

The remaining case with any obstruction has h finite and h+2<=L (allow L infinite). In particular h<L. Every closed F walk of length at most h has positive rho product, since it decomposes into simple cycles of length <=h, diagonal loops and backtracks. A shortest bad pinned walk of length h must therefore be a simple path with distinct pinned endpoints: any repeated-vertex closed segment can be removed while preserving the negative ratio, contradicting shortestness. It has no internal pin because splitting there gives a shorter bad pinned walk. Thus h−1<=m−k.

Use the weighted ordinary homomorphism path of h+2 edges exactly as in the preceding file: exponent a,c at the external S endpoints; exponents t,u at the first/last D interior positions; exponent one at the other h−1 positions. The cost is a+c+t+u+h−1<n. In the block expansion any differing excursion requires at least h F steps, so at total length h+2 only one entire shortest bad pinned excursion can differ. There is no assumption of uniqueness of that path.

For a fixed pair of endpoints i,j let W_ij be the sum over all length-h bad paths between them, each term the difference of the F' and F edge products times the product of the full responses of its h−1 internal vertices. The balanced signature F guarantees this sum is nonzero whenever there is at least one such path. Indeed spanning-tree sign propagation makes F off-diagonal edge signs all positive by a gauge; equivalently the original sign product along any path from i to j is the same fixed sign. Every bad path product changes by its negative, and all its magnitudes times internal response products are positive for sufficiently large real resolvent parameter. Thus their differences have the same nonzero sign and cannot cancel. Diagonal entries are irrelevant because the shortest bad paths are simple.

After symmetrizing the exterior exponents a,c, the weighted identity is

    (x^t)^T T x^u=0  (t,u>=1, t+u<=n−a−c−h),
    T_ij=W_ij [U_i(a) U_j(c)+U_i(c) U_j(a)].

Take i,j to be any pair with a shortest bad path and set a=ell_i,c=ell_j. The corresponding entry of T is nonzero (first moment minimality, as in the preceding file). T is symmetric, zero diagonal, supported on pinned endpoint pairs of shortest bad paths. In contrast to a forest, its support need not be bipartite: cycle ratios may differ. But if q is the number of its nonisolated vertices and d its degeneracy, then q<=k and d<=q−1<=k−1. The inverse-Vandermonde peeling lemma in the preceding file applies to **any** support graph, with the criterion

    q+d+a+c+h−1<=n.

For clarity, the lemma gives T_ij=w(i)w(j)R(x_i,x_j) with deg R<=2q−n+a+c+h−1<=q−d. The zero diagonal factors (z−w)^2 from R, leaving a polynomial of degree at most q−d−2; each row and column in a support degeneracy peeling order has enough nonneighbor roots to factor the next pair of response-node factors, forcing zero. No bipartite assumption is used in this polynomial step.

Using h−1<=m−k, the criterion's left side is at most m+k−1+a+c, which is <=n=2m+s by (1). Hence T must vanish, contradicting the selected nonzero entry. This excludes the second branch too (including the tie h+2=L). Therefore all cycle ratios and all pinned path ratios are positive. The exact pinned sign switching criterion now yields ordinary graph isomorphism.

## 4. Consequences and audit

If the nonzero mixed-column supports are pairwise disjoint, sum r_i<=r and r_i>=2. For any two pins, ell_i+ell_j<=r_i+r_j−2<=r−2k+2. Adding k−1 gives <=r−k+1<=r. For k<2 no such pair condition is needed: if a single pin had a bad closed walk, the negative cycle branch would come first (h>=L); the proof already handles it. Thus the advertised disjoint-support conclusion holds for arbitrary balanced F support, even containing many intersecting cycles. As another sufficient condition, 2 max_i ell_i+k−1<=r works without disjointness.

For an originally rank-two discrepancy, this theorem applies when the original F signature and M satisfy the stated conditions after the literal class-preserving transposition reduction; the reduction keeps A, its class partition and its original F,M fixed and relabels only the other graph. One must not infer that an arbitrary rank-two discrepancy automatically has balanced F or the pin moment condition.

Audit: comparison of L and h+2 exhausts both possible first obstructions; h is defined on walks, not assumed paths before the h<L deduction. The trace expansion permits multiple excursions and diagonal steps, but minimal length makes any differing excursion too long in the first branch and consumes the whole pattern in the second. The ordinary spectrum is used only at the first branch. The second uses the strict positive exponent budget and marked D endpoints, with cancellation of all unchanged terms; balanced F gives genuine nonvanishing of aggregate W_ij without a uniqueness assumption. No isomorphism of signed graphs is conflated with ordinary graph isomorphism: the final vertex signs must fix all pins and act as literal two-vertex swaps.

Classical signed-balance references and current signed-path source checks are in the previous file, and bounded prior-art review for the named open problem in #156 and preceding notes. No identical ordinary-deck criterion verified; no priority certification or reliance on the Rutz distinct-row main claim. Self-audited partial result only, no independent review or formal verification. General unbalanced signed blocks and larger response classes remain open. Keep on research.