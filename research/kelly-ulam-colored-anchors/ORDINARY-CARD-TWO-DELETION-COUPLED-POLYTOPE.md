# Two-deletion coupled assignment: using the actual ordinary-card contents

1 January 2027. Research for Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This extends the [linear spectral-assignment theorem](ORDINARY-CARD-LINEAR-SPECTRAL-ASSIGNMENT.md), which used the actual chosen card but only spectral fingerprints of the other cards. We now use the full structures of the other ordinary cards through local, independently chosen couplings. The same unknown omitted-neighbor vector must agree across all these local constraints. The resulting polynomial-size linear system is exact at binary projections for a stated structural class of double cards, and is a necessary relaxation in general. No universal uniqueness theorem or integrality claim.

## 1. Known data and root deletion identities

Use the previous notation: actual fixed card A0 omits v, with p0, R0=(zI−A0)^(-1), y=R0 1, full p, walk denominator P, f_v, and B=z−p/p0. For this construction let i index individual remaining ordinary card occurrences, not merely their paired spectral types. The input A_i is the actual adjacency of that card with its own arbitrary local labeling, p_i its characteristic polynomial, and f_i the paired full root-walk numerator attached to the occurrence. There are n−1 such occurrences, counting repeats.

Retain the previous spectral assignment edges (j,i), where j is an actual vertex of A0. In particular T_ji=(f_i−P y_j)/f_v is proper, has allowable poles, leading Laurent coefficient epsilon_ji=d_i−d_j^0 in {0,1}, and satisfies p_i/p=R0_jj+T_ji²/(z−B). If j truly corresponds to the omitted vertex of card i, the full off-diagonal resolvent is

    R_full[v,j] = T_ji p0/p.

A possible vertex w of A_i represents v if j has truly been deleted. Necessary tests for w can be computed before any alignment of the surviving vertices. Its actual degree must be d_v−epsilon_ji. Its actual open-walk and closed-walk resolvents in A_i must match

    x_w^(i) = [f_v−T_ji (p0/p_i) f_i]/P,                 (1)
    R_i[w,w] = p0/p − T_ji² p0²/(p p_i).                (2)

Indeed for a full resolvent R, deleting j replaces its surviving block by R_{--}−R_{-j}R_{j-}/R_{jj}. Multiplication by the surviving ones vector similarly gives x_k^{(-j)}=x_k−(R_kj/R_jj)x_j. Substituting the known full diagonal cofactor and the off-diagonal above proves (1) and (2). This principal-deletion identity is over Q(z), so no singular evaluation is needed. One may additionally require the uncolored double cards C_j=A0−j and D_iw=A_i−w to be isomorphic; an actual completion always has this property. For the polynomial-size relaxation one need not run an exact graph-isomorphism test at this stage.

## 2. Exact prediction of full fingerprints through a double card

For retained (j,i,w), let c_iw be the actual 0–1 vector of neighbors of w in D_iw. Its rational transfer S_iw=(zI−D_iw)^(-1)c_iw is known at every actual surviving local vertex l of A_i. If k is a vertex of A0 different from j and l corresponds to k in the double card, then

    T_k = S_iw,l + (R0_kj/R0_jj) T_ji.                  (3)

To verify this, the actual omitted-neighbor vector b on A0 satisfies T=R0 b. Its transfer on C_j with neighbor vector b_{-j} equals T_{-j}−R0_{-j,j} T_j/R0_jj by the same principal-deletion identity. Under the true local isomorphism C_j→D_iw, b_{-j} corresponds exactly to c_iw. This proves (3).

The right side of (3) is known for each candidate tuple (j,i,w,k,l). Thus predict the *full* fingerprint at k:

    F = P y_k + f_v T_k,
    H = p R0_kk + p0 T_k².                             (4)

These must be a surviving paired type (f_h,p_h) in the full inventory, and must pass the original spectral edge filters at k. If no type matches exactly, the cell (k,l) of the local correspondence is impossible. In addition, actual open-walk and closed-walk signatures at k in C_j and l in D_iw must agree; this is another necessary support test independent of b. Other known double-card invariants can be used similarly.

A crucial check: the leading Laurent coefficient of the predicted T_k is c_iw,l, because k≠j implies R0_kj=O(z^(-2)), R0_jj=z^(-1)+O(z^(-2)), and T_ji=O(z^(-1)). Thus for a retained cell whose predicted type is h,

    epsilon_kh = d_h−d_k^0 = c_iw,l.                    (5)

Unlike the previous point-line geometry, these predictions use the full adjacency of a second actual card, not only its deleted characteristic polynomial. They do not assume a chosen isomorphism between double cards is correct.

## 3. A coupled, polynomial-size rational polytope

Use x_ji>=0 on the spectral assignment edges between actual vertices j and actual remaining card occurrences i. Each row and each occurrence column has sum one. As before define the neighbor projection b_j=sum_i x_ji epsilon_ji and the average transfers Tbar_j=sum_i x_ji T_ji. Keep the linear recurrence (zI−A0)Tbar=b. Variables are nonnegative.

For each retained triple (j,i,w), introduce weight u_jiw>=0 with sum_w u_jiw=x_ji. Introduce a matrix M^jiw>=0 having rows k in C_j and columns l in D_iw. Impose

    M^jiw 1 = u_jiw 1,
    (M^jiw)^T 1 = u_jiw 1,
    C_j M^jiw = M^jiw D_iw.                            (6)

Set entries to zero if the necessary support tests of §2 fail. When u is positive the normalized matrix is a classical fractional isomorphism; when u=0 its entries vanish. Impose the following additional **full-type marginals**, for every j, every k≠j, and each surviving paired type h:

    sum_(i,w,l : predicted type(j,i,w,k,l)=h) M^jiw_kl
          = sum_(i' of type h) x_ki'.                   (7)

This is the same unknown full fingerprint distribution of k in every independently chosen local coupling. It is stronger than requiring just equality of mean adjacency bits. In fact (5) and (7) imply, for every j,

    sum_(i,w) M^jiw c_iw = b_{-j}.                      (8)

These are all rational linear constraints on fixed data. Optional additional linear constraints are available: within a branch (j,i,w) the sum of its entries predicting type h over all k,l must be u_jiw(s_h−1_{type(i)=h}), where s_h is the surviving inventory count; and the bivariate type marginal on (j,k), obtained by summing branches with type(i)=g and predicted type h at k, must equal the reversed marginal on (k,j) for (h,g). Both hold in a true integral alignment, hence preserve necessity. The basic result below does not require these optional conditions.

**Necessity.** For any reconstruction from the ordinary deck, align its chosen card with A0. Match each remaining vertex deletion to an actual input occurrence, respecting multiplicity. Set its x=1. Independently for each such match choose the true root w in that input card corresponding to v, and set u=1 only there. The restrictions of those isomorphisms to the double cards give permutation matrices M. All constraints hold, including the predicted marginal, because the full graph fixes the same fingerprint at each actual k. This proves the system nonempty and necessary without a globally labeled input deck.

The number of local matrices is at most (n−1)^3, of side n−2, so the matrix variables total O(n^5); the displayed constraints and per-type marginal constraints are polynomial in n. All rational function tests can be performed by polynomial coefficient comparisons on matrices/polynomials of finite specified degree. No graph-isomorphism oracle is required to form the relaxation without the optional isomorphism edge filter.

## 4. What a binary projection guarantees

Let (x,u,M) satisfy the system and b be binary. First the spectral variance theorem of the preceding note applies to the occurrence variables by merging identical paired types for that proof. It shows that each j is assigned only a single paired spectral type (possibly fractional weights across input occurrences of that same type). The bordered graph G_b has the prescribed p and paired full inventory. It does not yet show the assigned ordinary card contents correspond.

Fix j and a branch (j,i,w) with u_jiw>0. Write N=M^jiw/u_jiw. By (6), N is doubly stochastic and intertwines C_j and D_iw. By (8), b_{-j} is a convex combination with weights u of vectors N c_iw in [0,1]^{n−2}, since sum_(i,w)u_jiw=1. Every coordinate of b is an extreme endpoint 0 or 1; therefore every positive branch satisfies

    N c_iw = b_{-j}.                                    (9)

Moreover N^T b_{-j}=c_iw. To see this, a row with b_k=0 cannot give positive weight to a column with c_l=1, and a row with b_k=1 cannot give positive weight to c_l=0, by the row average (9). Column sums give the transpose equality. In particular the rooted bordered cards themselves are fractionally isomorphic via diag(1,N): the block multiplication of their adjacency matrices uses exactly (6), (9), and its transpose. This is stronger than an uncolored fractional isomorphism merely of their double deletions.

### Exactness under a double-card structural condition

Call a graph compact in Tinhofer's sense if every extreme point of its fractional automorphism polytope is a permutation matrix. Suppose every C_j is compact and the optional edge filter verifies C_j isomorphic to D_iw at each retained branch (or verifies it for each positive branch of the solution in question). Then N is a convex combination of actual isomorphism matrices C_j→D_iw. Proof: choose any one isomorphism permutation S; N S^T is a doubly stochastic automorphism of C_j, so compactness represents it as a convex combination of automorphism permutations; multiply back by S. No chosen isomorphism is assumed to preserve the unknown marking b.

Equation (9) and binary extremality imply every positive permutation in this combination sends c_iw exactly to b_{-j}. Hence at least one actual local isomorphism respects the neighbor coloring. Extending it by identifying w with v proves

    G_b−j is isomorphic to A_i

for every branch of positive weight. More generally only the implication that binary colorings connected by a fractional automorphism are connected by a true automorphism is needed on C_j; compactness is a sufficient condition, not a claim of necessity.

If every C_j is **amenable to color refinement**, explicit uncolored isomorphism tests are unnecessary. Amenability says every fractionally isomorphic graph is isomorphic, and Arvind–Köbler–Rattan–Verbitsky prove amenable graphs compact (source below). So both hypotheses above hold automatically. A different sufficient condition on a branch is amenability of A_i itself, since diag(1,N) is a fractional isomorphism of G_b−j and A_i, and only unrooted ordinary-card isomorphism is needed.

It remains to check occurrence multiplicities rather than just existence of locally matching cards. If x_ji>0 then at least one u_jiw>0, and under the stated sufficient conditions A_i is isomorphic to G_b−j. For each ordinary card isomorphism class K, summing these positive supported x over its occurrence columns yields exactly its input count by the column sums, and exactly the number of actual j with G_b−j in K by the row sums. This proves the multiset of all deletions j≠v agrees with the input. The deletion of v is A0 automatically, restoring the chosen occurrence. Thus **under these structural conditions the binary projections of the coupled polytope are exactly the ordinary-deck completions** (up to the fixed actual-card alignment). Without them only necessity and the stated fractional/paired spectral conclusions are established.

## 5. A reconstruction criterion and the remaining obstacle

As before, minimize/maximize b_j or each actual-card twin-class neighbor count over the coupled rational polytope. If all coordinate intervals or all twin-count intervals collapse, this proves ordinary reconstruction, without requiring compactness or binary projections of other feasible points: actual deck mates are always feasible, and identical twin counts imply an actual-card automorphism. If the previous spectral polytope admitted a discrepancy, the extra two-deletion conditions can eliminate it because every other card now participates structurally. The proof does not assert in advance that the intervals always collapse. If they do not, a fractional solution need not correspond to a graph, and even binary projections may fail to match the ordinary deck in noncompact/nonamenable cases. The strongest still-open task is to prove universal uniqueness up to actual-card automorphism, or exhibit a genuine nonisomorphic ordinary mate. Neither is obtained here.

## 6. Audit and prior art

Classical fractional isomorphism and compactness are not new. We checked the primary [Arvind–Köbler–Rattan–Verbitsky, Graph Isomorphism, Color Refinement, and Compactness, arXiv:1502.01255v3](https://arxiv.org/html/1502.01255), introduction and explicit definitions: color-refinement equivalence versus fractional isomorphism, compactness, and their theorem that amenable graphs are compact. This paper explicitly distinguishes compactness from amenability, which is important: a doubly stochastic intertwiner alone does not guarantee that a compact graph and an arbitrary partner are isomorphic, so the compact branch above also requires an isomorphic double card. [Arvind–Köbler–Verbitsky, On the Expressibility of the Reconstructional Color Refinement, arXiv:2406.09351v1](https://arxiv.org/html/2406.09351), introduction/Theorem 2, published TCS 2025 DOI 10.1016/j.tcs.2025.115321, proves connectedness from the color-refinement invariant of the cards, not unrestricted reconstruction. Their stated question on recovering full color refinement from weakened card data is distinct from this construction, which uses a fully given actual card and the ordinary deck. The algebraic covering-number approach [An algebraic formulation of the graph reconstruction conjecture](https://wrap.warwick.ac.uk/id/eprint/129325/) is related at a high level; its abstract does not establish this coupled formulation. The earlier spectral sources remain credited in the preceding files. Fresh bounded searches on fractional isomorphism, compactness and vertex-deck reconstruction found these related papers, without verifying an identical paired-resolvent local-marginal system. No priority certification.

Self-audit: root-deletion formulas use the surviving ones vector correctly; predicted transfer in (3) uses the local w-neighbor vector, not its uncolored graph degree; leading coefficient in (5) uses k≠j; occurrence columns retain duplicates; a true alignment exists per card independently and satisfies common type marginals; local matrices are scaled by u so all displayed constraints are linear; binary extremality yields both color equations before any compactness claim; actual isomorphism in the compact case is justified by the explicit permutation decomposition; the row/column argument restores the full multiset, not just a set. General Kelly–Ulam remains unsolved. Proposed partial structural reduction only, no independent review or formal verification; keep on research.
