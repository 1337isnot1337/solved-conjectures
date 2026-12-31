# Simultaneous pinned-path reconstruction by marked endpoint moments

31 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This removes the unique-shortest-path restriction of the earlier [non-equitable class-balanced reduction](RANK-TWO-PAIR-TRANSPOSE-AND-PINNED-PATHS.md) under an explicit structural moment condition. It applies to arbitrary order, arbitrary number of pins, walk corank, and discrepancy rank after the class-balanced reduction. General Kelly–Ulam remains open. Uses [Rutz's 28 Dec pinned source](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex), Section 2 weighted ordinary homomorphism counts, with attribution.

## 1. Setup and structural conclusion

Let ordinary deck mates have common full ones response x and response classes of size one or two. Let S be the class-constant subspace, D its perpendicular. Assume their adjacency difference annihilates S (this holds after a literal class-preserving transposition reduction for any actually aligned rank-two discrepancy with these class sizes). Write n=2m+s, with m pairs, s singletons, r=m+s distinct response values. In the orthonormal class and signed-pair bases,

    A = [[C,M],[M^T,F]],  B = [[C,M],[M^T,F']].

The common simple off-diagonal support H of F,F' has identical edge magnitudes, same diagonal, and ratios rho_ij=F'_ij/F_ij in {+1,−1}. Pins are the k paired-class indices i with M_i nonzero (column i of M). Every isomorphism must respect the full response classes; hence, as in the earlier file, it is equivalent to an ordinary vertex-sign switching of F into F' with every pin sign fixed at +1.

Suppose H is a forest. For each pin i, define

    f_a(C0)=sqrt(|C0|) x_C0^a   for response class C0,
    U_i(a)=f_a^T M_i,
    ell_i=min{a>=1: U_i(a) is a nonzero rational function}.

Such an index exists: response nodes are pairwise distinct, M_i is nonzero, and U_i(0)=0 from the class-constant degree vector. If r_i is the number of nonzero class coordinates in M_i, Vandermonde gives ell_i<=r_i−1. In fact U_i(1)=0 too by the walk equation A x=t x−1. Denote ell=max ell_i over pins (when k=0 there is no pin obstruction).

**Theorem.** In this setting, A and B are isomorphic if for every two pins i,j in the same component,

    ell_i + ell_j + floor(k/2) <= m+s.                        (1)

In particular it suffices that 2ell+floor(k/2)<=m+s. A different consequence is that **pairwise disjoint supports of the nonzero mixed columns alone suffice**; no unique shortest path or rank condition is needed. More precise, potentially much weaker, conditions based on the actual shortest bad-path endpoint graph are proved below.

## 2. Mark both signed endpoints of a shortest bad path

Call a simple path in H between two pins bad if its edge-ratio product is −1. In a forest, no bad path means literal pair-swap isomorphism. Otherwise let h>=1 be the least length of a bad path. Each such path has no internal pin: any internal pin would split the path into two shorter pinned paths and one would have negative product. Hence

    h−1 <= m−k.                                               (2)

Let J_0 join exactly the pinned endpoint pairs of bad paths of length h. The paths are unique per pair in a forest. The graph J_0 is bipartite: choose a root in each component of H and assign the product of edge ratios along the unique root path; rho path product between any two vertices is the product of their assigned signs. Thus bad paths join opposite signs.

For any chosen positive integer exponents a,c, consider a homomorphism count on the ordinary path with h+2 edges. Give the end vertices exponents a,c; the first and last interior positions exponents t,u; all other h−1 interior positions exponent one. This count is intrinsic whenever

    a+c+t+u+h−1<n, equivalently t+u<=n−a−c−h.                 (3)

In the orthonormal block basis its difference is an alternating adjacency/diagonal-weight matrix product with endpoints f_a,f_c in S. Any excursion into D and back uses M, then an F walk from pin to pin, then M^T. Loops and backtracking have ratio +1, and on a forest the ratio of such a walk equals the ratio of the simple path between its endpoints. A different product thus needs at least h steps inside D. At total length h+2, a differing excursion necessarily consumes the whole path, with precisely a shortest bad pinned path between its first and last interior positions; no extra quotient steps or additional excursion can occur. All other terms match separately, also when h=1.

For ij an edge of J_0 let

    W_ij(t0) =
       (product of F' edge entries along the path
         minus product of F edge entries along the path)
       × product of the x values at its h−1 internal vertices.

Here t0 denotes the resolvent indeterminate (distinct from the endpoint exponent t). Every W_ij is a nonzero rational function, and W_ji=W_ij. The path difference identity is

    0=sum_(ordered ij) x_i^t x_j^u W_ij U_i(a) U_j(c).

Adding the same identity with a,c interchanged gives

    (x^t)^T T x^u=0  (t,u>=1, t+u<=n−a−c−h),                (4)
    T_ij=W_ij [U_i(a) U_j(c)+U_i(c) U_j(a)].

Set T entries zero off J_0. Thus T is symmetric and has zero diagonal. Notice that the two end marks t,u are on paired-class directions *inside the excursion*, not at the class-constant external endpoints f_a,f_c. The latter are used only to make the pinned columns visible.

Fix any bad shortest path ij, and take a=ell_i,c=ell_j. Then its T entry is nonzero: the first product is nonzero; if a=c the sum is twice it, and otherwise the reversed product vanishes by minimality at the smaller index. This argument does not require disjoint mixed-column supports, and the other shortest paths may contribute nontrivially.

## 3. Peel the endpoint graph to extract the nonzero entry

Let J be the nonzero support of T, with q nonisolated vertices and degeneracy d. It is a bipartite subgraph of J_0 on pins, so d>=1, q<=k, d<=floor(q/2). The latter follows by selecting a vertex in the larger bipartition side of any subgraph; its degree is at most the smaller side, at most floor(q/2). Here q,d can be replaced by any upper bounds on these parameters.

We prove that (4) forces T=0 if

    q+d+a+c+h−1<=n.                                          (5)

Indeed use only the q distinct nonzero response nodes in J. For V_ij=x_i^j (j=1,...,q), B0=V^T T V has nonzero entries only at indices j+l>=n−a−c−h+1. By the [inverse-Vandermonde formula](EQUITABLE-PAIR-EDGE-LOCAL-CYCLE-MOMENTS.md) the last-column weights w(i) of V^(-T) are nonzero, and the other column ratios are polynomials in x_i of degree <=q−j. Consequently

    T_ij=w(i)w(j)R(x_i,x_j),
    deg R <= 2q−n+a+c+h−1 <= q−d,

where R is symmetric. If the given bound on total degree is negative, T is already zero. Otherwise the diagonal zero at all q nodes and q−d<q implies R(z,z) identically zero. Symmetry then gives R(z,w)=(z−w)^2 Z(z,w), with deg Z<=q−d−2.

Peel J by a degeneracy ordering as in [cycle support peeling](EQUITABLE-PAIR-CYCLE-SUPPORT-PEELING.md). After j vertices have been peeled, factor their response roots in both variables:

    Z(z,w)=p_j(z)p_j(w) Z_j(z,w),
    deg Z_j<=q−d−2−2j,

where p_j is the product of z minus each peeled response. A next vertex i of remaining degree at most d has at least q−j−1−d distinct remaining nonneighbors. The evaluations of Z_j(x_i,w) vanish at all these nonneighbor nodes (all extracted factors and distinct-node differences are nonzero there). This exceeds its degree bound. Hence the whole row vanishes; similarly the whole column. Factor z−x_i and w−x_i to continue. Iteration forces Z=0, either when degree becomes negative or after every vertex. Thus R,T vanish, contrary to the selected nonzero T_ij.

This proves (5) cannot hold for the nonzero shortest bad-path tensor. A more practical sufficient condition replaces q,d by k,floor(k/2) and h−1 by m−k from (2). Then its left-hand side is <=m+floor(k/2)+ell_i+ell_j, which is at most n by (1). This excludes any shortest bad path, proving the theorem. The condition only on pins in a common component is sufficient because the chosen ij lies in that component.

## 4. Disjoint mixed supports and generalization

If the supports of all k nonzero columns of M are pairwise disjoint, then sum_i r_i<=r=m+s. Each pin has r_i>=2 since U_i(0)=0 and its column is nonzero. For any two pins,

    ell_i+ell_j <= r_i+r_j−2 <= m+s−2(k−2)−2
                = m+s−2k+2.

For k>=2, adding floor(k/2) still gives at most m+s. Thus condition (1) holds for every such pair. For k<2 there is no bad path at all. This resolves **all multiple shortest paths** for the disjoint-support mixed case, with no further bound on path lengths or number of pins.

The argument extends verbatim to a nonforest support H provided all cycle-ratio products are already known to be +1 and every shortest bad pinned pair used in the argument has nonzero aggregate signed path weight W_ij. In that case ratios are again endpoint gauge products, the least bad length h equals the shortest distance between opposite-sign pins within a component, and any differing minimal excursion is a shortest simple path with no internal pins. Define W_ij as the sum over all shortest simple paths between those endpoints; the moment and peeling proof is unchanged. Nonvanishing of the aggregate is automatic, for example, if the original off-diagonal signature of F is balanced (gauge equivalent to all-positive) on those components: every path between fixed endpoints has the same sign, and its magnitude times the internal response product is positive at sufficiently large real resolvent parameter. With opposite ratio signs each path-product difference has the same sign as well, so no cancellation. Another sufficient case is unique shortest paths between the relevant pinned pairs. We make no assertion that aggregate nonvanishing always holds for unbalanced signed F with multiple shortest paths.

Once all pinned path ratios +1 and cycle ratios +1, the exact sign gauge fixing pins of the preceding file gives literal pair transpositions, preserving all of C,M. Thus the conclusion is ordinary graph isomorphism, not signed spectral equivalence.

## 5. Sources and audit

The classical signed path/cycle ratio and gauge discussion is explicit in Thomas Zaslavsky's [Signed Graphs and Geometry](https://people.math.binghamton.edu/zaslav/Tpapers/sggm.pdf), directly checked, and in the primary [Charpentier–Naserasr–Sopena, Homomorphisms of sparse signed graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i3p6/pdf), EJC 27(3) P3.6 (2020), DOI 10.37236/8478. Their signed-graph homomorphism notion preserves signs of walks, unlike the weighted ordinary graph homomorphism sums used here. These sources do not supply the ordinary-deck endpoint-mark moment conclusion. Rutz's pinned Section 2 supplies the positive-exponent ordinary weighted count lemma, and preceding files supply the class-balanced rank-two reduction and Vandermonde peeling. Fresh targeted prior-art search did not locate this exact pin-moment criterion; earlier general source review/claimed resolutions are recorded in #156 and preceding files. No exhaustive priority certification.

The strict exponent bound in (3) counts both exterior endpoints and the h+1 D-position weights. The signed-path coefficient W excludes the marked endpoints' weights, so symmetrizing a,c gives the claimed matrix exactly. The chosen first moment indices make one coefficient nonzero even with overlap of mixed-column supports. The trial endpoint graph may be smaller than the full bad-path graph, so every support and degeneracy bound remains valid. Bipartiteness follows from ratio gauge, not from H itself being bipartite in the extension. Peeling is over Q(resolvent variable) and does not assume a colored card assignment. The degree bound is strict on the diagonal; repeats and diagonal F loops are removed only by the signed-path minimality. No independent mathematical review or formal verification. This is a structural partial result; non-equitable signed-cycle obstructions and general overlapping pins outside the moment budget remain open. Retain on research pending review.