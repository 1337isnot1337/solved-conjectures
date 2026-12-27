# Forward exterior tomography and boundary reconstruction

**27 December 2026 research checkpoint.** Partial progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This obtains actual boundary resolvent entries from the ordinary deck, and uses them to extend the previous [reverse exterior reconstruction](REVERSE-EXTERIOR-COLUMN-PROBES.md). No clean core-deletion card is required. The general conjecture remains open; self-audited only, with no independent review, formal verification or assertion of priority.

## 1. Recover joint full-column profiles from pruning cards

Use the same hypotheses as in the reverse-exterior note: G is connected, its raw 2-core B is nonempty, and e>=3 exterior vertices occur at at least two sites. All exterior cards and the exact attached-forest histogram are intrinsic deck data. Use label gamma=(bare core orbit O, whole forest type F) for every nonempty type, and one global label for all empty sites; the full multiset of spectral fingerprint pairs in each label is known by the preceding proofs. Write R=(zI-A_B-H(z))^-1 for the full dressed-core resolvent of G, with H=diag(h_i) and U=R(1+ell). Thus its diagonal L_i=R_ii and all-ones row response T_i=U_i are precisely the full fingerprints. Individual labels of R are not yet known.

Fix a nonempty parent type alpha in a bare orbit O and a weight-one leaf child beta. Each occurrence of an ordinary exterior card P in this transition comes from pruning one alpha site x. By the full fingerprint extraction, the deck determines the root pair (L_x,T_x) associated with *this occurrence* of P, without labeling its vertices. Put

$$
d=h_\beta-h_\alpha,\quad f=\ell_\beta-\ell_\alpha,\quad
g=\frac{d}{1-dL_x},\quad k=\frac{f+dT_x}{1-dL_x}.
$$

At large positive z, d,f<0 and L_x,T_x>0, so g,k are nonzero rational functions. In the literal P one can compute every core site's fingerprint pair (L'_y,T'_y) and label by its actual graph and its unchanged core B. The rank-one update on G gives

$$
L'_y=L_y+gR_{yx}^2,\qquad T'_y=T_y+kR_{yx}
$$

for all y, including x. The latter has known pruned pair (L_x+g L_x^2,T_x+k L_x). Only x changes its forest label. Subtract one occurrence of its original full pair from the alpha label multiset of G and one occurrence of its pruned pair from the beta label multiset of P (using global empty label if beta is empty). The unchanged labeled multisets on both sides have the same size. Summing the two equations, then adding L_x and L_x^2 to the original alpha label only, recovers

$$
s_\gamma(x;z)=\sum_{y\in\gamma(G)}R_{yx}(z),\qquad
q_\gamma(x;z)=\sum_{y\in\gamma(G)}R_{yx}(z)^2
$$

for every gamma, without any alignment of the unchanged sites. This step does not require a unique original fingerprint at x: each card yields its full tuple, including root pair and profile.

For the fixed transition every literal alpha site produces exactly m(alpha,beta) leaf cards, all giving the same root tuple. Divide the tuple multiplicities by this positive known number. Taking all nonempty types and bare orbits proves:

**Forward profile lemma.** The ordinary deck determines the joint multiset, for all nonempty core sites x, of their label, full fingerprint pair and entire labeled column profiles (s_gamma(x),q_gamma(x))_gamma. This is not just a collection of marginal multisets; the functions for one x are recorded together. Empty sites occur as targets in every profile. No source profile for an empty site is implied.

The coefficient of z^-2 in s_gamma(x) is the number of neighbors of x in the core label gamma, because off-diagonal core resolvent entries begin A_yx/z^2. Thus the same data recover each nonempty site's joint vector of colored core-neighbor counts, together with its original label and spectral fingerprint. In particular edge counts between any two labels, at least one nonempty, are reconstructible by summing these counts (and dividing by two only for edges with both ends in the same nonempty label). If needed, the number of edges within the global empty class follows from the known total |E(B)|. These edge-count claims alone do not reconstruct the incidence pattern.

## 2. Exact boundary entries from singleton full fingerprint classes

Refine the full labels further into full spectral classes, by pair (L_x,T_x) within each label. These class sizes and rational pair values are known. A singleton class is a canonical name for its original core vertex, valid across all ordinary deck mates. The name can include a forest type and a bare orbit even if its spectral pair is repeated in another label.

For a selected source x of nonempty type with a singleton full class, choose one leaf child and any card occurrence from its root-fingerprint slice. This slice is known to arise from that exact canonical source. Remove the changed-root full and pruned pair occurrences as in section 1. For every unchanged label, form the capacitated compatibility graph from full spectral classes of G to distinct precomputed pruned pairs in P. A full base class (L,T) and observed pruned pair (L',T') can be adjacent only when

$$
L'=L+\frac{g}{k^2}(T'-T)^2,\qquad
\rho=\frac{T'-T}{k}=O(z^{-2}).
$$

The latter rho must have the nonnegative walk expansion at infinity of an off-diagonal adjacency resolvent entry in G, giving further valid tests if desired. The actual graph supplies an integral allocation with class capacities and observed pair demands. No arbitrary feasible allocation need correspond to a graph.

For two distinct full spectral classes with the same T but different L there is no common pair; if their T differs, subtract the equations to find a unique possible T' and hence L'. This holds even though g/k^2 is negative for large positive z. Thus the graph has no four-cycle with distinct class vertices and distinct observed pair values. Acyclic compatibility forces allocation uniqueness, by the same zero-balance leaf elimination as in the prior notes. In particular at most two remaining classes in each relevant label is a sufficient condition for unique allocations, but not a requirement.

Whenever an allocation is forced for a singleton destination y, the identity recovers the exact rational number R_yx. For x itself its entry L_x is known. This computes an actual *labeled* entry of the original full core resolvent, not a corresponding entry of the pruned card. A unique allocation that divides a repeated observed pair among several classes does not identify individual literal vertices of P; the present entry extraction does not require doing so.

Let S consist of any chosen set of nonempty singleton full classes. Suppose that enough of their pruning allocations are forced to recover every off-diagonal R_xy for x,y in S, by either source direction (symmetry R_xy=R_yx is allowed). The diagonal entries and U_S are already known. Thus we obtain an exact labeled principal block R_SS, along with the whole forest type of every site in S. This assertion does NOT require all empty or all other nonempty sites to have distinct fingerprints, or their matching allocations to be forced. In particular, if all nonempty sites have singleton classes and the relevant allocations between them are forced, take S to be all nonempty sites.

## 3. Reconstruct further unnamed sites from the labeled principal block

We now prove a boundary-expansion criterion. Starting with S as above, assume that the full forest types of the currently labeled sites are known and their R_SS and U_S are recovered. The bare induced graph on S is determined by the z^-2 coefficients of R_SS. For i in S, the total bare degree of i is

$$
d_B(i)=[z^{-3}]R_{ii}-[z^{-1}]h_i.
$$

Indeed R_ii is the diagonal of the full adjacency resolvent: [z^-3]R_ii=d_G(i), and the first coefficient of h_i counts the edges joining i to its exterior forest. All quantities in this equation are known. Therefore we can identify a currently labeled vertex i having exactly one neighbor outside S, by comparing its total bare degree with its induced degree in S.

Temporarily name that sole outside neighbor j by the forcing step itself; no previous label for j is needed. The row i of the exact equation (zI-A_B-H)R=I, at each column t in S, gives

$$
R_{jt}=(z-h_i)R_{it}-\sum_{k\in S,\, k\sim i}R_{kt}-\mathbf1_{i=t}.
$$

All right-hand terms are known. By symmetry R_tj is then known, and at the column j of the same row equation one obtains

$$
R_{jj}=(z-h_i)R_{ij}-\sum_{k\in S,\, k\sim i}R_{kj}.
$$

Thus the entire enlarged principal block on S union {j} is recovered. Likewise the row of (zI-A_B-H)U=1+ell gives

$$
U_j=(z-h_i)U_i-\sum_{k\in S,\,k\sim i}U_k-(1+\ell_i).
$$

No knowledge of h_j, ell_j or the unobserved part of the core was used to recover these new entries. The new complete fingerprint pair (R_jj,U_j) is now exact. Subtract the already assigned pairs and whole types from the known full typed inventory. If the remaining occurrences with this pair all have a single whole forest type, that type is determined for j. Several occurrences of the pair within that type cause no problem: assign one to j, without choosing a preexisting literal vertex label. For the type test one may ignore bare orbit refinements if necessary; type is all that is needed for h_j and ell_j. If different types are still possible, this step does not assert that the type is determined.

**Boundary forcing theorem.** If this procedure can be iterated until every bare core vertex has been labeled, with a uniquely determined whole forest type at every step, G is reconstructible. At each step every compatible ordinary deck mate must have the same unique outside neighbor relative to its already aligned labeled vertices, and hence the same new principal entries and type. Induction gives a common labeled core adjacency and attached forest assignment, which determine G up to isomorphism.

In the important special case where all nonempty sites are already in S, every subsequently discovered site has empty forest, so the type test is automatic. If S is a zero-forcing set of B in the classical sense, the procedure terminates. The zero-forcing moves are themselves detectable from the principal-block coefficients and assigned forest degrees; one does not need the original vertex labels of the empty sites. The result is stronger in scope than needing every original site to have a singleton full fingerprint or all resolvent columns to have been matched in advance. It imposes a sufficient matching and forcing hypothesis, not one proved for all decorated cores.

This is the rational-potential version of the classical iterative boundary-data propagation mechanism: compare Burgarth's 2017 Lemma 2. Our claimed progress is the extraction of the appropriate boundary data from the ordinary deck, and the use of the remaining rooted-forest inventory at newly discovered sites, not the underlying zero-forcing idea.

## 4. A different boundary closure via a binary Gram factor

Consider again S=X equal to all nonempty sites, with known R_XX and their forest types. The remaining sites Y are all empty; their number m is known. Write the unknown bare adjacency in blocks A_X,N,N^T,A_Y, with N a binary X-by-Y incidence matrix. Since the Y forest potentials vanish, block inversion gives a known boundary transfer matrix

$$
K(z)=zI_X-A_X-H_X(z)-R_{XX}(z)^{-1}
=N(zI_Y-A_Y)^{-1}N^T.
$$

The inverse exists over rational functions, since R_XX~I_X/z. In particular the first two Laurent coefficients are

$$
K_0=[z^{-1}]K=NN^T,\qquad
K_1=[z^{-2}]K=NA_YN^T.
$$

If the known Gram matrix K_0 has a unique binary factor N of the prescribed shape up to column permutation, and N has full column rank m, then the entire graph is reconstructible. To see this, choose any representative of the unique factor. With a left inverse J of N, recover A_Y=J K_1 J^T. A different column permutation changes A_Y by the corresponding relabeling, so it yields an isomorphic core. The attached forest assignment is already known on X and is empty on Y. No assertion is made that general binary Gram factorizations are unique.

A simple checkable case is when every empty site has a private witness in X, meaning a vertex in X adjacent to it and to no other empty site. Detect all witness candidates as the rows with K_0(ii)=1, and group them by K_0(ij)=1; these equivalence classes are the observed distinct neighbors in Y. If their number equals m, all empty sites are witnessed. Name each empty site y by its witness class and choose one witness w_y. Then

$$
N_{xy}=K_0(x,w_y),\qquad (A_Y)_{yt}=K_1(w_y,w_t).
$$

This recovers the same data without solving a general Gram problem.

The Gram-factor criterion can also cover cases where X does not start the boundary zero-forcing procedure. For example let |X|=|Y|=m>=3 and let N be the all-ones matrix minus the identity, up to column permutation. Its row Gram has diagonal m-1 and distinct-row intersections m-2. Every binary factor of the prescribed square shape has exactly one zero in each row, and these zeros must occur in distinct columns to give the specified off-diagonal intersections. The factor is therefore unique up to column permutation; it is invertible, with eigenvalues m-1 and -1 for the representative J-I. Each X vertex has m-1 unknown Y neighbors, hence no initial zero-forcing move from X. The transfer criterion still reconstructs once R_XX has been extracted. This is an illustrative arbitrary-order boundary geometry, not a claim of novelty for all its decorated examples or a finite-case advance on the conjecture.

## 5. Prior art and audit

- [Burgarth, Identifying combinatorially symmetric hidden Markov models](https://arxiv.org/pdf/1709.02932), Lemma 2 and Theorems 1–2, already give iterative recovery of boundary matrix powers when an observed vertex has a unique hidden neighbor, for stochastic/transition matrices. The row-equation procedure above is the elementary symmetric rational-diagonal version; it uses known forest degrees to detect unique hidden neighbors. The zero-forcing propagation mechanism is credited, not claimed novel.
- [Blåsten–Isozaki–Lassas–Lu, Gelfand's inverse problem for the graph Laplacian](https://arxiv.org/pdf/2101.10026) and its [2023 journal version](https://ems.press/journals/jst/articles/11709722) establish inverse boundary spectral recovery under their two-points geometric condition for weighted graph Laplacians. Those are related inverse-data theorems, not ordinary-deck extraction results. [Monshizadeh–Zhang–Camlibel](https://arxiv.org/pdf/1403.4868) concerns zero forcing and structural controllability.
- [Wang–Wen–Guo 2025, Theorem 3 and reconstruction applications](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/), and [Annweiler 2019, Theorem 2.12](https://publications.rwth-aachen.de/record/771369/files/771369.pdf) supply the prior rooted generalized spectrum and trunk-limb reconstruction context. [Zinchenko, arXiv:2611.13728v1](https://arxiv.org/html/2611.13728v1) addresses two ordinary card types, not these sufficient hypotheses. Searches and direct primary-source reads on 27 December did not locate an earlier exact forward typed-pruning extraction of the labeled boundary resolvent. This is a bounded prior-art comparison, not proof of priority. Classical Schur and Gram identities are not claimed new.

Self-audit: tuple multiplicity division is within a fixed leaf transition, and each tuple records joint measurements from the same actual pruned card. The label subtraction occurs once at alpha in the original graph and beta in the pruned graph; adding the missing original response back uses alpha. Laurent neighbor counts refer to core neighbors, since the sum ranges only over core sites. The compatibility relaxation uses paired rational functions, not separate numeric eigenvalue lists or arbitrary graph assignments. Only singleton classes needed for a particular boundary entry must be forced. The inverse boundary recursion uses the diagonal degree coefficient corrected by the known forest-root coupling, and obtains the unknown vertex diagonal from the symmetric row identity before requiring its forest type. All types of an undiscovered vertex are resolved only when the residual typed inventory warrants that step. Unique Gram factorization and full column rank are explicit hypotheses; a rank-deficient factor cannot be inverted, and a different nonpermutation factor may represent another core. This is restricted research, not a full resolution, independent review or formal verification. No main promotion.
