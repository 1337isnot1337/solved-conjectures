# Symmetrized involution monodromy from local deletion resolvents

1 January 2027. Research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Arbitrarily many named bouquet petals, arbitrary common fiber size, and arbitrary involutions (not merely transpositions), with a deck-recognizable separation condition. No weighted marker budget. This is a restricted reconstruction criterion, not a resolution of general Kelly–Ulam. Direct written self-audit and an exact finite illustration only; no independent review or formal verification. No priority claim.

## 1. Model and scalar elimination

Use the same assumptions as [ORDINARY-FIRST-CHORD-ARRIVAL-MONODROMY.md](ORDINARY-FIRST-CHORD-ARRIVAL-MONODROMY.md): a deck-determined intrinsic named equitable quotient B, known actual omitted class on each ordinary card, and a mixed component with equal-sized core classes (size m≥2), each internal cell empty or complete, each core edge a perfect matching or its complement. Outside the core allow the uniform-fiber trees directed away from it in the preceding [uniform-fiber note](ORDINARY-UNIFORM-FIBER-QUOTIENTS.md). Saturated joins vanish on contrasts. The core consists of s simple cycles of lengths L_i≥3 meeting only at a common hub C; no further core edges.

Normalize the selected matchings along the spanning tree formed by deleting one edge incident to C per petal. On the full m-dimensional seed model Q, core tree edges have scalar signs ±1, exceptional edges have blocks ±P_i and their transposes, internal shifts are 0 or −1, and attached uniform-fiber edges are scalar ±sqrt(t) for the known size ratio t. This is the full-space extension of the core-seeded contrast decomposition, not B. Its constant-seed subspace is the known scalar model Q_0 obtained by replacing every P_i by 1. Other tree-born contrast modes have zero coordinate at the core. Let R(z)=(zI−A)^{-1} for the graph adjacency A.

For each actual omitted v in C the deck gives R_vv(z)=p_{G-v}(z)/p_G(z) (the characteristic polynomial is reconstructible from the ordinary deck). The exact full-seed diagonal is therefore

$$
F_v(z)=R_{vv}(z)-\frac{((zI-B)^{-1})_{CC}}{m}
+\frac{((zI-Q_0)^{-1})_{CC}}{m}.
$$

This uses the normalized constant vector of length sqrt(m) in the hub. All other mixed components and tree-born modes are orthogonal to its coordinate; no additional unknown modes have been discarded. The omission occurrence labels can be assigned arbitrarily once; they are not survivor labels in any card.

Delete the hub of the seed model. Each petal interior, including its attached branches, is a separate scalar weighted tree times I_m; hub-only branches are separate as well. Write D_i for its scalar adjacency including internal shifts. Let u_i,w_i be the two endpoints of the petal interior at the former hub; let signs c_i,d_i=±1 be the two hub incidence weights. One incidence block is scalar, the other is a permutation (or inverse according to chosen orientation), so the Schur complement at the hub is

$$
a(z)I_m-\sum_{i=1}^s b_i(z)(P_i+P_i^{-1}),
\qquad
b_i(z)=c_i d_i((zI-D_i)^{-1})_{u_iw_i}.
$$

Here a(z) is z minus the hub shift and minus the sum of scalar diagonal returns from both endpoints of every petal and from every hub-only branch. In particular a is independent of all P_i. To verify, multiply each hub incidence row and the corresponding scalar interior inverse and incidence column. The self-return permutation factors cancel; the two cross returns have the same coefficient by symmetry of D_i, and opposite permutations. Different petals and branches have no connecting off-diagonal block after hub deletion. These expressions are rational functions with known coefficients (over the algebraic field of the specified weights); they can be obtained using ordinary scalar matrices.

The off-diagonal inverse on the interior starts at degree z^{−(L_i−1)}: its first nonzero walk from u_i to w_i is the unique path of length L_i−2, whose weight has product of its signs. Branch excursions or stationary steps cannot contribute at that length. Consequently

$$
a(z)=z+O(1),\qquad b_i(z)=S_i z^{-(L_i-1)}+O(z^{-L_i}),
$$

where S_i is the known product of the signs around petal i. The exact hub diagonal is that of the inverse of the Schur complement; all algebra can be performed formally at infinity.

## 2. Symmetrized word inversion from one formal variable

Put M_i=(P_i+P_i^{-1})/2 and t_i=2b_i/a, so t_i=2S_i z^{-L_i}+O(z^{-L_i-1}). The formal geometric expansion gives

$$
a F_v=\left[\left(I-\sum_i t_i M_i\right)^{-1}\right]_{vv}
=\sum_{\nu\in\mathbb N^s}t^\nu \sigma_\nu(v).
$$

The coefficient sigma_nu(v) is the sum of diagonal entries at v of all ordered products of the M_i having multiplicity vector nu, counting each distinct sequence of indices once. For nu=0 it is one. This identity holds even for noncommuting matrices: scalar t_i commute, and the matrix products remain ordered. It is the Schur elimination, rather than an approximation that ignores interleaving walks, that assigns the same scalar coefficient to all orders of a given multiset.

Let L_min=min L_i. Terms of total degree at least four start at z^{−4L_min} or later. Form a known coefficient matrix with one column per nu of total degree ≤3, whose rows are the Laurent coefficients of t^nu at z^{-k}, 0≤k<4L_min. If it has full column rank, these exact truncated local resolvent data determine every sigma_nu(v) through total degree three for each actual hub omission separately. No uniformity across distinct omissions is required. The matrix and its rank depend only on the given named quotient and model, not on the unknown permutations.

A convenient sufficient condition for full rank is

* 3 L_max < 4 L_min;
* the integer sums sum_i nu_i L_i are pairwise distinct over all nu of total degree ≤3.

The columns have the specified distinct leading orders and nonzero leading coefficients, all within the truncation. Ordering by increasing leading order gives a triangular recovery system. For any s choose, for instance, L_i=M+4^i (1≤i≤s), M>3·4^s. Within each degree band the sum of powers has unique base-four digits since each multiplicity is ≤3. Each degree band is separated from the next by M>3·4^s, and 3L_max<4L_min. Thus a uniform in s family exists; these are sufficient, not necessary, length conditions. Different branch decorations may allow the direct rank test to succeed even without this simple leading-order test. More generally for any fixed d the same method applies through total degree d when the analogous rank test is performed before order (d+1)L_min; replace base four by d+1 and use M>d(d+1)^s in the explicit length construction.

## 3. Involutions, recognizable signatures, and reconstruction

The first and pure second coefficients on an actual hub omission satisfy

$$
\sigma_{e_i}(v)=I_{P_i}(v),\qquad
\sigma_{2e_i}(v)=\frac{1+I_{P_i^2}(v)}2.
$$

Indeed M_i^2=(P_i^2+2I+P_i^{-2})/4, and a permutation and its inverse have identical diagonal bits. Therefore every P_i being an involution (including the identity) is recognized exactly by sigma_{2e_i}(v)=1 at every omission v. Once this test passes on the observed deck, it passes on every mate in the known quotient/model. Now M_i=P_i and, for i≠j,

$$
\sigma_{2e_i+e_j}(v)
=(P_i^2P_j+P_iP_jP_i+P_jP_i^2)_{vv}
=2I_{P_j}(v)+I_{P_j}(P_i(v)).
$$

The conjugation diagonal equals the stated bit because P_i is its own inverse. When i=j the missing image bit equals I_{P_i}(v) itself: being fixed by P_i is invariant under P_i.

Thus with b(v)=(I_{P_j}(v))_{j=1}^s, the entire local table b(v), b(P_i(v)) is known on each actual omission. If every signature other than the all-ones signature occurs at most once, this table identifies P_i(v) whenever v is moved; the all-ones vertices are fixed by every generator and cannot be images of moved vertices under any involution. If I_{P_i}(v)=1 the image is just v. Hence the actual tuple of permutations is reconstructed on arbitrary chosen hub card labels, not just the cycle type of each generator. This yields simultaneous conjugacy for any mate by pairing its actual omission occurrences with the original ones having identical data, including repetitions. The normalized named core and all uniform-fiber trees then assemble up to isomorphism. There is no restriction on the size of any moving orbit, apart from the explicit recognizable signature condition, nor any marker-cost requirement. In particular a single generator may have arbitrarily many disjoint transpositions, and different generators may overlap.

A broader sufficient criterion allows repeated signatures. For each i and signatures a,b whose i-th bit is zero, form the actual occurrence pool S_i(a,b) of v with b(v)=a and b(P_i(v))=b. Involutivity requires a bijection between S_i(a,b) and S_i(b,a) for a≠b, and a fixed-point-free involution within S_i(a,a). These are precisely the choices consistent with the first/third image table, since the pools partition the moved vertices and the fixed vertices are already known. Thus if each distinct-signature pool has size at most one and each same-signature pool has size zero or two, the choices are forced (reciprocal sizes necessarily agree). Even when larger pools exist, the mixed degree-two data impose the additional constraint

$$\sigma_{e_i+e_j}(v)=2 I_{P_i(v)=P_j(v)}.$$

This follows from the diagonals of P_iP_j and P_jP_i: both equal one precisely when the two images coincide. Enumerating all pool matchings and retaining exactly those satisfying all such equalities, or indeed all degree-three recovered coefficients, is a finite sound sufficient test: if the remaining tuples have a single simultaneous conjugacy class, any actual mate must have that class. Existence is guaranteed by the original graph. No claim that this test always succeeds with repeated signatures. Even before the extra constraints the number of possible labeled tuples is bounded by the product of q! over unordered distinct-signature reciprocal pools of size q and (q−1)!! over same-signature pools of even size q (empty pool contributes one).

## 4. Exact check and audit

A direct exact integer calculation used three petals of lengths 13, 14, 17, fiber size four, and involutions (01)(23), (01), (02) on labels 0,1,2,3. These lengths have 20 distinct multiset sums of degree ≤3, largest 51, below 4L_min=52. Construct the core by normalizing all edges except the last edge from each interior to the hub. All selected edges have positive sign except the first interior-to-interior edge of petal 2 and the final hub edge of petal 3. Internally use cliques on interior classes whose zero-based index j plus zero-based petal index i is divisible by four; others including hub are empty. Attach one child class of size 16 (internally complete) to the hub and one to interior index 2 of petal 2, both complement uniform-fiber edges with ratio four. Graph order 200. This is a test of the ordinary adjacency and the known input quotient, not a claim that every such unlabeled quotient is intrinsically deck-determined.

For each hub label compute exact diagonal adjacency moments through order 51 by repeated integer matrix-vector multiplication, together with the ordinary row-sum quotient and the scalar Q_0 moments. Use the known scalar interior matrices (fiber edge weights −2), obtain the coefficients of a/z and t_i via formal series multiplication and unit-series inversion, then triangularly solve the 20 coefficient columns using 4F_v to avoid fractions. For all four roots every Laurent coefficient residual through order 51 is exactly zero after solving. The recovered fixed signatures are (0,0,0), (0,0,1), (0,1,0), (0,1,1); pure second coefficients all equal one. All six ordered mixed-third image-bit checks at each root agree with the specified involutions. The resulting image triples are respectively (1,1,2), (0,0,1), (3,2,0), (2,3,3). Finite illustration, not the general proof.

Audit: no reversal orientation issue for involutions; arbitrary P_i are only used until the recognized square test. Equal-size core and hub omission tag are essential, and the known quotient contributes precisely once. The constants reinserted from Q_0 are not the same as the quotient B. The rank truncation includes no unknown fourth-degree terms. First-order supports by themselves do not recover arbitrary involutions; the symmetrized third-order identity is the extra information. General non-involutions need not be recoverable from this scalar pencil, which is unchanged by replacing any individual P_i by its inverse. This is not a counterexample to ordinary graph reconstruction, since the full cards contain other data. A possible next direction is higher-degree symmetrized coefficient inversion for repeated signatures, or separate local eliminations rooted in petal interiors to access ordered information.

## 5. Prior art and status

The graph reconstruction target remains open in the current primary sources surveyed in #1643; e.g. Aravind–Monikandan, [arXiv:2601.00620](https://arxiv.org/abs/2601.00620), states and reduces the universal conjecture rather than resolving it. The local resolvent/deleted-polynomial relation is classical, see Godsil–Smith, [arXiv:1709.07975](https://arxiv.org/abs/1709.07975), and preceding notes. Permutation voltages and spanning-tree normalizations are classical Gross–Tucker; Dalfó–Fiol–Pavlíková–Širáň, [Spectra and eigenspaces of arbitrary lifts of graphs](https://doi.org/10.1007/s10801-021-01049-3), gives forward spectral results for arbitrary lifts. Rational graph elimination is standard Schur complement/isospectral reduction; see Bunimovich–Webb, [arXiv:0909.0053v2](https://arxiv.org/abs/0909.0053v2), and [arXiv:0911.2453](https://arxiv.org/abs/0911.2453). Targeted searches on voltage/lift spectra, Schur-complement graph reduction, symmetric word moments and vertex-deleted polynomial reconstruction found no verified identical combined inverse criterion in the inspected primary material. This bounded check does not establish priority. The structural and data assumptions are carried over explicitly from the prior research. The general target and independent review remain outstanding under #2397; research-only.
