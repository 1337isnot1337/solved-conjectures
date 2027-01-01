# Two-interior omission inversion for arbitrary permutation monodromy

1 January 2027. Research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This removes the involution restriction of the preceding hub-only symmetrized-word theorem, and does not require a degree-three rank test. Two interior omission classes on each petal suffice to recover *oriented* permutation actions under a recognizable separation hypothesis and explicit length conditions. Arbitrary common fiber size, cycle rank, permutation cycle lengths and overlapping supports. No weighted marker budget. Restricted conditional reconstruction theorem; general Kelly–Ulam not resolved. Direct written self-audit and finite exact illustration, no independent review or formal verification; no priority claim.

## 1. Known model and root data

Retain the intrinsic named equitable quotient B, with actual omitted class known for every card, and the signed-matching bouquet core with external uniform-fiber trees of [ORDINARY-SYMMETRIZED-INVOLUTION-MONODROMY.md](ORDINARY-SYMMETRIZED-INVOLUTION-MONODROMY.md). The core classes have common size m≥2 and empty or complete internal blocks; each core edge is a selected perfect matching or its complement. Petals are simple cycles of lengths L_i meeting only at hub C. Other mixed components do not contribute to this component's contrast coordinates. The topology, signs, size ratios and named classes are given by the deck-determined model, not inferred from an arbitrarily aligned card.

For each petal choose a named direction and exceptional edge at one hub incidence; normalize the selected perfect matchings on the remaining spanning tree. Let P_i denote the permutation sending a normalized interior label v on the exceptional edge to its hub neighbor P_i(v) in the selected matching. All other petal edges have matching identity. Write T_i for the associated real orthogonal matrix with T_i transpose T_i^{-1}. The signed adjacency model Q on the full m-dimensional seeds has blocks ±T_i or their transposes at exceptional edges, scalar identity times the corresponding sign at other core edges, scalar ±sqrt(t) on external uniform-fiber edges and internal shifts 0,−1. Its constant-seed model Q_0 replaces every T_i by 1.

For each actual deletion at a core class X, the diagonal of the full seed resolvent at that normalized vertex is available as the following exact rational function:
$$
F_{X,v}(z)=p_{G-v}(z)/p_G(z)-((zI-B)^{-1})_{XX}/m
+((zI-Q_0)^{-1})_{XX}/m.
$$
This is the diagonal deletion-polynomial identity and the preceding orthogonal seed decomposition. The other tree-born modes have zero core coordinates. This is valid at every equal-size interior class, not only C; the seeds there have the same unit normalization. In particular the known multiset at hub C consists of H_vv, where
$$
H=[a I-\sum_i b_i(T_i+T_i^{-1})]^{-1},
$$
with the known scalar coefficients a~z and b_i~S_i z^{-(L_i-1)} from the earlier Schur elimination, S_i the product of signs on petal i. We can name hub occurrences arbitrarily, without labeling the survivors inside a card. The off-diagonal entries of H are not given and will not be needed as input.

Put L_min=min_i L_i, L_max=max_i L_i. Since every b_i/a starts at order z^{-L_i}, formal geometric expansion yields
$$
H_{vw}=O(z^{-L_{\min}-1})\quad(v\ne w),
\qquad H_{vv}=z^{-1}+O(z^{-2}).
$$
Indeed the zero-letter term a^{-1}I is diagonal. Through order z^{-2L_min}, only the single-letter terms contribute in addition to it:
$$
H_{vv}=a^{-1}+\sum_i (2b_i/a^2) I_{P_i}(v)+O(z^{-2L_{\min}-1}).
$$
Here I_P(v) is the fixed bit and 2b_i/a^2 has first term 2S_i z^{-(L_i+1)}. If the L_i are distinct and L_max<2L_min, triangular recovery from these coefficients gives the entire fixed-bit signature b(v)=(I_{P_i}(v))_i. For any two occurrences with different signatures, H_vv−H_ww has leading order exactly L_j+1, where j is the shortest petal at which their bits differ. Contributions from earlier petals cancel identically, not only at their leading order.

## 2. Interior elimination and two independent linear equations

Remove hub C before taking the inverse of zI−Q. Each petal interior plus attached trees is a scalar weighted tree times I_m. For petal i let D_i be this scalar matrix, and let d=(zI−D_i)^{-1}. Its two nonhub endpoints are q_1,q_{L_i−1}, enumerated along the selected spanning-tree path beginning at the ordinary hub edge. For x=q_r let
$$
\alpha_r=c_i d_{x,q_1},\qquad \beta_r=d_i d_{x,q_{L_i-1}},
$$
where c_i,d_i=±1 are the two hub edge signs (d_i here is a sign, while d is the resolvent matrix). The block inverse formula gives
$$
F_{x,v}=d_{xx}+\alpha_r^2 H_{vv}+\beta_r^2 H_{uu}
+2\alpha_r\beta_r H_{vu},\qquad u=P_i(v).
$$
To verify the orientation convention directly, the column of the hub-to-interior incidence after multiplication by the scalar interior inverse, applied to the basis vector at x,v, is alpha_r e_v+beta_r e_u at the hub. Multiplication on both sides of the symmetric H gives the stated expression. Other petal interiors have no cross block in the hub-deleted inverse. This formula holds independently of whether P_i is an involution.

Along the normalized path alpha_r starts at signed z^{-r} and beta_r at signed z^{-(L_i-r)}. The interior path providing each leading term is unique, so attached branches and diagonal shifts cannot change it. Write gamma_r=beta_r/alpha_r, a nonzero known rational function with leading order L_i−2r. Define the known corrected response on an actual interior occurrence, provisionally without its hub label,
$$
Y_{r,v}=(F_{x,v}-d_{xx})/\alpha_r^2.
$$
Then
$$
Y_{r,v}=H_{vv}+2\gamma_r H_{vu}+\gamma_r^2 H_{uu}. \tag{1}
$$
If u=v, this is exactly (1+gamma_r)^2 H_vv. If u≠v, the off-diagonal bound above gives
$$
Y_{r,v}-H_{vv}
=O(z^{-(L_i-2r+L_{\min}+1)})+O(z^{-(2L_i-4r+1)}).
$$

Assume for now that the actual omission occurrences in x=q_1 and x=q_2 can be matched to their hub labels v, up to permutations of globally fixed vertices, and that the diagonal H_vv distinguishes all moving hub labels. The two identities (1) for r=1,2 refer to the same v and same oriented image u, since both interior coordinates use the tree normalization. Put
$$
Z_{r,v}=(Y_{r,v}-H_{vv})/\gamma_r.
$$
Thus Z_{r,v}=2H_{vu}+gamma_r H_uu. The two gamma functions are unequal, as their leading orders differ by two. Subtracting cancels the *unknown* off-diagonal rational function:
$$
H_{uu}=\frac{Z_{1,v}-Z_{2,v}}{\gamma_1-\gamma_2}. \tag{2}
$$
This determines the unique moving image label u by its already known hub diagonal, or gives the known fixed point when P_i(v)=v. A moving v cannot map to a globally fixed point under P_i, since that point already maps to itself and P_i is a bijection. The elimination is exact over rational functions; no reconstruction of H's off-diagonal entries and no assumption about commutativity, symmetric permutation averages or orientation is needed.

## 3. Deck-recognizable alignment and a uniform sufficient regime

Here is an explicit regime ensuring the required alignment, and hence a theorem.

* All L_i are distinct multiples of eight, and L_max+1<2L_min−7.
* The fixed-bit signatures b(v) at hub distinguish every moving label: any signature other than the all-ones signature occurs at most once.

The length condition is more than enough for the first-bit recovery in Section 1. Thus the signature condition is recognizable from the deck, so also holds for any mate satisfying the given named model. It implies distinct diagonal functions at all moving labels and separates them from the globally fixed vertices. All globally fixed labels can be treated as a single multiplicity: they are fixed by every P_i and cannot be destinations of moving labels; additionally their identical diagonal functions follow directly by restricting the hub pencil to their fixed coordinate lines.

Take K=L_max+1. At each of r=1,2 compute, for every hub candidate v, the following known approximate signature through order z^{-K}:
$$
C_{r,v}=\begin{cases}
(1+\gamma_r)^2H_{vv},& I_{P_i}(v)=1,\\
H_{vv},& I_{P_i}(v)=0.
\end{cases}
$$
The actual Y_{r,v} matches this truncation. For a fixed v it is exact; for a nonfixed v the error starts no earlier than 2L_min−7, strictly after K, by Section 2. Distinct b(v), b(w) yield distinct truncations:

* If both are nonfixed under P_i, use the leading difference at L_j+1≤K from Section 1.
* If both are fixed under P_i, multiplication by (1+gamma_r)^2 has leading coefficient one and does not change that leading difference.
* If one is fixed and the other nonfixed, the unperturbed difference has leading order L_j+1, while the extra correction (2gamma_r+gamma_r²)H_vv has leading order L_i−2r+1. They are unequal because all L_i are multiples of eight and r∈{1,2}. The smaller exponent is at most K and its coefficient cannot cancel.

This proves unique truncated matching for every moving hub label, in each of the two ordinary omission classes, independent of any survivor labeling. The common all-ones signature can repeat; ignore its internal ordering. Equation (2) then recovers every oriented image of every moving v, with all other points fixed. This reconstructs the tuple of permutations on the named hub occurrence labels. Any graph with the same ordinary deck and given named inherent quotient/model must yield the same tuple on these labels, hence simultaneous conjugacy. The spanning-tree normalization and uniform-fiber assembly reconstruct the whole mixed component up to class-preserving isomorphism. Saturated cross blocks are already known; if each mixed component is reconstructed, the graph is reconstructed.

This regime exists for arbitrary s: for instance take L_i=8(M+i) for 1≤i≤s and integer M>s+2, giving L_max+1<2L_min−7. This is a sufficient test, not a necessary length condition. More generally compute the predicted truncations at order less than min(L_i−2r+L_min+1, 2L_i−4r+1) for each r=1,2. If the known fixed bits and the resulting predicted signatures distinguish all moving labels from each other and the all-fixed group, then the same proof applies, without the particular spacing requirement. In this more general test the fixed bits must themselves have been recovered, e.g. using the distinct-length first-bit test or the direct first-degree rank condition of the preceding note.

Unlike the previous degree-three involution method, no bound on arbitrary cycle lengths or involutivity of P_i is required; independent reversal of a petal's permutation, while invisible at hub, is recovered in the chosen named orientation by its interior responses. The argument does still require enough distinguishability at hub and the two interior deletion tags. It does not claim universal Kelly–Ulam or solve models with repeated moving signatures.

## 4. Exact check and scope audit

A direct integer calculation constructed a graph with lengths 32,40,48, m=6 and normalized permutations (012), (013), (023), all on labels 0,…,5, with 4 and 5 globally fixed. All signs positive except the second interior-to-interior edge of petal 2 and the exceptional edge of petal 3. Interior classes are cliques when the sum of their zero-based petal and interior indices is divisible by seven; the hub and other core cells are empty. Two additional internally complete child classes of size 24 attach by complementary uniform-fiber edges (ratio four) at the hub and interior index 2 of petal 2. Total graph order 756. This test assumes the known core quotient/tag input, and does not certify its intrinsic deck recognizability for this example.

Compute diagonal moments of the actual ordinary adjacency, row-sum quotient B, constant scalar Q_0 and known scalar interiors by exact integer matrix-vector multiplication through order 200. Use the full seed correction multiplied by six to avoid fractions. The first two interior classes for each petal give 36 actual deletion occurrences; all 24 moving occurrences match their correct hub labels uniquely using the leading-order comparison through z^{-49}, while all 12 globally fixed occurrences match exactly the two all-fixed labels. Recover every moving image by cross-multiplying equation (2), testing the resulting formal-series identity against every hub diagonal through moment index 196. All twelve comparisons give unique images: (1,2,0,3), (1,3,2,0), (2,1,3,0), respectively, with all-fixed labels left fixed. This solves oriented, not just symmetrized, actions in this example. The algebraic proof does not rely on this finite check.

Audit points: the interior-to-hub direction is fixed explicitly, so no hidden inversion of the permutation. The unknown off-diagonal entry is shared across the two equations only because tree normalization uses the same label v, proved by the independent truncation matching at each interior class. Error terms for a fixed point are not treated as off-diagonal; its predicted signature uses the exact fixed formula instead. Unequal attached fibers contribute through known scalar weights, and correction subtracts B and restores Q_0 exactly once. Duplicate all-fixed signatures cause no ambiguity in moving destinations. The number of cycles can grow; the linear equations are identity of exact rational functions, not a numerical approximation. No marker budget and no assumption that the omitted card gives labels of survivors.

## 5. Primary-source context and status

The local resolvent/deletion identity is classical, see Godsil–Smith [arXiv:1709.07975](https://arxiv.org/abs/1709.07975). Permutation voltages and normalization go back to Gross–Tucker; Dalfó–Fiol–Pavlíková–Širáň [DOI 10.1007/s10801-021-01049-3](https://doi.org/10.1007/s10801-021-01049-3) gives forward lift spectral methods. Block inversion/rational elimination is standard, including Bunimovich–Webb [arXiv:0909.0053v2](https://arxiv.org/abs/0909.0053v2). Related inverse connection research includes Cheng [arXiv:2611.29644](https://arxiv.org/abs/2611.29644), using a known labeled graph, SU(2) connections and spectra for independently varied edge weights, not the present single ordinary graph's omission-tagged diagonal data. Kurasov's [Spectral Geometry of Graphs](https://doi.org/10.1007/978-3-662-67872-5) uses boundary response and magnetic fluxes for metric graphs, a different source of data. These precedents do not establish priority for the particular two-interior inverse identity; targeted primary-source search located no verified identical combined reconstruction criterion, but is not exhaustive. Aravind–Monikandan [arXiv:2601.00620](https://arxiv.org/abs/2601.00620) states and reduces the general Kelly–Ulam target. Prior status audit in #1643 remains in force. This is an additional self-audited restricted step, on research only under #2397 pending independent review.
