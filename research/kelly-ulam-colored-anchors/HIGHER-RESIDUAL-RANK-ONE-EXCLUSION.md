# Higher-dimensional residual reconstruction by rank-one exclusion

**27 December 2026 partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Extends [RESIDUAL-COLOR-LINE-RECONSTRUCTION.md](RESIDUAL-COLOR-LINE-RECONSTRUCTION.md) to some invariant invisible spaces of arbitrary dimension per color, without requiring a residual sign-similarity classification. Requires the complete persistent colored subdeck of the earlier notes. Self-audit only; no independent review, formalization, general conjecture resolution, or priority claim.

## 1. Observable columns and a rank-one-free comparison space

Consider the complete vertex-colored deletion deck of a finite simple graph on at least three vertices, as in [COLOR-PENCIL-TRANSFER.md](COLOR-PENCIL-TRANSFER.md). In the ordinary-deck application this is the recognized clean hidden subdeck with anchors having persistent distinct labels. Let V contain all color-indicator rows and the ones row, D(x)=sum_c x_c P_c, E=(D-A)^(-1), B=VE. The earlier derivative and rank-one extraction recover the full determinant, response columns b_v=Be_v and diagonals a_v=E_vv, paired by deleted card occurrence. Thus two same-deck realizations can align their full coordinates by those occurrences and have the same V,D,B, and a_v.

For this section, assume every full response b_v in each of two distinct colors c,d is individually distinct within its color. Distinct colors have distinct leading color-indicator entries at the common diagonal x_e=z, so each such b_v is unique among all full vertices. The corresponding actual deletion card is identified in both realizations. No hypothesis on the common invisible space is needed for this rank-one comparison.

Given a particular full v in c, partition the full vertices i in d by equivalence of b_i modulo the function-field line spanned by b_v. Denote a class by P. The individual surviving response columns of the v-deleted card obey

```math
c_i=b_i-b_v E_{vi}/a_v.
```

They have the same projected responses as their full occurrences. In two ordinary same-deck realizations the multisets of actual surviving columns in each such group agree. Taking sums, and using the common nonzero ones component of b_v, gives

```math
\sum_{i\in P}(E'_{vi}-E_{vi})=0 .
```

Reverse the roles of c,d to obtain the column-group constraints as well.

Define the **constant real comparison space** W_cd of |c|-by-|d| real matrices M by exactly these two collections of homogeneous linear equations:

- For each v in c and each full projection class P in d along b_v, sum_{i in P} M_vi=0.
- For each i in d and each full projection class Q in c along b_i, sum_{v in Q} M_vi=0.

The partitions are computed once over the function field of the common full response vectors; they do not change when we later vary x in the cross resolvent. All defined real evaluations of the cross-resolvent difference E'[c,d](x)-E[c,d](x) lie in W_cd, and all real constant coefficient matrices, Laurent coefficients, residues, limits and their real linear combinations also lie there whenever the extraction is defined. This follows simply because the equations have fixed real coefficients and hold as rational identities.

**Rank-one exclusion.** W_cd contains no nonzero real rank-one matrix.

Proof: suppose M=fg^T is nonzero. For every v in the support of f, the row constraints give zero sums of the g weights in all the projection classes in d along b_v. Conversely for every i in the support of g the column constraints give zero sums of the f weights along b_i. Restrict to the nonzero weights. The full b_v functions on these supports are pairwise distinct and nonzero, with separate leading color-indicator directions at z infinity. Exactly the specialization and generic nearby planar projection in section 5 of [RESIDUAL-COLOR-LINE-RECONSTRUCTION.md](RESIDUAL-COLOR-LINE-RECONSTRUCTION.md) gives two distinct finite real point sets in separated horizontal and vertical cones, each with nonzero weights, satisfying mutual zero line sums. Its geometric lemma then gives the contradictory inequalities k_c>=k_d+1 and k_d>=k_c+1. The weights f,g need not be uniform, and no matrix rank on the observation space is required. QED.

In particular, the common-deck adjacency cross-block difference A'[c,d]-A[c,d], which is a coefficient of the ordinary resolvent difference on the common diagonal, is either zero or has rank at least two. The stronger conclusion is that **the entire real coefficient/evaluation span of the cross-resolvent difference is rank-one-free**, not just each individual displayed difference. This conclusion uses actual ordinary cards at both omitted colors. Equal aggregate spectral data alone do not imply it.

## 2. Recover full diagonal residual blocks by polarization

Now suppose the common constant-coordinate invisible subspace K={h:B(x)h identically zero} is invariant under every P_c. Set L=K-perp, K_c=P_cK, k_c=dim K_c, and write S=A restricted to K, in fixed orthonormal bases of its color subspaces. No assumption k_c<=1 is made.

As in the preceding notes, the row identity BA=BD-V and known coefficient matrices determine A_L on L, and A preserves K by color-invariance. Both A and D reduce L,K. Let R=(D_K-S)^(-1) and write E_L for the known resolvent on L extended by zero on K. For each full coordinate i in color c, let z_i be its projection to K_c, expressed in its fixed basis. These z_i are known from K and the assigned full response coordinates. The E diagonal gives the scalar identity

```math
a_i-(E_L)_{ii}=z_i^T R_{cc} z_i .
```

If the real symmetric matrices z_i z_i^T over i in color c span Sym(k_c), these equations determine every symmetric entry of R_cc(x) exactly, over the rational functions with real algebraic constants. This is an ordinary linear polarization test in a known finite-dimensional space. It is sufficient, not automatic; when k_c=0 there is nothing to recover.

In particular the individual residual diagonal block S_cc is then known: send all variables of other residual colors to +infinity while x_c stays independent. Block inversion gives R_cc -> (x_c I-S_cc)^(-1), so the inverse or its first Laurent coefficients yield S_cc. The limits are rational identities at nonsingular arguments, which also follow by treating inverse outside variables as formal small parameters.

For pairs whose R_cc and R_dd are both recovered, isolate just these two colors by sending all other variables to infinity. Put M=S_cd. The pair block formulas give

```math
(R^{\{c,d\}}_{cc})^{-1}
=x_c I-S_{cc}-M(x_d I-S_{dd})^{-1}M^T
```

and its reverse. Hence both M M^T and M^T M are known by taking the x_d^-1 or x_c^-1 coefficient of the corresponding Schur corrections. These know the exact rank even in competing realizations. We will not need to choose signs of the singular vectors.

## 3. Simple effective spectra remove arbitrary cross-block differences

Assume color c has recovered R_cc. Its **effective residual self-adjacency** is the known rational matrix

```math
H_c(x_{\ne c})=x_c I-R_{cc}(x)^{-1}
=S_{cc}+S_{c,\bar c}(D_{\bar c}-S_{\bar c,\bar c})^{-1}S_{\bar c,c}.
```

The second equality is the Schur complement on the residual space. In particular H_c is independent of x_c and is real symmetric at real arguments away from its poles.

Suppose c,d have individually distinct full responses as in section 1, and that H_c has simple real spectrum at at least one nonsingular real tuple of the other variables. Then the full residual cross block R_cd(x) is the same in every deck realization.

To prove this, take two such realizations. They share R_cc by its polarization extraction. Block inversion in the residual space gives

```math
R_{cd}(x)=(x_c I-H_c)^{-1}T_d(x_{\ne c}),
\quad
T_d=S_{c,\bar c}(D_{\bar c}-S_{\bar c,\bar c})^{-1} I_d,
```

where I_d is the coordinate inclusion in the complement of c. The candidate may have a different T'_d, but H_c is common. Their difference is (x_c I-H_c)^(-1)(T'_d-T_d).

Fix any nonsingular real tuple of the other variables in an open neighborhood where H_c remains simple and both realizations' formulas are defined. Such an open neighborhood exists: simplicity and nonzero denominators are open conditions; a nonzero rational denominator cannot vanish throughout the simplicity neighborhood of H_c. Write H_c spectral projections as real rank-one Pi_lambda. Taking the coefficient of (x_c-lambda)^(-1) gives

```math
\Pi_\lambda(T'_d-T_d)
```

for each eigenvalue. The known embeddings Z_c,Z_d of the chosen residual bases into full color coordinates are isometries, so the corresponding full cross-resolvent difference coefficient is Z_c Pi_lambda(T'_d-T_d) Z_d^T. Its rank is the same as the displayed coefficient, at most one. It belongs to W_cd of section 1, because the actual full visible resolvent is common and the group-sum identities hold in x_c for this fixed tuple. Repeated eigenvalues do not occur at the selected tuple. Rank-one exclusion forces every such coefficient to vanish. Summing the projections gives T'_d=T_d.

This holds on a nonempty open set of real tuples, hence all entries of the rational T difference vanish identically. Thus R'_cd=R_cd. The common-diagonal z^-2 coefficient of this cross block recovers S_cd, and the full adjacency block follows by adding the known visible part. This proof does **not** require the residual cross matrix to have rank one, a simple spectrum of the full graph, or prior classification of its sign ambiguity.

An easier checkable sufficient condition for c is that S_cc itself have simple spectrum: take all other variables sufficiently large, so that H_c tends to S_cc. A more general condition is enough too: the span of all simple-eigenvalue eigenspaces of H_c over nonsingular real tuples equals K_c. Indeed the same rank-one residue calculation implies that Pi_lambda Delta T_d vanishes at each such tuple. For the *two-color isolated* pencil, Delta T_d=(S'_cd-S_cd)(x_d I-S_dd)^(-1), with known common S_dd; multiplying on the right by x_d I-S_dd shows that each of these simple eigenspaces annihilates the constant Delta S_cd on the left. Their spanning then forces Delta S_cd=0. This latter spanning criterion is asserted for an isolated pair, not for a general full-pencil T_d which also varies with other unknown blocks.

## 4. Rank-one cross blocks need no simple spectra

For c,d with recovered diagonal residual resolvents and individually distinct full responses, suppose the actual M=S_cd has rank at most one. The known M M^T and M^T M from section 2 show that any candidate M' has the same rank and identical two Gram matrices. If rank zero, both are zero. If rank one, the common two Gram matrices fix the two one-dimensional singular subspaces and singular value, giving M'=M or -M. In the second case the full adjacency cross difference is Z_c(-2M)Z_d^T, nonzero rank one. Section 1 excludes it outright. Thus M is unique, with no simplicity hypothesis.

More generally for any pair c,d with common S_dd, the isolated-pair cross-resolvent difference has coefficient of x_c^(-1) at infinity

```math
(M'-M)(x_d I-S_{dd})^{-1}.
```

At an eigenvalue of S_dd with rank-one spectral projection the residue gives (M'-M)Pi_lambda. Rank-one exclusion forces it to vanish. If S_dd has simple spectrum this alone determines M (and is an alternate proof of that case of section 3). For repeated eigenspaces the same calculation excludes any rank-one restriction of Delta M to such an eigenspace, but does not automatically exclude a higher-rank restriction.

## 5. A higher-dimensional reconstruction theorem

Collect the hypotheses and conclusions into the following sufficient condition.

Suppose the common K is invariant under the color projections. For every color of nonzero K_c:

1. its full b_v columns are individually distinct within that color;
2. the coordinate-projection forms z_i z_i^T span Sym(k_c).

Then all residual self blocks S_cc are known. For each pair c,d of nonzero residual colors suppose at least one of the following checkable conditions holds:

- The known effective residual self-adjacency H_c or H_d has simple spectrum at some nonsingular real parameter tuple.
- The pair-isolated simple-eigenspace spanning condition at the end of section 3 holds on one side.
- The recovered cross Gram matrix has rank at most one.

Then every residual cross block S_cd is determined by sections 3–4, so the entire hidden adjacency A is unique in the full response coordinate labeling. The original boundary incidence is known as well. Thus the graph is reconstructible under the original clean-subdeck recognition assumptions. There is no bound on residual block size, color size, total corank or the number of colors. This is a different sufficient class from the previous all-one-line theorem; that theorem permitted duplicated responses on support-two lines, which this criterion intentionally excludes. The two theorems can coexist.

For example it suffices to have the polarization/distinct-response hypotheses and all nonzero S_cc simple, or all but one simple. Pairs containing two nonsimple residual blocks can still be recovered through the other criteria. Cases in which no criterion applies remain open, not negative examples.

### Illustrative genuinely higher-dimensional residuals

Here is an algebraic example showing that the hypotheses can extend beyond one invisible line per color. For each of at least two colors c take six hidden vertices in three pairs. Let K_c be the two-dimensional space of vectors constant on each pair and whose total coordinate sum is zero. Add four extra hidden vertices of distinct singleton colors for each c, with no internal edges in the six-site class. Each singleton is joined to one site in each of its three pairs: choose one pattern, then three more patterns changing the choice in exactly one pair. Their incidence rows and the class sum generate the entire four-dimensional orthogonal complement of K_c, as differences give the three within-pair difference vectors. Singleton coordinates are directly observed.

Between any two six-site classes put one of the following block patterns. Either no edges, or for the 3-by-3 array of pair blocks use parallel 2-by-2 perfect matchings everywhere except the 2-by-2 array on the first two pairs of each class: there use complete bipartite blocks for same pair signs and zero blocks for opposite signs (signs +,- on the first two pairs). The induced 3-by-3 map on pair-constant vectors is J_3+u u^T, u=(1,-1,0)^T. It preserves the zero-sum space with rank-one restriction there. Its transpose does the same. Singleton incidence rows select one per pair and annihilate K_c. Thus the direct sum of these K_c is A- and D-invariant, killed by V, and contained in the full invisible space. The visible neighbor-count rows guaranteed in [RESIDUAL-COLOR-PENCIL-SWITCHING.md](RESIDUAL-COLOR-PENCIL-SWITCHING.md) contain all of its orthogonal complement by the singleton patterns just described, so K is exactly this direct sum.

Each K_c has dimension two (not one), contains no nonzero coordinate difference e_i-e_j, and hence the full responses in each class are pairwise distinct. Its coordinate evaluations on the three pairs can be expressed as a,b,-a-b; the three square forms a^2,b^2,(a+b)^2 span the real symmetric quadratic forms in two variables. This proves the polarization hypothesis. The internal residual self blocks are zero, possibly repeated spectra, while the cross Gram ranks are zero or one. All hypotheses of section 5 therefore hold with arbitrarily many such classes. To realize the recognized ordinary hidden-deck model use a clique of enough boundary anchors of distinct rooted-forest types and assign distinct weight-at-least-three incidence patterns to the hidden colors. This keeps every hidden deletion clean. This is an illustration of the enlarged residual criterion, not a priority claim for this elementary family (older singleton-color peeling can also be useful).

## 6. Prior art and audit

Earlier matrix inverse problems are closely related, but their data and permitted ambiguities differ: [Maciążek–Smilansky, Can one hear a matrix?, arXiv:2106.01819v3](https://arxiv.org/pdf/2106.01819), uses nested minor spectra and supplementary sign information; [Lv–Wang–Wang–Zhang, The spectral reconstruction problem revisited, 2026](https://doi.org/10.1016/j.laa.2025.09.020), addresses hyper-cospectral graphs, special controllable classes and spectral reconstruction (publisher abstract read; full article not accessible in this pass). [Burgarth 2017](https://arxiv.org/pdf/1709.02932) gives boundary inverse/forcing ideas. [Hagos 2000](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/) is the unweighted spectral/deleted-walk antecedent. [Lu 2026](https://arxiv.org/html/2611.01838v1) addresses AD-word lattice invariants. [Stolk–Batenburg 2010](https://homepages.cwi.nl/~kbatenbu/papers/stolkba_sidma_2010.pdf) is classical line-sum switching background. The distinct research step here is the rank-one-free comparison space forced by **both** actual deletion cards, and its application to residue extraction from block-valued invisible resolvents. Standard polarization, Schur complements and spectral projections are not claimed as new. Bounded searches today found no exact statement of this combined criterion; priority uncertain.

Audit: section 1 only uses identifiable omitted responses c,d, not labeled surviving vertices; each projection group is fixed over the full function field, so all summations/coefficients/residues apply to constant equations. Rank-one exclusion is over real constant matrices, not merely rank at arbitrary numerical values. The cone argument uses nonzero support weights, distinct full response points and both row/column constraints. In sections 2–4 color invariance is explicitly tested and used to recover common visible A_L; diagonal polarization is separately required. The effective H_c comes from a known full R_cc inverse, not merely known determinant. A real simple eigenspace gives a genuine rank-one residue of the cross difference; fixed other parameters avoid poles before residue in x_c, and the rational conclusion follows from an open set. For the isolated-pair spanning variant, use the known common S_dd to remove the resolvent factor, not an unsupported assertion about varying full-pencil T. Gram ranks and rank-one sign ambiguity are only invoked when the pair Grams have actually been recovered. No assertion that all residual pencils have simple effective spectra or that all coordinate projection forms span. Retain on research, pending independent review and consolidation. General Kelly–Ulam remains open.
