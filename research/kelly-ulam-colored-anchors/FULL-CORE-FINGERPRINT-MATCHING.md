# Full-core fingerprints: marker-free pruning and completion matching

**27 December 2026 research checkpoint.** Partial results for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The general finite simple graph reconstruction conjecture remains open. Written self-audit only; no independent review, formal verification or priority claim. This extends [grouped exterior probes](GROUPED-SPECTRAL-PRUNING-PROBES.md) and [clean-card completion](CORE-COMPLETION-PRUNING-PROBES.md). It removes the need to recognize the missing root or classify pruned base graphs individually in the exterior cards.

## 1. Recover full fingerprints before selecting a completion

Retain the connected, nonempty 2-core B and exterior inventory hypotheses of those notes: at least three exterior vertices distributed over at least two sites, so the entire attached-forest inventory (including empty sites) and the maximum-raw-core exterior-card slice are intrinsic deck data. Forest types are rooted at their core attachment vertex; weight counts vertices outside the core. The full graph's generalized spectrum (adjacency and complement characteristic polynomials) is reconstructible by the classical characteristic-polynomial reconstruction theorem, applied also to the complement. Write its coronal as C_G(z) = 1^T (zI-A_G)^{-1} 1, determined by these two polynomials by the matrix determinant lemma.

For every nonempty whole forest type alpha select a fixed leaf-pruning child beta, of weight exactly one less. The lost and gained full forest types identify the corresponding multiset of exterior cards P = G - leaf. For each literal alpha site there are m(alpha,beta)>0 leaf deletions giving this child, a known number depending on the rooted forest type only. The selected leaf deletion produces no detached component and does not change the core. Divide multiplicities by m, after extracting the values described below. This slice includes all alpha sites of the **full graph**, not just of a chosen clean card.

For the unpruned graph let

$$
L_x(z)=((zI-A_G)^{-1})_{xx},\qquad
T_x(z)=((zI-A_G)^{-1}\mathbf1)_x
$$

at a core site x. These are equivalently the diagonal dressed-core resolvent and its application to the dressed ones vector, by forest Schur elimination. For a forest type gamma let h_gamma, ell_gamma and C_gamma denote its root coupling resolvent, root coupling to ones, and ordinary forest coronal (the core root is excluded). All three are zero for the empty forest; its characteristic polynomial is one. Put delta h = h_beta-h_alpha, delta ell = ell_beta-ell_alpha, delta C = C_beta-C_alpha.

Use the rank-one identities from the preceding note on the full graph instead of the base D. They give

$$
\frac{\phi_P}{\phi_G}
=\frac{\phi_\beta}{\phi_\alpha}(1-\delta h L_x),
$$

$$
C_P-C_G-\delta C
=\frac{\delta h\,T_x^2+2\delta\ell\,T_x+(\delta\ell)^2 L_x}
{1-\delta h L_x}.
$$

Both delta h and delta ell are strictly negative at sufficiently large positive real z: deleting a leaf removes walks from its branch attachment and removes closed walks passing through the leaf. All other walks survive. Thus the first equation uniquely gives the rational function L_x, and the second uniquely gives T_x among rational functions positive for sufficiently large real z. Indeed two roots T,T' would satisfy (T-T')(delta h(T+T')+2 delta ell)=0, and the second factor is strictly negative on that range. Existence follows from the actual resolvent. In particular one must solve the equations for each card occurrence as a *pair* of rational functions, not independently sort two numerical spectra.

**Marker-free fingerprint lemma.** The ordinary deck determines, for every nonempty forest type alpha, the multiset

$$
\mathcal F_\alpha=\{(L_x,T_x):x\in B,\ F_x=\alpha\}.
$$

No uniqueness of any tree or core vertex, and no alignment across cards, is required. The two identities show that every chosen leaf child gives the same multiset. This does not recover fingerprints on empty forest sites by pruning.

As a consequence, the same data determine the joint distribution of forest type and generalized spectrum of deletion of a core site, without knowing which individual unlabeled core-deletion card carries which tree. Specifically the characteristic polynomial and coronal of G-x are

$$
\phi_{G-x}=\phi_G L_x,\qquad
C_{G-x}=C_G-T_x^2/L_x.
$$

The first identity is the cofactor formula; the second follows by block matrix inversion isolating x. These determine the generalized spectrum of G-x. This gives a type-count table even when different ordinary cards have equal generalized spectra; it need not identify their isomorphism classes.

## 2. Remove the missing-root fingerprint without identifying that root in exterior cards

Fix any clean core-deletion card and its surviving core Q, retaining the definition that deletion leaves a raw core of order |B|-1. Let D contain exactly the components meeting Q. Its missing whole forest F is recovered from the ordinary deck and the inventory difference. Write A=A_Q, M=zI-A-diag(h_i), R=M^{-1}, w=1+(ell_i), U=Rw. Thus R and U come from D, not from any unknown completion.

The extension by a missing core vertex v with forest F and binary mask b on Q has dressed Schur matrix

$$
\widetilde M=
\begin{pmatrix}M&-b\\-b^T&z-h_F\end{pmatrix}.
$$

Put

$$
s=z-h_F-b^TRb,\qquad
V=\frac{1+\ell_F+b^TU}{s}.
$$

Both s,V are identically known for every compatible completion, not additional unknowns. The determinant quotient relative to the disjoint base J=D disjoint union F is s=phi_G/phi_J. Here F in J consists of all missing exterior vertices without their core root; its adjacency and attachment-to-root mask are known. Schur elimination gives s(C_G-C_J)=(1+ell_F+b^TU)^2. Take the unique rational square root with limit 1 at infinity, then divide by s to obtain V. In particular s~z and V~1/z; V is not identically zero.

Block inversion gives the full fingerprint of v as (1/s,V). If alpha=F and is nonempty, subtract *one occurrence* of this pair from the known multiset F_alpha. This is legitimate even if the same pair occurs at other sites. If alpha differs from F, subtract nothing. Consequently the surviving full fingerprints are known for every nonempty alpha, even if F repeats or coincides with a pruning child.

For surviving site x put r_b(x)=(Rb)_x. The same block inverse yields

$$
L_x=R_{xx}+r_b(x)^2/s,\qquad
T_x=U_x+V r_b(x).
$$

These formulas retain the relation between the two full fingerprints.

## 3. Unconditional type-aggregate probes

Even without matching the individual full fingerprints to sites, the preceding equations and the full pair multisets recover

$$
\sum_{x:F_x=\alpha} r_b(x)
=\frac{\sum_{(L,T)\in\mathcal F_\alpha^{\rm surv}} T-\sum_{x:F_x=\alpha} U_x}{V},
$$

$$
\sum_{x:F_x=\alpha} r_b(x)^2
=s\left(\sum_{(L,T)\in\mathcal F_\alpha^{\rm surv}} L-\sum_{x:F_x=\alpha}R_{xx}\right)
$$

for every nonempty surviving type. These are identities of rational functions, with repetitions counted exactly. For mask differences u=b-c any two compatible completions therefore have equal type sums and equal type sums of squares of the individual responses. The latter is **not** a sum of squares of the differences; it does not by itself force equality of the responses.

Let r=R u and Lcal be the space of constant real vectors q for which q^T r vanishes identically. It contains the indicator of every nonempty forest type. Since u^TU=0 from the full coronal quotient, w^Tr=0; subtracting all nonempty type contributions also puts the empty type indicator in Lcal. This produces the entire forest-type partition as unconditional aggregate probes, including F when present on surviving sites.

The finite-dimensional propagation in the preceding note now starts from this entire partition, without its exterior-card class-recognition hypothesis: if q and all its forest-type projections are already in the certified subspace, add Aq. This follows from M r=u, and q^T u=0 by the leading Laurent coefficient. If the resulting span is full then b=c. Alternatively, full rank of the Laurent-coefficient span of the known R(z)1_alpha for all types, augmented by the earlier degree and walk constraints, suffices. A unique-type surviving site gives a singleton probe even when its type is equal to F and originally occurred twice. If the available singleton probes zero-force Q, reconstruction follows.

## 4. Recover individual class multisets by a finite compatibility problem

Within each nonempty surviving type alpha, partition literal sites by their base pair (a,c)=(R_xx,U_x). This is the same spectral class partition characterized by rank-one pruning in the previous note. Give each class capacity equal to its number of sites. For each distinct observed full fingerprint pair (L,T), give it demand equal to its multiplicity after removal of the missing root. Put K=s V^2, a nonzero known rational function.

An observation can be assigned to a class only if the following exact identity and leading-term test hold:

$$
L=a+(T-c)^2/K,\qquad
\rho=(T-c)/V=\epsilon/z+O(z^{-2}),\quad \epsilon\in\{0,1\}.
$$

The rational function rho is the forced mask response whenever this assignment actually arises. The leading test is necessary because Rb=b/z+O(z^{-2}). Additional known restrictions (e.g. degree partition counts) may remove edges provided they are necessary for every compatible mask.

Build the bipartite graph of class vertices and distinct observed pair vertices using these edge tests. Seek nonnegative integer edge allocations with the prescribed class capacities and observation demands. Every actual completion gives such an allocation. The converse need not hold; the relaxation ignores simultaneous equations M r=b and further deck constraints.

- If feasible allocations are unique, or a specific class has the same incident allocations in every feasible allocation, then its exact response multiset is known: take rho for every assigned pair with the assigned multiplicity.
- A weaker sufficient condition for recovering an aggregate probe is that the sum of assigned rho is invariant over feasible allocations.
- If a positive-capacity class is a singleton with forced allocation, its individual rational response is known. Such singleton probes and type aggregates may be combined in the earlier zero-forcing and linear propagation criteria.
- If all nonempty sites are covered by forced response classes, the prior response-span/permutation alignment criterion applies whenever its additional coverage and span conditions hold. Empty sites are not silently assigned a full fingerprint.

These are deck-computable sufficient conditions and do not assume physical identification of any root in any exterior card. They apply to all completion masks simultaneously.

## 5. Sparse crossings and a forest criterion for forced matching

There is at most one distinct full fingerprint pair compatible with two distinct base classes in the same type. If their c functions agree, different a functions prohibit sharing any pair. If c_i != c_j, subtract the two quadratic identities to obtain the only possible crossing:

$$
T=\frac{c_i+c_j}{2}+\frac{K(a_i-a_j)}{2(c_i-c_j)},\qquad
L=a_i+(T-c_i)^2/K.
$$

Thus the compatibility graph has no four-cycle on two distinct classes and two distinct observed pairs. This conclusion refers to distinct values with capacities, not to artificially replicated observation vertices. The arithmetic and leading-term tests can reject this unique crossing.

For example, a_i=1/z+deg_D(i)/z^3+O(z^-4) and c_i=1/z+deg_D(i)/z^2+O(z^-3) because they are the original full D adjacency resolvent entries restricted to core sites. For an actual compatible full fingerprint, T-c_i and T-c_j have leading z^-2 coefficients in {0,1} by V~1/z. Accordingly base degree differences of magnitude at least two prohibit a common observation. If c_i-c_j first differs at order z^-k and a_i-a_j is nonzero first at z^-l, then a common pair requires l>=k+1: K~1/z, and T-(c_i+c_j)/2=O(z^-2). If a_i=a_j and c_i != c_j the only possible T is their midpoint, which can also fail integral Laurent coefficients or the binary leading test. None of these exclusions is claimed sufficient for compatibility.

If the retained bipartite graph is a forest, integer allocations are unique. For two feasible allocations their edgewise difference has zero sum at every vertex; a leaf forces its edge difference zero. Iteratively remove leaves to obtain zero difference everywhere. More generally edges outside the cyclic subgraph carry uniquely fixed multiplicities by the same balance argument (every bridge is fixed by summing signed balances on one side). Thus even non-unique compatibility may give some forced individual or aggregate probes. Since four-cycles are absent, a nontrivial allocation ambiguity requires a cycle of length at least six, involving at least three distinct base classes and three distinct observation values. In particular, for every nonempty type having at most two base spectral classes, its full class response multisets are always recoverable by this construction, including when it is the restored root's type. No marker or class-recognition condition is needed. This last conclusion does not presume that each class has only one site.

## 6. Scope and audit

The generalized spectra are obtained by classical Tutte characteristic-polynomial reconstruction, including the complement. The bordered and rank-one resolvent identities use standard techniques; see [Wang–Wen–Guo (2025), final paper, Theorem 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/), for the related rooted generalized cospectrality framework, and [Godsil, Controllable Subsets in Graphs](https://arxiv.org/abs/1010.3231) for walk-space techniques. Zero forcing is classical; see [AIM Minimum Rank Work Group](https://doi.org/10.1016/j.laa.2007.10.009). Earlier separable-graph and limb reconstruction overlap is documented in the previous notes. Direct searches on 27 December for polynomial/spectral reconstruction, rooted generalized cospectrality, pendant pruning, and formal repositories did not locate this precise marker-free typed fingerprint/completion reduction. [Zinchenko arXiv:2611.13728v1](https://arxiv.org/html/2611.13728v1) addresses exactly two card types, not the general conjecture or the two *base spectral classes within one forest type* criterion here. [Schlesinger's Lean reconstruction project](https://github.com/SamuelSchlesinger/reconstruction-conjecture/blob/main/README.md) explicitly leaves general reconstruction open. Bounded comparison only; attribution and priority remain unsettled.

Self-audit: all multiplicity divisions occur within a weight-one forest-pruning transition; no missing core vertex is identified by an unverified marker. Full fingerprint extraction uses strictly signed rational functions at infinity, not spectral numerical matching. The missing root is removed by multiset subtraction after extraction, not by deleting a physical site from unlabeled cards. The Schur complement normalization fixes the square-root sign and defines the same s,V for every candidate. Every actual completion gives a capacitated allocation, but arbitrary feasible allocations need not represent a graph. The no-four-cycle argument uses distinct pair values; leaf elimination remains valid with capacities. Type sums of squares are not sums of squared differences. Empty sites enter only through the unpruned coronal aggregate. All uniqueness conclusions require the stated span, zero-forcing, automorphism or allocation conditions; no general conjecture resolution, new main publication or independent review is claimed.
