# Reverse exterior pruning: column probes without a clean core card

**27 December 2026 research checkpoint.** Partial progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), not a solution of the general conjecture. Written self-audit only; no independent review, formalization or priority claim. The method requires the exterior inventory hypotheses but removes the requirement that any core-vertex deletion be clean.

## 1. Refine typed full fingerprints by bare-core orbits

Let G be connected with nonempty raw 2-core B and e>=3 exterior vertices at at least two core sites, under the hypotheses of [full-core fingerprint matching](FULL-CORE-FINGERPRINT-MATCHING.md) and [empty-type completion](EMPTY-TYPE-FINGERPRINT-COMPLETION.md). In particular B and all exterior-card occurrences are intrinsic deck data. A whole attached forest at a core site excludes the core root in its vertex weight. The maximum attached-forest weight is less than e.

For each orbit O of Aut(B), the whole-forest histogram at sites of O is reconstructible by the earlier exterior inventory inversion. Briefly, the number of occurrences of type F in O in the exterior cards, summed over all e cards, is

$$
(e-w(F))n_{O,F}+\sum_{w(J)>w(F)}m(J,F)n_{O,J}.
$$

Here m(J,F) counts the exterior vertices of rooted forest J whose deletion leaves rooted attached type F, disregarding any detached components. A site unaffected by deletion contributes e-w(F) occurrences per original F site; a changed site has strictly decreased attached weight. Solve in decreasing weight, since w(F)<e. Orbit labels are unambiguous in every exterior card: its raw 2-core is isomorphic to B and any two such isomorphisms differ by an automorphism of B. The inversion also includes the empty type.

For a fixed nonempty alpha and its weight-one leaf child beta, an exterior card displaying the lost type alpha and gained beta in a single orbit O thus identifies both the transition and the orbit. A deletion in a rooted forest that loses attached weight exactly one disconnects no other vertex from the root, so the deleted exterior vertex is a leaf. Each alpha site contributes the same known positive leaf multiplicity. The full-fingerprint extraction of the preceding notes, applied to this finer slice and divided by that multiplicity, recovers

$$
\mathcal F_{O,\alpha}=\{(L_x,T_x):x\in O,\ F_x=\alpha\}.
$$

For all empty sites taken together, subtract the union of nonempty labeled fingerprint multisets from the full core fingerprint multiset, as in the empty-type note. We do NOT assert separate empty fingerprints for each bare-core orbit, since core-deletion spectra need not identify their bare-core orbit.

Use the following label partition on core vertices: nonempty sites have label (O,alpha); all empty sites have one common label. This is a full partition refining their forest types. All of its full G fingerprint multisets are now known, including shared pair values with their exact multiplicities.

## 2. A single exterior card determines the changed-root pair

Choose any actual exterior leaf card P in a known transition alpha -> beta at orbit O. Regard P as a fixed literal decorated core B. Its ordinary graph is known; no selected core-deletion card is required, nor does B minus any vertex have to have minimum degree two.

Every ordinary deck mate of G also contains this card, displays the same inventory change, and can be obtained by restoring alpha at some beta site x in O in P. The site may be an empty site when beta is empty. Replacing the full rooted forest beta by alpha suffices: all ways of adding the detached leaf that produce the known rooted type alpha yield the same rooted forest up to isomorphism. The other sites and bare core are unchanged.

Write A=A_B, H(z)=diag(h_i(z)), R=(zI-A-H)^{-1}, U=R(1+ell), computed on P. Let d=h_alpha-h_beta and f=ell_alpha-ell_beta, strictly positive for all sufficiently large positive real z by the removed-walk expansion. The determinant and coronal change on restoring alpha at x give

$$
\frac{\phi_G}{\phi_P}
=\frac{\phi_\alpha}{\phi_\beta}(1-d R_{xx}),
$$

$$
C_G-C_P-(C_\alpha-C_\beta)
=\frac{d U_x^2+2f U_x+f^2R_{xx}}{1-d R_{xx}}.
$$

The forest polynomials/coronals here exclude the core root. The characteristic polynomials and coronals of G are known from its reconstructible generalized spectrum. Thus the determinant equation gives a single possible a=R_xx, and the second fixes c=U_x among rational functions positive for large positive z (subtract two roots and use d,f>0). These two functions are known directly from the unrooted card P and ordinary deck.

The initial candidate set S comprises literal beta sites in O with (R_xx,U_x)=(a,c). It is nonempty because the actual site belongs to it. If S is one orbit under the decorated core automorphisms of P, G is reconstructible. This already refines the purely inventory-based absent-child criterion when beta repeats. Such one-root spectral tests use classical bordered resolvent algebra and are not asserted new by themselves.

## 3. Full typed fingerprints give column profiles without aligning sites

Define

$$
g=\frac{d}{1-da},\qquad k=\frac{f+dc}{1-da}.
$$

Both are nonzero rational functions, positive for sufficiently large positive z. Put rho_x(y)=R_yx, the entire dressed resolvent column at the unknown changed root. By the elementary rank-one inverse formula, the full G fingerprints at all core sites y satisfy

$$
L_y=R_{yy}+g\,\rho_x(y)^2,\qquad
T_y=U_y+k\,\rho_x(y).
$$

In particular the full G fingerprint at x is the fixed pair (a+g a^2,c+k a), independent of the candidate x in S.

The label of x changes from the source beta label (O,beta), or the global empty label if beta is empty, to the target label (O,alpha). Every other site's label is unchanged. In the full G label multiset remove one occurrence of the known restored-root pair from its target label. On the P side remove one occurrence of the known base pair (a,c) from the source beta label. These operations are on full pairs and count multiplicities. For each label gamma we now have equally large multisets of base and full pairs corresponding to exactly the unchanged gamma sites. No matching between the individual sites has yet been assumed.

Denote these multisets by B_gamma and F_gamma. Summing the identities yields exact data for all label classes:

$$
\sum_{y\in \gamma(P),\,y\ne x}\rho_x(y)=
\frac{\sum_{(L,T)\in F_\gamma}T-\sum_{(a',c')\in B_\gamma}c'}{k},
$$

$$
\sum_{y\in \gamma(P),\,y\ne x}\rho_x(y)^2=
\frac{\sum_{(L,T)\in F_\gamma}L-\sum_{(a',c')\in B_\gamma}a'}{g}.
$$

For the source beta label add a and a^2, respectively, to recover the complete class sums including x. For every other label no correction is needed. This proves:

**Reverse-pruning column lemma.** From one ordinary exterior leaf card and the ordinary deck, the changed root's resolvent column has known sums and sums of squares on every source label class, even when the changed site cannot be identified individually. The label classes may be the orbit-refined nonempty labels and global empty label above, or simply entire forest types.

In particular this gives the finite test

$$
x\longmapsto
\left((R_{xx},U_x),\
(\mathbf1_\gamma^TR e_x)_\gamma,\
\left(\sum_{y\in\gamma(P)}R_{yx}^2\right)_\gamma\right).
$$

Keep only sites of S having the observed exact rational profile. If this filtered set lies in one Aut(P) orbit, reconstruction follows. Equal sums of squares for two candidates do not imply a zero sum of squared differences. This test is stronger than using the root pair alone, and does not require the base graph to have an invertible all-ones walk matrix.

## 4. A transverse-rank theorem specialized to a single changed root

Let E be the subspace of vectors constant on the source label classes of P, W=E-perp, and C=P_E A|_W. For two candidate roots x,t passing the observed class-sum tests of section 3, both belong to the same beta label (and orbit O). Let u=e_x-e_t and r=R u. Then u and r are in W; H preserves W and E. Project M r=u onto E as in the [class-transverse-rank theorem](CLASS-TRANSVERSE-RANK-OBSTRUCTION.md) to find

$$
r(z)\in \ker(C),\qquad u\in\ker(C).
$$

If C has zero nullity, no two distinct candidates can survive. If its nullity is one, a nonzero difference satisfies r=lambda u. Laurent comparison forces Au=theta u. Here u is automatically a two-site signed vector; the larger balanced-eigenmodule obstruction from arbitrary binary masks cannot occur. For every other vertex k it follows that A_kx=A_kt. Hence swapping x,t is an automorphism of B; they carry the same whole forest beta, so it extends to P, and then to an isomorphism of the two restored graphs.

**No-clean-card reconstruction theorem.** Under the stated exterior inventory hypotheses, if any exterior leaf card has label-transverse nullity at most one, G is reconstructible. More generally use any partition refining whole forest types whose complete response sums are known and whose class containing the changed root is common to all candidates. Nullity can be larger if every two-site vector e_x-e_t in ker C for x,t in S is a twin difference (the two corresponding core adjacency rows agree outside x,t). This last condition is a direct test on pairs of candidate sites, not a rank condition or enumerating all binary masks.

The theorem also holds if the known probe indicators' Laurent response span, together with root candidate restrictions, separates the two-site differences. E.g. for each label gamma its known vector R(z)1_gamma imposes all real Laurent coefficient dot products with u. For singleton label classes these give individual r coordinates identically zero. If the singleton probes zero-force B, propagation using M r=u and the leading coefficient u proves r=0 and thus identifies the unique changed root. This remains valid with the rational diagonal potentials: at a zero coordinate r_i(z)=0 one has u_i=0, and the row equation reduces to the sum of neighbor responses being zero.

This theorem uses the actual leaf card P, whose bare core is B itself; it is applicable regardless of whether a clean core-deletion vertex exists. Its rank condition is restricted and not claimed automatic.

## 5. Class-resolved column multisets

As in [full-core fingerprint matching](FULL-CORE-FINGERPRINT-MATCHING.md), further partition each source label class by its known base pair (a_i,c_i)=(R_ii,U_i). Remove one occurrence at the changed-root class and remove the known restored-root pair from the target label in the full data. Within each remaining label match base classes of given capacity to distinct full pairs of given demand by necessary compatibility edges

$$
L=a_i+\frac{g}{k^2}(T-c_i)^2,\qquad
\rho=\frac{T-c_i}{k}.
$$

All unchanged sites have rho=O(z^-2) with nonnegative coefficients in their Laurent expansion at infinity (they are distinct from the changed root and represent full graph walk counts). This is an extra necessary test in place of the binary-leading test of arbitrary mask responses. Its rational coefficients may be checked as needed; one need not decide positivity of infinitely many coefficients to use the identity.

The same subtraction of two parabolas proves that two distinct base classes share at most one distinct full pair. Thus no four-cycle can occur in the compatibility graph; if it is a forest, integer allocations are unique by leaf elimination. In particular this holds whenever a remaining label has at most two base classes. For any forced class recover its full rational response multiset by rho=(T-c_i)/k. Reinsert the changed-root response a into its base class. This yields further exact aggregate probes for section 4, and all known singleton classes can be used for zero forcing. Ambiguous allocations may be retained without assigning false individual site labels.

If all allocations are forced, a matching permutation P0 between two candidate columns preserves every forest type and base spectral class. It maps one column to the other, and the leading coefficient 1/z at only the changed root forces P0 e_x=e_t. It fixes U and commutes with H. Subtract the two Schur equations to obtain (AP0-P0 A)R e_x=0 and (AP0-P0 A)U=0. Hence the earlier response-span sufficient condition, if applicable to this single column and U, proves that P0 is a true core automorphism. No general conclusion of automorphism follows from multiset agreement alone.

## 6. Prior art and audit

[Annweiler (2019), Theorem 2.7, Corollary 2.9 and Theorem 2.12](https://publications.rwth-aachen.de/record/771369/files/771369.pdf) establish limb reconstruction and absent-descendant/trackable trunk-orbit criteria. The known absent-child situation must not be claimed as new. [Bondy (1969)](https://msp.org/pjm/1969/31-2/pjm-v31-n2-p02-s.pdf) treats separable graphs without pendant vertices and important positive cases with them. [Vince–Yang (1996)](https://people.clas.ufl.edu/avince/files/Reconstruction.pdf) work with branches and the pruned center. [Wang–Wen–Guo (2025), Theorem 3 and Theorem 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) give the general rooted generalized cospectrality and almost-controllable card framework. The use of basic determinant, coronal and transfer formulas here is classical. Direct 27 December primary-source searches did not locate the specific orbit-refined typed fingerprint sum-of-columns extraction and nullity-one sufficiency for exterior repairs. This is a bounded prior-art comparison, not an assertion of priority or disjointness from all known classes. The general conjecture remains open.

Audit: the orbit refinement relies on the exterior card preserving the *whole raw core*, not on identifying a single original literal site. The triangular inversion coefficient is positive for each possible type. The pruning of weight one is necessarily an exterior leaf deletion. Full label multisets are known even for empty sites globally; separate empty orbit fingerprints are not assumed. Positive delta functions and U fix the quadratic branch; determinant fixes a. Both subtraction operations remove one full pair rather than two unrelated marginal values. The restored site changes label, so the response correction is applied to its source beta label, not the target alpha label. The transverse projection uses an actual partition refining potentials, and the nullity-one obstruction is necessarily two-site here because exactly one changed root is being selected. Twin transpositions preserve whole rooted forests, not just their spectral couplings. Class matching is only a relaxation, with uniqueness required for extracting class responses and no implied graph automorphism absent the stated extra test. No independent review or main publication; this remains partial research on Kelly–Ulam.
