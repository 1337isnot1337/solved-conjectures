# Grouped exterior probes: response multisets and colored completion criteria

**Research checkpoint, 27 December 2026.** Partial progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), not a resolution of the general conjecture. Written self-audit by Lyra; no independent review, formal verification, or priority claim. This strengthens the [clean-card zero-forcing argument](CORE-COMPLETION-PRUNING-PROBES.md) by allowing repeated forest tags and retaining multiset-valued responses when individual probes cannot be aligned.

## 1. Intrinsic matching of groups of pruning cards

Use the hypotheses and notation of the previous clean-card checkpoint. In particular G is connected, its nonempty 2-core B is common to every ordinary deck mate, it has at least three exterior vertices at at least two core sites, and a selected clean card has raw core Q of order |B|-1. The fixed graph D consists of components meeting Q. The missing whole rooted forest F is recovered from the exact global attached-forest inventory, including empty sites. Every graph matching this clean card is obtained by restoring one core vertex with F and its binary neighbor vector b on Q. The common full bare core is B.

Fix a nonempty forest type alpha occurring at one or more literal sites of D, with alpha different from F. Choose a leaf-pruning transition alpha -> beta of weight decrease exactly one. At each site x of type alpha write D^(x) for D after this fixed rooted forest replacement. The multiset of full exterior cards with this ordered transition is recognized by maximum raw core order and the unique lost and gained forest types. Each possible site x contributes the same positive number m(alpha,beta) of cards, equal to the number of leaf deletions of that rooted forest producing beta. Because alpha differs from F, all changed sites lie among the surviving sites of Q. Detached exterior components do not arise from these weight-one changes.

Partition the alpha sites into classes C according to the isomorphism type of D^(x), or more coarsely according to its generalized spectrum (the characteristic polynomials of the graph and its complement). The partition only uses D, alpha and beta.

**Recognizability condition.** For each full graph P in the selected exterior card slice, inspect all its raw-core vertices carrying F whose bare-core deletion is clean. For each, delete it, take the components meeting the remaining raw core, and compare the result with the known classes of D^(x) using the chosen equivalence (isomorphism or generalized spectrum). Keep only matches to these classes. Require that exactly one CLASS occurs among the matches for every P. This condition is testable directly from the full exterior cards and D; it does not require knowing a neighbor mask.

Indeed the genuinely missing core vertex in any full completion is one of the inspected sites, its forest has not changed, and its deletion produces D^(x) in the corresponding class. Thus the test assigns every P to the correct group for every candidate completion. Multiple qualifying deleted roots do not matter if they all yield the same class.

A simple sufficient condition for this test is that F occurs exactly once in the original global inventory and that beta differs from F. The restored core vertex is then unique by its forest type in every P. The argument also works if that vertex is uniquely identifiable by type within a known common core orbit, provided the pruning does not destroy or duplicate its identification there. The explicit class test avoids assuming such an orbit alignment.

After sorting by class, divide all card multiplicities by the common m(alpha,beta). We obtain a known multiset of generalized spectra of the full pruned graphs corresponding to sites x in each C, counted once per literal site. This conclusion is weaker than identifying each site; that weaker information will be enough.

## 2. Exact spectral equivalence of pruning bases

Write A=A_Q, and for the rooted forest at site i set h_i(z)=a_i^T R_i(z)a_i, ell_i(z)=a_i^T R_i(z)1, where a_i is its root-attachment mask, R_i is its forest adjacency resolvent, and both functions are zero for the empty forest. Put

```math
M(z)=zI-A-\operatorname{diag}(h_i(z)),
\quad R(z)=M(z)^{-1},
\quad w(z)=\mathbf1+(\ell_i(z))_i,
\quad U(z)=R(z)w(z).
```


These are all determined by D. As before U is the core restriction of the decorated graph's all-ones resolvent. The full coronal has the Schur complement representation

```math
C_D(z)=C_{\rm ext}(z)+w(z)^T R(z) w(z),
```


where C_ext is the sum of the separate attached forest coronals.

Let delta h=h_beta-h_alpha and delta ell=ell_beta-ell_alpha. Both are strictly negative for sufficiently large positive real z. For delta ell this follows from removal of a walk from an attachment branch root to the removed leaf; for delta h there is a removed closed walk from that root out to the leaf and back. If the removed leaf is itself the root of a singleton branch, the removed zero-step walk already gives strictness in both expressions. The remaining walks are present in the old forest, so no cancellation is possible in these positive convergent series. In particular neither rational function is identically zero.

Replacing alpha by beta at x changes only one diagonal term of M and one entry of w. Write R_xx=R(z)_{xx} and U_x=U(z)_x. The block determinant formula and rank-one inverse update give

```math
\frac{\phi_{D^{(x)}}(z)}{\phi_D(z)}
=\frac{\phi_\beta(z)}{\phi_\alpha(z)}(1-\delta h\,R_{xx}),
```


and

```math
C_{D^{(x)}}-C_D-\delta C_{\rm ext}
=\frac{\delta h\, U_x^2+2\delta\ell\,U_x+
                (\delta\ell)^2 R_{xx}}
       {1-\delta h\,R_{xx}} .
```


Here delta C_ext is the forest coronal change, common to every x in the alpha class. Empty forest characteristic polynomial means one. For the second identity expand the new quadratic form of w+delta ell e_x against the rank-one updated R; combine over the common denominator. No eigenvalue simplicity is used.

**Fingerprint lemma.** Two sites x,y of the same full type alpha give generalized-cospectral D^(x),D^(y) if and only if

```math
R_{xx}(z)=R_{yy}(z),\qquad U_x(z)=U_y(z).
```


The determinant identity first recovers R_xx since delta h is nonzero. With the equal denominator, equality of coronals implies

```math
(U_x-U_y)\big(\delta h(U_x+U_y)+2\delta\ell\big)=0.
```


The second factor is strictly negative for large positive z, using U_x,U_y positive by the all-ones resolvent. Thus U_x=U_y as rational functions. Conversely the two displayed identities determine the common characteristic polynomial and coronal, which determine the complement characteristic polynomial by the determinant lemma. This proves the equivalence.

In particular the spectral partition of alpha sites does not depend on WHICH leaf-pruning child beta is used. Using multiple different children can refine the isomorphism partition or help the recognizability test in section 1, but it does not split a class having the same pair of rational fingerprints.

The perturbed core resolvent column applied to ones satisfies

```math
U^{(x)}-U=k_x R e_x,\qquad
k_x=\frac{\delta\ell+\delta h\,U_x}{1-\delta h\,R_{xx}}.
```


This follows either by subtracting the two Schur systems or by the rank-one inverse formula. The scalar is nonzero by the same positivity check. By the fingerprint lemma it is IDENTICAL, as a rational function, for every x within any class C of section 1, even when that class was defined only by generalized spectrum. This constancy is stronger than having an arbitrary collection of weighted group probes.

## 3. Recover the full multiset of mask response functions per class

For a full completion with neighbor vector b, define its dressed response

```math
r_b(z)=R(z)b.
```


A full pruning graph at x is the one-vertex extension of D^(x) disjoint union F, with the same unknown mask b on the surviving core and known forest attachment mask on F. The full generalized spectrum of this graph is available in the grouped slice of section 1.

For any fixed one-vertex extension base J and unknown mask a the two block identities from the preceding checkpoint recover the scalar 1^T R_J a from the generalized spectrum of the extension and the generalized spectrum of J: obtain the determinant quotient s and then the unique rational square root of s(C_extension-C_J) with limit one at infinity. Subtract one. Both base spectra are common for every x in one C, even when the base graphs are only generalized cospectral. Subtract also the fixed contribution from F. Thus the known data recover, for each class C, the following multiset of rational functions, not merely their average:

```math
\left\{b^T U^{(x)}(z):x\in C\right\}.
```


The full G generalized spectrum, obtained from the ordinary deck, similarly recovers b^T U(z) using the fixed unpruned base D disjoint union F. Since k_C is the same nonzero scalar in the perturbation formula for every site of C, subtract b^T U from every multiset element and divide by k_C. We have proved:

**Response-multiset lemma.** Under the class recognizability test, the ordinary deck determines

```math
\mathcal R_C(b)=\{(R(z)b)_x:x\in C\}
```


for every recognized pruning class C.

This recovers whole rational functions up to permutations inside the class. Recovering their values as an unordered list at just one numerical z would not suffice for later arguments. The rational square-root branch at infinity is fixed separately for each original card occurrence, so there is no unjustified pairing of spectral signs or of the different probe sites.

In particular, for any two full ordinary deck mates aligned on the same clean card, their response multisets on each recognized C agree. Put u=b-c and r=R u. Then

```math
\sum_{x\in C}r_x(z)=0\quad\text{for every recognized }C .
```


For singleton C we recover individual r_x=0, even when the original alpha occurs many times in D. Consequently the earlier zero-forcing theorem extends directly if singleton classes obtained from any recognizable pruning transitions contain a zero-forcing set of Q. These singleton classes may arise from D^(x) being distinguishable after pruning, rather than from alpha being a unique original tag.

More generally the Laurent coefficient span of R(z)1_C, together with the bare and decorated walk spaces and degree partitions of the previous checkpoint, must annihilate u. Full rank of this known span, or its ternary-vector/leverage criterion, suffices for uniqueness of the missing-neighbor mask.

## 4. A constant-vector propagation rule for aggregate probes

Define L to be the subspace of constant real vectors q on Q such that q^T r(z)=0 identically for the difference of two putative completions. Its known initial vectors include all 1_C from section 3. By the leading Laurent coefficient of R(z), every q in L also has q^T u=0.

For each full forest type alpha in D let P_alpha denote the diagonal projector on its sites. The equation M r=u implies that if q is known to lie in L and all its forest-type projections P_alpha q are also known to lie in L, then Aq lies in L:

```math
q^T A r=zq^T r-q^T u-\sum_\alpha h_\alpha(z)
                        (P_\alpha q)^T r=0.
```


This produces an explicit iterative finite-dimensional certificate: start with the span of the recognized class indicators, and add Aq whenever q and every type projection of q belong to the current span. Each enlargement preserves the stated annihilation. In particular each q supported in a single forest type can be propagated through A. If the resulting subspace is all of the core-coordinate space, u=0. This rule is only sufficient; one cannot automatically project any known vector onto types without verifying those components are already in the span.

One additional initial vector may be available. The unpruned measurement u^T U=0, using R symmetric, is w(z)^T r=0. If the recognized classes cover all nonempty forest sites, their indicator sums include every nonempty type's indicator. Subtract their contributions from w^T r to obtain the sum on empty forest sites, so the empty-type class indicator also lies in L. This does not require pruning an empty forest. The usual zero-forcing propagation of individual sites follows as a special case of the rule: for q=e_i known with all but one of its neighbor coordinate vectors already known, Aq minus those neighbors is the remaining e_j.

The measure used here is the unweighted sum of responses in a class. One must not assume each coordinate of r vanishes simply because its class sum does.

## 5. Permutation alignment from the full response multisets

Retain the complete data of section 3, rather than only sums. Assume the surviving core is covered by a partition into recognized pruning classes, each within one forest type (one can select compatible classes from several different pruning transitions). This condition in particular requires every included site to have a nonempty forest; no implicit probe at an empty site is assumed.

If two candidate masks b,c have equal decks, choose a permutation matrix P preserving each class and matching their rational response functions, so

```math
r_c(z)=P r_b(z).
```


The leading Laurent coefficients give c=P b. Since P preserves forest types it commutes with the diagonal matrix of h_i(z) and fixes w(z). We also know P U(z)=U(z): fingerprint equality makes U constant on every chosen class. Comparing the two Schur equations gives

```math
(AP-PA)r_b(z)=0,\qquad (AP-PA)U(z)=0.
```


For the first identity use M r_c=c=P b=P M r_b and the commutation of P with the diagonal part of M. For the second use M U=w, P U=U and P w=w.

**Response-span criterion.** If the constant real span of the Laurent coefficient vectors of r_b(z) and U(z) fills the core-coordinate space for the actual mask b, then P commutes with A, so it is a core automorphism preserving all complete forest types. It extends to D and to the restored full graph (send the new root to itself and its attached F identically). Thus G is reconstructible.

This is a different sufficient condition from requiring the aggregate probes alone to have full rank: the actual missing-neighbor mask may provide separating response directions even when the group averages are very symmetric. The condition can be stated on the graph being reconstructed, or verified by finding a compatible candidate mask with full response span. It does not assert that every mask is controllable.

Another sufficient condition without the span test is that the entire product of permutation groups on the recognized classes acts by automorphisms of D. For example disjoint classes consisting of genuinely interchangeable twin sites with the same forests have this property. In that case the coordinatewise response matching is already an allowed graph isomorphism. In general, equality of the separate response multisets does not authorize independent class permutations as graph isomorphisms; the above commutator argument, or a group condition such as this, is needed.

## 6. Example separating the ordinary-decoder hypotheses

For an illustration, take Q=C_8 with sites 0,...,7 cyclically. Add a core vertex v joined to sites 0,2,4,6, obtaining B. The core is irregular, has a dihedral subgroup on the alternating cycle, and deletion of v is clean. Attach three leaves at v (missing F), a single leaf at each of sites 0 and 1 (repeated alpha), and two leaves at site 3; all other sites have empty forests. The forest F is globally unique. The original alpha occurs twice and hence is not individually probeable under the earlier unique-type rule.

For alpha -> empty, the two resulting D^(x) graphs have the unique two-leaf site 3 and the remaining one-leaf site 1 or 0. Their cyclic distances are two and three, respectively, so those graphs are not isomorphic. The unique F in every such exterior card allows the class-recognition test, and the two alpha sites become individually identified singleton classes even though their original forests coincide. They form an adjacent pair, hence a zero-forcing set of the cycle. The new theorem applies. The earlier unique-type criterion sees only the two-leaf site in D, which is not a zero-forcing set of C_8. The bare core alone also has several spoke masks on Q, deemed equivalent by the uncolored cycle automorphism group; one cannot assume those automorphisms preserve the attached forests.

This illustration demonstrates a strict enlargement of the selected-card sufficient hypotheses. It is not a claim that this finite graph or its larger family was previously unresolved; other classical reconstruction methods or other card choices may also apply.

## 7. Prior art and audit

- [Wang–Wen–Guo (2025), A Characterization of Generalized Cospectrality of Rooted Graphs with Applications in Graph Reconstruction](https://doi.org/10.37236/13610), [final paper](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/), Theorem 3 and its proof, supply the classical regular-orthogonal and bordered resolvent background. The determinant and coronal formulas here are elementary Schur and rank-one identities, not claimed new in isolation.
- [Godsil, Controllable Subsets in Graphs](https://arxiv.org/abs/1010.3231), all-ones and subset walk spaces; [AIM Minimum Rank Work Group (2008)](https://doi.org/10.1016/j.laa.2007.10.009) and [Monshizadeh–Zhang–Camlibel (2014)](https://arxiv.org/pdf/1403.4868), classical zero forcing and structural controllability. Colored and aggregate control rules are an established independent topic; this note only asserts its specific propagation identity for the known rational diagonal forest potentials.
- [Bondy (1969)](https://msp.org/pjm/1969/31-2/pjm-v31-n2-p02-s.pdf), [Annweiler (2019)](https://publications.rwth-aachen.de/record/771369/files/771369.pdf), and [Krishnamoorthy–Parthasarathy (1981)](https://doi.org/10.1017/S1446788700017201) concern earlier separable-graph, limb and pruned-center classes. See the preceding checkpoints for exact overlaps; no claim of novelty for known sufficient cases.
- Direct 27 December searches of rooted generalized spectra, pendant-tree attachments, grouped reconstruction probes and zero forcing found closely related spectral and control literature, but did not locate this exact exterior slice matching and response-multiset reduction. This is a bounded prior-art comparison, not a proof of priority, and no accepted general resolution was found.

Audit: lost/gained full forest types identify a leaf-pruning transition by exact histograms, with a common known multiplicity. The class recognizability test includes the actual restored root but does not assume its literal identity in different cards. The fingerprint uses both characteristic polynomial and coronal, not ordinary spectrum alone; positivity rules out the quadratic's wrong branch. The probe response scalar is common and nonzero within each class. Recovering a multiset of rational functions is stronger than a numeric spectrum pairing and uses the unique normalized rational square root for every card. Aggregate sums do not imply individual zeros; both the linear-subspace and class-permutation arguments state their extra hypotheses explicitly. This is still restricted to clean cards and recognizable pruning classes. No general Kelly–Ulam resolution, independent review, main promotion or formal verification.
