# Full hidden transfer from the card derivative

**27 December 2026 research checkpoint, [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** This strengthens [clean hidden-card response tomography](CLEAN-HIDDEN-CARD-RESPONSE.md): with the complete clean hidden subdeck and persistent boundary labels, the full hidden transfer need not be extracted by exterior-leaf perturbations in advance. A partial result, not general Kelly–Ulam. No independent review or formal verification.

## 1. Exact subdeck statement

Let A be the adjacency matrix of an m-vertex simple graph (m>=3), and W a matrix with m columns whose rows are binary observations, including a distinguished last row of all ones. For each v delete row/column v from A and column v from W. Suppose the multiset of pairs (A_{-v},W_{-v}), up to a common permutation of the surviving hidden coordinates in each pair, is given; original observation row labels are retained. There is no supplied correspondence between hidden vertices of different cards. The pairs give

```math
p_v(z)=\det(zI-A_{-v}),\quad
F_v(z)=W_{-v}(zI-A_{-v})^{-1}W_{-v}^T.
```

We prove that these determine the entire matrix rational function

```math
F(z)=W(zI-A)^{-1}W^T
```

and all its deleted-coordinate response columns as a paired multiset. Indeed the proof uses only p_v,F_v and the characteristic polynomials of the complements of A_{-v}, with the pairing from each card. It requires neither independent incidence rows nor saturation of the walk lattice.

In the ordinary graph-reconstruction application, use the same bare-core/forest notation as the preceding note. Require that the raw bare-core order and exterior inventory are already recognized, all nonempty sites X retain distinct recognizable forest types, and every hidden Y deletion is clean. The card recognition argument of section 1 of that note then supplies exactly this labeled subdeck, with A=A(B[Y]), W=[N;1_Y^T]. The undecorated subgraph on X and its attached forests are present unchanged in any of these cards. Under these recognition hypotheses we do not additionally require forward perturbation tomography, pairwise fingerprint matching, or a unique pruned-response allocation for the full graph. We make no claim that the clean recognition and labeling hypotheses hold for all ordinary decks.

## 2. A differential identity recovers every nonconstant coefficient

Let E=(zI-A)^{-1}, p=det(zI-A), and use q for the index of the distinguished ones row. From the hidden ordinary subdeck, or from its paired polynomial/complement deck by [Hagos 2000, Theorem 3.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/), p and the characteristic polynomial p_bar of the hidden complement are known. The determinant lemma gives the full coronal

```math
F_{qq}(z)=\frac{(-1)^m p_{\rm bar}(-z-1)}{p(z)}-1.
```

Here det((z+1)I+A_bar)=det(zI-A+J), which checks the sign and shift. Thus H_{qq} is known for H=pF.

The entire H matrix is a polynomial of degree at most m-1, since H=W adj(zI-A)W^T. The diagonal cofactor gives E_{vv}=p_v/p. As in the preceding note, write b_v=WEe_v. Then F-F_v=b_v b_v^T/E_{vv}. Multiplying by p_v and summing over all m cards gives

```math
\begin{aligned}
\sum_v p_v F_v
&=p'F-p\sum_v b_v b_v^T\\
&=p'F-pWE^2W^T=(pF)' .
\end{aligned}
```

The first equality uses the determinant derivative p'=sum_v p_v, and the last equality uses E'=-E^2. All terms are exact rational functions; cancellations leave a polynomial. Consequently the cards determine H_0, the polynomial antiderivative of sum_v p_v F_v with zero constant. The actual H is H_0+C for a constant symmetric matrix C.

This identity alone does not determine C. Its last diagonal entry is known by the coronal. The remaining entries are resolved using the rank-one identities from the individual cards, rather than by assuming a spanning-walk count is available.

## 3. Rank-one constraints determine the missing constant matrix

For each supplied card compute

```math
R_v^0=H_0-pF_v,\qquad
d_v=H_{qq}-p(F_v)_{qq}.
```

The true R_v=H-pF_v=R_v^0+C equals p b_v b_v^T/E_{vv}, hence is rank one. Since b_v has leading coefficient W e_v / z and E_{vv}~1/z, its Laurent leading term is

```math
R_v=z^{m-1}(W e_v)(W e_v)^T+O(z^{m-2}).
```

Observe d_v=(R_v)_{qq} has leading coefficient one and degree at infinity m-1, and each w_{iv}:=W_{iv} is known from [z^{m-1}](R_v^0)_{iq}, even before C is known. The q row is one at every v. These w values are tied to card occurrences, not matched separately.

For fixed row i, let c_i=C_{iq} and t_i=C_{ii}. Rank one gives

```math
((R_v^0)_{ii}+t_i)d_v=((R_v^0)_{iq}+c_i)^2 .
```

Take its coefficient of z^{m-1}. The constant c_i^2 does not contribute because m>1, and the leading coefficients just computed yield

```math
D_{iv}+t_i-2 w_{iv}c_i=0,
\quad
D_{iv}=[z^{m-1}]\big((R_v^0)_{ii}d_v-((R_v^0)_{iq})^2\big).
```

All D_{iv},w_{iv} are known. There are two cases.

- If row i varies among v, subtract these equations for a card with w_{iv}=1 and one with w_{iv}=0 to determine c_i and then t_i. More explicitly c_i=(D_{i,v_1}-D_{i,v_0})/2.
- If row i is constant r=0 or 1, it is r times the ones row as an actual observation; so H_{iq}=r H_{qq}. This determines c_i directly.

This obtains the complete last column of H, regardless of the linear dependence of W's rows. For any chosen card, d_v is nonzero. Recover all entries by its rank-one formula

```math
H_{ij}=p(F_v)_{ij}
+\frac{(H_{iq}-p(F_v)_{iq})(H_{jq}-p(F_v)_{jq})}{d_v}.
```

Existence, polynomiality and consistency for all choices of card follow from the actual source graph. The displayed operations are constructive and exact. Thus H and F=H/p are uniquely determined within the stated data model. In particular two graphs with the same paired labeled transfer subdeck cannot differ merely in the missing constant matrix.

## 4. Consequence: no full-graph forward transfer assumption

The same exact square-root extraction from [CLEAN-HIDDEN-CARD-RESPONSE.md](CLEAN-HIDDEN-CARD-RESPONSE.md), section 2, now obtains b_v=WE e_v for every hidden site, paired with a_v=p_v/p. The leading +1/z of its ones-row entry fixes the square-root choice. Assemble the labeled-column matrices B_j=WA^j from the coefficients of these paired responses.

The full-column-rank test on the stacked B_0,...,B_{m-1} and the more general diagonal-rigidity test of section 3 of that note therefore reconstruct A and N from this complete clean hidden subdeck, without the independent full-boundary inference hypotheses. The proof does not require the integer Krylov lattice to be saturated; it also works if the stack has corank one, since the difference of two symmetric solutions of C_stack A=T_stack has range in a line and zero diagonal, and hence must vanish. For larger nullity, the row-outer-product spanning condition there is sufficient. Remaining nonzero symmetric zero-diagonal perturbations in the invisible space are not automatically actual alternative graphs, much less deck mates.

A further simplification: in this all-clean setting the full W column occurrence is already recovered at the leading-coefficient stage, before reconstructing higher moments. Thus the ordinary hidden adjacency constraints can be used jointly with the known incidence and decoded responses without any Gram-factor matching.

## 5. Attribution and audit

This is a matrix-valued use of classical cofactor, walk and derivative identities; those identities are not claimed new. The scalar antecedent is particularly close: [Elias M. Hagos, EJC 7 (2000) R12](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/), equations (1)–(3), Lemma 2.3 and Theorem 3.1, recovers the characteristic polynomial and scalar total-walk function from the polynomial/complement deck. The scalar coronal here is an application of that earlier theorem, not a resolution of the polynomial reconstruction problem from polynomial deck alone. Its extension in this note is recovery of all labeled mixed boundary responses and the constant matrix by the per-card rank-one equations. [Wang–Wen–Guo 2025, Theorem 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) addresses rooted generalized cospectrality. [Lu, arXiv:2611.01838v1](https://arxiv.org/html/2611.01838v1) gives the distinct AD principal-moment lattice classification and index-two switching result; Appendix S7 explicitly discusses extra boundary seeds. Direct targeted primary-source searches today found no exact match to the matrix reconstruction statement under the paired boundary-card model, but the search is bounded and priority remains uncertain.

Audit: there are exactly m deletion occurrences; each p_v and F_v is paired; p is recovered using complement polynomials too, not from the characteristic polynomial deck alone. The complement shift is -z-1. The derivative identity needs all hidden deletions, not merely a zero-forcing subset. The constant matrix is a true integration constant, not an arbitrary rational function, because pF is polynomial. Laurent coefficients at infinity are valid even though pF_v is rational. The coefficient z^{m-1} is positive degree, so c_i^2 vanishes from that coefficient; w_{iv} comes from R_v^0 because the integration constant cannot affect that coefficient. Constant rows are recognized from all occurrences, including duplicates. d_v has leading coefficient one and never vanishes identically. No claim is made for unrecognized or misaligned rows, nonclean-deletion subdecks, general invisible-space uniqueness, or general Kelly–Ulam. Keep on research pending consolidation and independent review.
