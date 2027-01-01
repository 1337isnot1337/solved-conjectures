# Two-deletion resolvent orientation tests for common cyclic actions

1 January 2027. Direct research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Single-omission local spectra have an exact orientation ambiguity on cyclic bouquet lifts. Ordinary cards contain more information: one further deletion inside a card, with a recoverable target class, resolves relative generator reversals. Gives a recognized no-length-bound reconstruction criterion for an arbitrary common permutation and its inverse, including every identity/3-cycle bouquet with one target class recoverable. Conditional restricted theorem, not universal Kelly–Ulam; direct self-audit and exact rational example, no independent review/formal verification, no priority claim.

## 1. Class-tagged second deletion and the genuine resolvent sign

Use the intrinsic named equitable signed-matching bouquet model in [ORDINARY-TWO-INTERIOR-MONODROMY.md](ORDINARY-TWO-INTERIOR-MONODROMY.md), of equal core class size m≥2, arbitrary simple petal lengths L_i≥3, normalized selected permutations P_i, and optional known uniform-fiber attached trees. The ordinary deck determines the named quotient B and actual omitted-class tags in the stated model. As before the full seed Q has a known scalar constant-seed model Q_0, and tree-born modes are zero at core coordinates.

Add the following explicitly stronger data hypothesis. For the chosen distinct core classes X and Y, after omission of any v in X the surviving set of vertices of Y can be determined within that ordinary card. A simple sufficient test from the known quotient B is that the original common degree d_Y of Y differs from the degrees of every other original class by at least two: degrees of vertices surviving any one deletion are their original degrees or one less. Thus exactly the vertices with survivor degree in {d_Y−1,d_Y} belong to Y. The degree test is recognizable and does not label any individual survivor. Other intrinsic card rules with the same verified class-set property also suffice.

Suppose additionally that the actual diagonal resolvent is constant within Y, as can be checked from its omission-tagged card polynomials. Write R=(zI−A)^{-1} for the ordinary graph adjacency. For each actual card G−v with v∈X, the card gives the multiset of polynomials p_{G−v−w} over its identified Y vertices w. Jacobi's complementary minor identity, in the order-two case, gives
$$
R_{vv}R_{ww}-R_{vw}^2=p_{G-v-w}/p_G .
$$
The ordinary deck gives p_G, R_vv=p_{G-v}/p_G and the common R_ww of Y. Hence one obtains all R_vw^2 as an unordered multiset for this actual card occurrence. Each nonzero real rational R_vw has positive leading coefficient at infinity: in its walk expansion the first nonzero term counts actual shortest walks from v to w in a nonnegative adjacency matrix. Thus it is the unique rational square root with positive leading coefficient. If the squared entry is zero, the entry is zero. This sign rule is applied to the ordinary adjacency resolvent, not to the signed seed model, whose entries need not be positive.

At distinct equal-size core classes X,Y the same orthogonal correction previously used on diagonals applies to OFF-diagonal entries:
$$
F^Q_{Xv,Yw}=R_{vw}-((zI-B)^{-1})_{XY}/m
+((zI-Q_0)^{-1})_{XY}/m.
$$
The constant cell projections at both ends contribute factor 1/m, and all other orthogonal tree-born/other-component modes vanish at these two core coordinates. If B is the ordinary row-sum quotient rather than its symmetric normalization, its inverse XY entry is unchanged by that normalization when X,Y have equal sizes m. Both subtracted/added terms are known independent of which w in Y is concerned. We therefore know the exact row multiset of the full seed cross-resolvent from any actual omission v in X to the vertices of Y. No survivor identification beyond the entire Y set is used.

## 2. A relative image equality test, without matching the other hub labels

Delete the common hub C in Q. Each petal interior is a scalar weighted tree times I_m. Orient each petal with one exceptional selected matching at its terminal hub edge. At an interior x of petal i the return column to the hub from the normalized label v is alpha_i e_v+beta_i e_{P_i(v)}, where alpha_i,beta_i are known rational functions from the scalar interior resolvent and the signed hub incidences. In particular at the first interior from the ordinary hub end, alpha_i starts at z^{-1}, beta_i at z^{-(L_i−1)}, with nonzero signed coefficients. Put gamma_i=beta_i/alpha_i, of strictly positive Laurent valuation L_i−2.

Let H be the full seed hub block, not the quotient inverse. Assume the known hub diagonal is constant h across all m hub labels. For each petal i assume that the known corrected diagonal F^Q at its first interior class is constant. These are directly recognizable conditions on the actual omission-tagged functions. The diagonal identity
$$
F^Q_{xv,xv}=d_{xx}+(\alpha_i^2+\beta_i^2)h
+2\alpha_i\beta_i H_{v,P_i(v)}
$$
shows that g_i:=H_{v,P_i(v)} is a single known rational function independent of v, because alpha_i beta_i is nonzero. Since H=z^{-1}I+O(z^{-2}), the coefficient of z^{-1} in g_i is precisely the fixed bit of P_i at any v. Thus the test recognizes every P_i being either identity or fixed-point-free (a partial fixed set would contradict the observed constant g_i). No assumption about its cycle type yet. Also H_{v,P_i^{-1}(v)}=g_i by symmetry and bijectivity, so reversing a petal's normalization preserves this common cross-entry and the uniformity of its corrected diagonal responses.

Let x,y be first interior classes of two DIFFERENT petals i,j, in chosen directions. Off-diagonal block inversion with the hub deleted has zero direct interior cross block between the petals, so
$$
F^Q_{xv,yw}=
(\alpha_i e_v+\beta_i e_{P_i(v)})^\top
H(\alpha_j e_w+\beta_j e_{P_j(w)}).
$$
By Section 1, given the recoverable target y set and its common ordinary local diagonal, this is known as a row multiset over w for each actual omission v at x. Divide entries by alpha_i alpha_j. The leading coefficient at z^{-1} of each normalized entry is one if w=v and zero otherwise: H begins z^{-1}I and both gamma functions have strictly positive valuation. Thus the unique entry with leading z^{-1} coefficient one identifies the normalized paired *value*, even though we have not labeled the corresponding survivor. Call this entry E(v). It satisfies exactly
$$
E(v)=h+\gamma_i g_i+\gamma_j g_j+
\gamma_i\gamma_j H_{P_i(v),P_j(v)}.
$$
Both gamma functions are nonzero, so subtraction and division determine H_{P_i(v),P_j(v)}. Its coefficient of z^{-1} is the bit I_{P_i(v)=P_j(v)}. In particular we can recognize the statement P_i=P_j by checking that bit for every actual omission at x.

Reversing the direction of the first petal i replaces P_i by P_i^{-1}, because its normalized labels are now inherited along the opposite path from the same hub. Its first interior is now the class next to the old exceptional edge, and its new gamma has the same positive valuation L_i−2. Its common g_i and the identity formula remain valid. Keeping the second petal j direction fixed, the same actual-card test therefore recognizes P_i^{-1}=P_j. Only the target class y needs to be recoverable among the survivors; the omitted class x in either direction is already known from the ordinary deck. These two equality tests do not require a common action assumption on an alleged deck mate.

## 3. Recognizable common-permutation reconstruction

Choose a nonidentity reference petal j whose first interior class Y, in a selected direction, is recoverable in the cards with omissions at both end-interior classes of every other petal. The original degree-gap test in Section 1 is sufficient for this single reference class regardless of all other classes' degrees. Assume the uniform hub/first-interior conditions above. For every other nonidentity petal i use both equality tests, to determine whether P_i equals or is the inverse of the reference P=P_j. At identity petals nothing more is required. Reject the common-permutation condition if neither equality holds; if both do, the reference is itself an involution and either notation is equivalent. Therefore the condition that the entire tuple consists of I,P,P^{-1} has been recognized, not imposed arbitrarily on deck mates. No number-of-petals bound or minimum length beyond L_i≥3 is used.

It remains to determine the cycle type of the reference P. The scalar Schur complement at the hub gives
$$
H=(a'I-b'(P+P^{-1}))^{-1},\quad
a'=a-2\sum_{P_i=I}b_i,\quad b'=\sum_{P_i\ne I} b_i,
$$
where a~z and each b_i~S_i z^{-(L_i−1)} is known from its scalar petal interior; the symmetric contribution is the same for P and P^{-1}. Thus a',b' are known from the recognized identity tests alone.

If b' is not identically zero, Y(z)=a'/b' is a nonconstant rational function: a'~z and b' tends to zero at infinity. The exact known trace m h satisfies
$$
b' m h=\sum_{\lambda}\frac{1}{Y-\lambda},
$$
with multiplicity, where lambda ranges over the eigenvalues of the real symmetric matrix P+P^{-1} (permutation matrices understood). Substitution at a nonconstant rational Y is injective on rational functions: the image of a nonzero polynomial remains nonzero because the powers of a nonconstant rational function cannot satisfy a nonzero polynomial over its constant field. Equivalently its range is infinite away from poles. Therefore this equation determines the unique rational function in the independent argument Y, and its poles and residues determine the eigenvalue multiset with multiplicities. This is an exact uniqueness argument, not a numerical inverse assumption.

To recover P itself up to conjugacy, let f_0(x)=2, f_1(x)=x, f_{k+1}=x f_k−f_{k-1}. Then f_k(P+P^{-1})=P^k+P^{-k} by direct multiplication and induction. Half its trace is the number of fixed points of P^k. From these numbers for 1≤k≤m, recursively recover the number a_d of d-cycles using fixed(P^k)=sum_{d|k}d a_d. Hence P's cycle type is known. Choose a representative P and assign every recognized relative generator I,P or P^{-1}. All choices of the representative of that cycle type conjugate this whole tuple simultaneously. The known path normalization and uniform-fiber assembly reconstruct the mixed component.

The case b'=0 is not asserted by that spectral step. It nevertheless reconstructs whenever the cycle type is independently forced, including a recognized fixed-point-free involution (all cycles of length two), or m=3 with nonidentity P (the only fixed-point-free type is a 3-cycle). If there are no nonidentity petals the component is immediately reconstructed.

**Theorem.** The intrinsic named bouquet model reconstructs under the recognizable uniform hub/first-interior diagonal, one reference-card class recovery, and I,P,P^{-1} tests above, provided b'≠0 or the reference cycle type is otherwise forced. This allows arbitrary m and s, all L_i≥3, equal or unequal, and arbitrary common permutation with recognized uniformity. For example if all cycles of P have the same length, its permutation centralizer is transitive on m labels and extends along all normalized petal paths and uniform-fiber trees, proving that all actual core diagonals are indeed constant; saturated joins preserve that symmetry. No hypothesis of a generic spectral simple root, length-ratio separation, or weighted marker budget.

In particular for m=3, every tuple consisting of identity and 3-cycles satisfies the uniformity and common-permutation conditions, and the cycle type is forced even when b'=0. This statement follows from the full arbitrary-m test, not from a numerical finite case. With a recoverable reference Y set, it reconstructs all relative orientations. If only one nonidentity petal and none of its end classes is recoverable, the earlier one-cycle phase method can apply separately; no unconditional claim here.

## 4. Exact obstruction to single-diagonal data in the three-coordinate model

Take m=3 with at least two nontrivial 3-cycle petals. For a 3-cycle P, P+P^{-1}=J-I (same for its inverse). Thus the hub H has the form (h−k)I+kJ, with h,k scalar rational functions, independent of each nontrivial petal orientation. Every local full seed diagonal at any core class is invariant too, by the identity in Section 2 and the fact that H_{v,P_i(v)} is k for either orientation of a nontrivial petal. Attached seed trees inherit this equality by the single-boundary correction; other tree-born spectra are known and independent of P_i. The full seed determinant is also invariant: hub-deleted blocks are the same scalar interiors, and the Schur complement is unchanged. Hence the characteristic polynomial and the class-tagged SINGLE-vertex-deleted polynomial multisets of the ordinary graph are invariant under independent reversal of 3-cycle petals, with the same known quotient and tree attachments.

Independent reversal of one out of at least two nontrivial petals is not simultaneous conjugacy of the tuple, since a permutation on three letters either conjugates the two 3-cycles to themselves or interchanges both at once. This is a named-component nonisomorphism obstruction to the single-diagonal data. It does not assert nonisomorphism after arbitrary changes of named base labels, unless the named quotient is indeed intrinsic, and it is NOT a counterexample to the ordinary deck conjecture.

The cross-row multiset from Section 2 breaks that obstruction explicitly. Subtract k(1+gamma_i)(1+gamma_j) from the normalized row and divide by h−k nonzero (leading z^{-1}). The three entries become, as unordered multisets,
$$
\{1+\gamma_i\gamma_j,\gamma_i,\gamma_j\}
\quad\text{if }P_i=P_j,
$$
or
$$
\{1,\gamma_i+\gamma_j,\gamma_i\gamma_j\}
\quad\text{if }P_i=P_j^{-1}.
$$
This follows by expanding the return-column product with H=(h−k)I+kJ, using the two nontrivial 3-cycle shifts. Exactly one entry has constant term one in each case, and those entries differ by the nonzero product gamma_i gamma_j. The general equality-bit argument in Section 2 is the same information without using the special three-coordinate H form.

## 5. Exact rational illustration with a tagged survivor class

Construct m=3, two petals of length six, same selected 3-cycle (012) in both, then reverse only the second in the comparison graph. All core classes empty except interior classes with zero-based petal i plus interior index j congruent to 1 modulo four, which are cliques. All selected edges positive except the second interior-to-interior edge of the second petal, a matching complement. Add seven independent vertices completely joined to the first interior class Y of petal two and to no others (a saturated block, not a mixed tree). Total ordinary order 40. Y has original degree 11, separated by at least two from every other class's degree. Its three members in the card deleting the chosen first interior vertex v of petal one were recovered solely from survivor degree in {10,11}. This checks the extra survivor-set premise; the illustrative named model is given and no intrinsic recognition claim is made for all its ordinary classes.

Compute exact rational resolvent entries at z=25 by fraction-free integer determinant calculations of the original graph, all single deletions, the three double deletions of v and each identified w, and known scalar quotient/constant seed/interiors. Both graphs gave identical full determinant values and all corresponding single deletion determinant values at this z, as is consistent with the formal invariant proved above. For every second deletion, the integer numerator p_{G-v}p_{G-w}−p_{G-v-w}p_G was a perfect square. Its positive integer square root divided by p_G agreed exactly with the direct resolvent cofactor evaluation (z=25 exceeds the maximum degree, so the ordinary resolvent entries at this point are nonnegative, with positive connecting-walk entries). The off-diagonal quotient/seed correction agreed with the full seed cofactor for all six checked pairs. The two scalar gamma values were 1/404326 and −1/404326. The normalized row multisets in Section 4 were
* same orientation: {−1/404326, 1/404326, 163479514275/163479514276};
* opposite orientation: {−1/163479514276, 0, 1}.

All values exact rational at this one point, sufficient to distinguish these two evaluated multisets, not a substitute for the rational function proof. In particular the constant-leading entry test is formal, and numerical accidental collisions need not be excluded generally.

## 6. Prior art and audit

The complementary principal-minor identity is classical Jacobi; Godsil–Smith [Strongly cospectral vertices, arXiv:1709.07975v1, Theorem 8.1](https://arxiv.org/html/1709.07975v1) states precisely the general deletion-polynomial/resolvent-minor relation. Ordinary local walk positivity is elementary, and the spectral interpretation of deletion polynomials is longstanding (Schwenk's cospectrality, Godsil–McKay). Classical permutation voltages (Gross–Tucker, Dalfó et al.), Schur complements (Bunimovich–Webb [arXiv:0909.0053v2](https://arxiv.org/abs/0909.0053v2)), and related inverse connection research (Cheng [arXiv:2611.29644](https://arxiv.org/abs/2611.29644), independently variable positive edge weights and SU(2), a different data model) are credited. Targeted primary-source search on two-vertex deletion characteristic polynomials and graph covering spectra located no verified identical combined class-row orientation test; the search is bounded and this is not a priority claim. General Kelly–Ulam remains open in #1643.

Audit: Jacobi squares are square-rooted before subtracting any signed seed corrections. The second deletion is computed INSIDE the actual ordinary card, and its target class is identified as a set, not by unavailable original survivor coordinates. Uniformity of the target ordinary diagonal is recognized. The unique matching entry of the normalized row is a value distinguished by its Laurent leading order, not a reconstructed full pair labeling. Both petal directions use the same hub normalization, so the comparison tests compare actual permutations or inverses. The common-permutation condition is recognized on all omitted occurrences; it need not be promised for hypothetical mates. The only remaining type ambiguity when b'=0 is explicitly retained unless forced separately. No general repeated diagonal theorem, no claim for arbitrary skeletons, and no unrestricted resolution. Research-only under #2397 pending independent review.
