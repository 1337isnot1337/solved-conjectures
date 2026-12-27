# A bilinear higher-moment obstruction to rank-two projective switches

**27 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Extends the actual-card mixed moment and projective localization in [PROJECTED-FIRST-MOMENT-DECODER.md](PROJECTED-FIRST-MOMENT-DECODER.md) and [RANK-TWO-PROJECTIVE-LOCALIZATION.md](RANK-TWO-PROJECTIVE-LOCALIZATION.md). Uses the cyclic-splitting route previously reported by ProofAtlas and independently derived in [RANK-TWO-CYCLIC-SPLIT.md](RANK-TWO-CYCLIC-SPLIT.md). Self-audited only; general conjecture remains open.

## 1. Setup and further bilinear identity

Use a complete persistent colored deck, with individually distinct full response columns b_i within each color. Let A,A' be two same-deck candidates aligned by their extracted fingerprints, with nonzero rank-two adjacency difference. Set

```math
E=(D-A)^{-1},\quad E'=(D-A')^{-1},
\quad T=E'-E,\quad F=(E+E')/2 .
```

The rational rank-two zero-diagonal matrix T has disjoint factors

```math
T=f g^T+g f^T
```

over the real rational function field, with respective nonempty supports X,Y. By projective localization the entire union X,Y lies in a single projective response class C within one color c. Choose a nonzero common direction b_* and write b_i=lambda_i b_* for all i in C, with each lambda_i nonzero rational. The full resolvent diagonal a_i is known and the same for both graphs.

We claim the following necessary identities:

```math
\left(\sum_{j\in Y}g_j\lambda_j^2\right)
\left(\sum_{i\in X}f_i\frac{a_i}{\lambda_i}\right)=0,
\qquad
\left(\sum_{i\in X}f_i\lambda_i^2\right)
\left(\sum_{j\in Y}g_j\frac{a_j}{\lambda_j}\right)=0.
```

These are rational-function identities, not numerical tests. Replacing the reference direction scales each product by a nonzero factor and does not affect vanishing. Likewise the inverse simultaneous rescaling of the two factors f,g does not affect the product. They need more than the already known zeroth and first group sums.

## 2. A true paired-multiset moment

Fix a deleted vertex v in X. All entries T_vi vanish outside the opposite support Y, and v is not in Y. Thus in the two actual v-card fingerprint multisets we can cancel identical contributions of every other full site. This is valid even though no survivor matching is assumed: each full site's predicted local pair is the same in both candidates when T_vi=0, and multiset cancellation removes equal occurrences.

For i in Y put

```math
t_i=E_{vi}/a_v,\quad t'_i=E'_{vi}/a_v,
\quad u_i=(t_i+t'_i)/2,
\quad \delta_i=t'_i-t_i=f_v g_i/a_v,
\quad s_i=\lambda_i/\lambda_v .
```

All these full sites are of one color and on the response line of b_v. In the first graph their local response scalar relative to b_v is r_i=s_i-t_i and their local diagonal is d_i=a_i-a_v t_i^2. In the second use r'_i=s_i-t'_i and d'_i=a_i-a_v(t'_i)^2. The true local pairs form equal multisets over Y, after the common cancellation just described.

Apply to each pair the further scalar w_i=d_i/a_v+r_i^2, and similarly w'_i. Expansion cancels the squared t term:

```math
w_i=a_i/a_v+s_i^2-2s_i t_i .
```

Thus the two paired multisets in coordinates (r,w) are equal and their actual sum of products rw is equal. Write the center values r0_i=s_i-u_i, w0_i=a_i/a_v+s_i^2-2s_i u_i. Then

```math
r_i=r0_i+\delta_i/2,\quad r'_i=r0_i-\delta_i/2,
\quad w_i=w0_i+s_i\delta_i,\quad w'_i=w0_i-s_i\delta_i .
```

Subtracting the two sums of products gives

```math
0=\sum_{i\in Y}\delta_i(2r0_i s_i+w0_i)
=\sum_{i\in Y}\delta_i\left(3s_i^2-4s_i u_i+a_i/a_v\right).
```

No hidden correspondence is asserted; the product is computed within each observed pair, and the equal multisets of pairs justify the sum.

Define L_g=sum_{i in Y} g_i lambda_i^2 and D_g=sum_{i in Y} g_i a_i. Substitute delta_i=f_v g_i/a_v and u_i=F_vi/a_v, divide by nonzero f_v, and multiply by the known denominators. The identity becomes

```math
3a_v L_g+\lambda_v^2 D_g-4\lambda_v\big(F(g\odot\lambda)\big)_v=0
\qquad(v\in X).
```

Here g tensorwise-times lambda is the vector supported on Y with entries g_i lambda_i; no value of lambda outside C is needed.

## 3. Eliminate the unknown average resolvent

We verify the orthogonality used in this step, rather than assuming that the range of the rank-two adjacency difference is itself invariant.

Let U=range(A'-A), and let W be its real full A-cyclic subspace. The projective localization theorem gives W contained in coordinate-C and in K, and A,A' invariant on W. Therefore D preserves W, acting there as the scalar x_c, and by symmetry also preserves its orthogonal complement. The two adjacencies agree on W-perpendicular. Thus multivariate resolvent difference T is supported on W and its restriction to W depends only on x_c. In particular it is the same one-variable difference as in the cyclic-split theorem, with z=x_c.

The cyclic splitting provides orthogonal pieces L_p,L_q of W with disjoint coordinate supports, on which A' is obtained from A by the reflection negating one piece. Hence F=(E+E')/2 has vanishing cross block between L_p and L_q, and T has only that cross block and its transpose. Rank T=2 forces the cross block to have rank one. Choose f,g as its rational rank-one factors supported respectively on the two pieces (a nonzero pivot gives this factorization). They lie in L_p and L_q over the field; the supports X,Y may be smaller than the full pieces. In particular Ff belongs to L_p, supported away from Y, and Fg belongs to L_q, supported away from X. This conclusion holds for arbitrary total dim K and does not need U invariant.

Since W lies in K, Bf=Bg=0, where B=[b_i]. All supported b_i are lambda_i b_*, so sum f_v lambda_v=0 and sum g_i lambda_i=0. Further f^T F(g tensorwise-times lambda)=0 by the orthogonal disjoint-coordinate pieces just established.

Divide the final row equation of section 2 by lambda_v, multiply by f_v and sum over v in X. The D_g term and F term vanish by these two facts. The result is

```math
3 L_g\sum_{v\in X}f_v a_v/\lambda_v=0.
```

The reverse role gives the other identity of section 1. This proves the asserted obstruction.

## 4. A concrete sufficient exclusion within the invariant two-line case

If U is A-invariant, the rank-two localization analysis gives T=kappa(pq^T+qp^T), where p,q are constant +/-1 on disjoint supports, sign-balanced and zero elsewhere, and kappa is a nonzero rational function. Thus we may use the same product identities with f=p,g=q, absorbing kappa into one factor and canceling it.

Suppose both supports have size four, with distinct full b within the common color, and all full a_i are equal within at least one of the two supports. Then the switch is impossible. For any such four-sign balanced support, sign balance and Bp=0 imply the sum of the two lambda values on the positive side equals that on the negative side. Its signed squared sum cannot vanish: otherwise the sum and product of the positive two values would coincide with those for the negative two, forcing equality of the two unordered pairs over the rational field, contrary to distinct lambda values. So both L_p,L_q are nonzero (in this paragraph L with subscript means the scalar signed square sum, not the cyclic space).

On the support with common full a, the other necessary factor is a times a signed sum of reciprocals of the lambda values. It cannot vanish either: the equal pair sum is a nonzero rational function, since at a sufficiently large common-diagonal evaluation all lambda have the same sign (normalize b_* with positive ones component), making that pair sum nonzero. Equality of reciprocal sums with common nonzero pair sum gives equality of products, hence equality of unordered pairs as before. Contradiction to the product identity.

More broadly, any proposed rank-two signed rectangle in an invariant U can be excluded if one support's signed lambda-square sum and the other support's signed a/lambda sum are both nonzero. This test is expressed entirely in terms of the full fingerprints and the candidate signed supports, with no unknown entries of A needed. For a noninvariant switch the product remains necessary but the field-valued factors may not be known from the adjacency signed supports alone. This is a further structural obstruction, not an assertion that all admissible rectangles fail it, nor a finite-order result.

## 5. Prior art and audit

The all-corank cyclic-splitting route is explicitly earlier work in the [ProofAtlas graph reconstruction working record, August 2026](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/). Classical low-rank matrix and switching techniques are in [Fan–Du–Dong 2012](https://arxiv.org/pdf/1207.6765), [Godsil–McKay 1982](https://users.cecs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf) and [Hagos 2000](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/). The new step investigated here is the actual paired-card product rw after cancellation of the squared deletion term, and its elimination via the reported cyclic-split framework and our previous projective localization. Priority remains uncertain; no precise earlier matching obstruction was verified in the bounded searches. General reconstruction remains unresolved.

Audit: identical unchanged full-site contributions can be canceled from both multisets with multiplicities; every changed Y site projects along b_v since all share the same projective class. Both r and w are exact card data, with the local diagonal and local response paired at the actual site. The algebra of their product difference gives coefficients 3,-4,1, and division uses only nonzero rational a_v, lambda_v, f_v. The orthogonality step applies to the average F on the **whole invariant cyclic space** W, not just U; D is scalar there because W has support in one persistent color. Reflection gives block-diagonal average and cross-only difference on W; the field-valued factors lie in the respective blocks. B annihilates W, allowing the lambda sums to vanish. The four-sign case separately uses nonzero common pair sum and distinct lambda to compare unordered pairs. Higher-rank switches and other projective classes are not excluded. Keep on research.
