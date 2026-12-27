# Multivariate color-pencil response reconstruction

**27 December 2026, partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Extends the complete clean hidden-card model of [CARD-TRANSFER-DERIVATIVE.md](CARD-TRANSFER-DERIVATIVE.md). The new data are reconstructed from the same ordinary cards under those recognition hypotheses. No independent review, formalization, general conjecture solution, or established priority.

## 1. Persistent color classes supply new observations and potentials

As in the preceding note, the complete hidden subdeck consists of paired (A_{-v},W_{-v}), with surviving hidden columns unordered but W rows labeled and including the ones row. The number of hidden vertices is m>=3. In the ordinary graph application, the nonempty forest anchors retain recognizable distinct labels in every clean hidden deletion, and their adjacency to any surviving hidden vertex gives that vertex's W column. Every hidden deletion must be clean for this result.

Give each distinct binary W-column pattern a color c in a finite set I. The color of a surviving vertex is unchanged by deletion of another hidden vertex. The full inventory is recognizable: if m_c is the number of occurrences of color c in the hidden graph, it appears (m-1)m_c times across the m cards. The missing color in any card is the unique deficit of one compared with this inventory. Thus it is legitimate to augment W by all color indicator rows, including an all-zero surviving row if that color disappears from a card. Call the augmented matrix V, still with distinguished ones row. No synthetic row-factor ambiguity is involved: these new observations are literally visible in each card.

For independent variables x_c, define P_c as the diagonal projection onto color c and

```math
D(x)=\sum_{c\in I}x_c P_c,\quad
E(x)=(D(x)-A)^{-1},\quad p(x)=\det(D(x)-A),\quad
F(x)=VE(x)V^T,\quad H(x)=p(x)F(x).
```

D(x) is initially only an abstract diagonal in an unknown full vertex order. For every card the restricted D_{-v}(x) and V_{-v} are explicitly known, so its p_v(x) and F_v(x) can be computed. The polynomial p is not identically zero, since its specialization to all x_c=z is the monic characteristic polynomial. All rational formulas are in the field of rational functions over Q; H is polynomial because it is V adj(D-A) V^T.

## 2. Recover p and H by integrating their partial derivatives

Let a_v=E_{vv}=p_v/p and b_v=VEe_v. The ordinary principal deletion identity, valid for these diagonal potentials as well, gives

```math
F-F_v=b_v b_v^T/a_v.
```

Differentiating the determinant and inverse with respect to x_c gives

```math
\partial_c p=p\operatorname{tr}(E P_c)=\sum_{v\in c}p_v,
\qquad
\partial_c E=-E P_c E .
```

Therefore

```math
\begin{aligned}
\partial_c H
&=(\partial_c p)F-pVE P_c EV^T\\
&=\sum_{v\in c}(p_v F-p b_v b_v^T)
=\sum_{v\in c}p_v F_v.
\end{aligned}
```

Every summand is known from the appropriate card and its missing color. These derivatives are genuine polynomials with their specified signs. All partial derivatives determine each polynomial up to just one scalar or matrix constant, respectively. These constants are known: specialize all x_c=z, yielding ordinary p(z) and augmented transfer V(zI-A)^{-1}V^T, reconstructed by section 3 of [CARD-TRANSFER-DERIVATIVE.md](CARD-TRANSFER-DERIVATIVE.md) applied to the augmented binary rows. Taking the polynomial value at z=0 gives p(0), H(0). This evaluation is on H=pF as a polynomial, not on F at a possible pole.

For an explicit integration procedure, for each scalar or matrix polynomial J=p,H use

```math
J(x)=J(0)+\int_0^1 \sum_c x_c (\partial_c J)(t x)\,dt.
```

The integral means termwise rational polynomial integration. The known derivatives arise from a real graph, ensuring compatibility and uniqueness. This proves reconstruction of the entire multivariate potential determinant and augmented transfer from the original clean subdeck, with no spectral rank requirement. The common-diagonal specialization and the derivative step do not assume any multivariate weighted version of Hagos's theorem.

## 3. Recover individual columns jointly in all variables

For each omitted vertex occurrence,

```math
b_v(x)b_v(x)^T=\frac{p_v(x)}{p(x)}(F(x)-F_v(x)).
```

Its last diagonal (using the ones row) is a rational square. Choose the unique rational square root whose common-diagonal specialization at infinity has leading term +1/z. Both sign choices are the only possibilities in this field. The actual ones-row response has exactly that leading coefficient, proving existence and nonvanishing; specialization at all x_c=z is regular as a rational function because the ordinary p(z) is nonzero as a polynomial. Divide the corresponding column of this rank-one matrix by that root to obtain the entire b_v(x). Together with a_v(x) this is a paired multivariate fingerprint for every hidden occurrence.

Assign each card occurrence an abstract full-vertex label. The column order of the following matrix is fixed by those occurrences for *all* variables:

```math
B(x)=[b_v(x)]_v=VE(x).
```

Identical columns allow arbitrary interchangeable ordering. The corresponding color labels and full V columns are also known; they can be obtained from the leading coefficients on the common diagonal or directly from the omitted color inventory. Consequently the diagonal D(x) in this abstract order is now known. We do not choose different compatible permutations at different parameter values.

## 4. A larger linear reconstruction space

The row equation B(x)(D(x)-A)=V gives

```math
(p(x)B(x))A=(p(x)B(x))D(x)-p(x)V .
```

Both sides except A are fully known polynomial matrices. Stack all coefficient rows of pB into a rational matrix C, pairing them with the corresponding coefficients on the right in a matrix T (include zero coefficient rows as needed). This is a finite linear system C A=T in the original hidden adjacency entries.

It contains the information of the one-variable walk stack from the preceding note: any vector annihilated by every coefficient of pB is annihilated by B on the common diagonal and thus by every V A^j. The multivariate system may have a strictly smaller kernel.

**Reconstruction criterion.** If C has column rank m, recover A by a left inverse. If k=dim ker C is positive and the rank-one outer products of the rows of any basis matrix Z for ker C span Sym(k), again recover the unique symmetric zero-diagonal A by the proof in section 3 of [CLEAN-HIDDEN-CARD-RESPONSE.md](CLEAN-HIDDEN-CARD-RESPONSE.md). In particular corank one suffices. In all of these cases N and the decorated graph are known. No assumption of generic controllability or arithmetic saturation is used. When the rank conditions fail, the remaining difference space is contained in {Z K Z^T: K symmetric, diag(Z K Z^T)=0}; adjacency and further card constraints still apply.

This argument uses the actual columns, not just the Gram of the boundary transfer. It does not claim that varying commuting diagonal parameters recovers every noncommutative word in adjacency and color projections as an individual coefficient. The displayed multivariate equations suffice without that stronger assertion.

## 5. Class-isolation certificate

A useful lower bound on the coefficient row rank is the sum of the ordinary walk ranks of the color-induced subgraphs, each with its own ones vector. To see this, consider the span L over R of all coefficient rows of pB. For each finite nonsingular x, the rows of B(x) lie in L. A finite-dimensional subspace is closed under limits.

Fix a color c, put x_c=z with z outside the spectrum of A[c,c], and send every other x_d to the same real value s tending to +infinity. The block inverse with complement of c shows that the c-by-c block of E tends to (zI-A[c,c])^{-1}, while the other blocks tend to zero. Indeed the complementary diagonal block sI-A[not c,not c] has inverse O(1/s); the Schur correction tends to zero. Taking the row of B that corresponds to 1_c yields in L the vector

```math
1_c^T(zI-A[c,c])^{-1}
```

supported on class c. Vary z outside the spectrum. The span of these resolvent rows contains the full walk space of the induced adjacency, since either its Laurent coefficients can be extracted by successive rescaled limits at infinity, or a vector orthogonal to every resolvent row has zero pairing with every Laurent coefficient. The class supports are disjoint, so their dimensions add. Rank over R equals rank over Q for the coefficient matrix.

Thus if every color-induced graph is controllable from its class ones vector, the full multivariate criterion necessarily succeeds even if the original one-variable walk stack is deficient. No claim that this suffices for arbitrary colorings. More generally this gives a lower bound on rank and can be combined with any other independent observable directions.

### An arbitrary-size example of strict rank enlargement

For r>=4, let the hidden graph be a matching, with one separate edge for every unordered pair of distinct colors among r colors. Each edge has one endpoint of each of its two specified colors. There are m=r(r-1) hidden vertices; each color occurs r-1 times. Take V formed from the color indicators and ones (or arbitrary original binary observations constant on those colors). The unperturbed span is at most 2r-dimensional because A^2=I and V has row rank r. For r>=4, 2r<m.

For a fixed color c and another color d, the row of B indexed by c has, at the c endpoint of the edge cd, entry x_d/(x_c x_d-1), and at its d endpoint entry 1/(x_c x_d-1). It is zero at both ends of edges not incident with color c. Suppose a full-coordinate vector h annihilates every row of B(x). For each c the identity is

```math
\sum_{d\ne c}\frac{x_d h_{c,d}+h_{d,c}}{x_c x_d-1}=0 .
```

Fix c, view this as a rational function of x_d with all other variables in the coefficient field. The d summand is the only one depending on x_d. Multiplication by x_c x_d-1 and specialization x_d=1/x_c yields h_{c,d}/x_c+h_{d,c}=0 identically in x_c. Hence both coordinate coefficients are zero. This holds for every pair, proving full multivariate rank. It is an all-order algebraic illustration of strict improvement, not a novelty claim for reconstruction of matchings (which is elementary).

To realize this setup inside the clean hidden-card model, use at least r tagged boundary vertices, assign each hidden color a distinct binary incidence pattern having at least two ones (for instance a missing-one pattern among r anchors), and make the boundary a clique. Each hidden bare-core vertex has one internal neighbor and at least two boundary neighbors; every bare-core vertex has degree at least three. Distinct nonempty rooted forests attached to the anchors supply persistent types under clean hidden deletions. This realizes the rank separation without assuming any colored input beyond the recognized ordinary cards. The family itself has easy degree-based reconstruction; its purpose is only to show that the new coefficient space need not coincide with the earlier walk space.

## 6. Prior art and scope audit

[Hagos, EJC 7 (2000) R12, Theorem 3.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/) is used only on the common-diagonal unweighted case. [Kotek, arXiv:0905.1915v4](https://arxiv.org/pdf/0905.1915), section 1.2 and Proposition 3, uses characteristic-polynomial principal-submatrix sums and Kelly's lemma for graph invariant reconstruction; the scalar multivariate determinant is closely related to that classical framework. [Lu, Integral saturation of adjacency–degree lattices, arXiv:2611.01838v1](https://arxiv.org/html/2611.01838v1), Section 4 and Appendices S4–S7, develops a different richer operator-word moment theory and notes extra boundary seeds as a direction. No claim that operator-word generation, color partitioning or the linear algebra itself is new. [Wang–Wen–Guo 2025](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) concerns rooted generalized cospectrality. The specific step pursued here is extracting the full multivariate boundary transfer *and its per-deleted-vertex columns* from the recognized clean subdeck, then using this larger coefficient system. Bounded direct primary-source searches on 27 December did not locate an exact earlier statement, but priority remains uncertain. No resolution of the general conjecture.

Audit: the extra indicator rows and diagonal variables are consistent under every hidden deletion because they depend only on persistent incidence patterns. The missing color follows from card counts with multiplicities. All m occurrences are required for the derivative identity. The p and H constants are polynomial values at zero, not values of singular resolvents. No rank-one square-root ambiguity survives the common-diagonal sign condition; labels are paired by the same card at every parameter value. The coefficient linear system has exact rational entries, and its uniqueness is for symmetric zero-diagonal matrices, not merely real orthogonal equivalence. The isolation proof uses finite-dimensional closure and a block inverse limit, not an assumption about generic eigenvectors. The matching illustration uses one edge per color pair, distinct colors, r>=4, and A^2=I. The ordinary-deck application remains conditional on the clean hidden-card recognition and persistent boundary labels. Keep on research pending consolidation and independent review.
