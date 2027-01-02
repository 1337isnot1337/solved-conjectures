# Kelly–Ulam: pairwise cofactor compatibility and scalar spectral closure

2 January 2027. **Research only; general Kelly–Ulam OPEN.** Arbitrary-order exact spectral-extension characterization and stronger necessary ordinary-card compatibility tests. Self-audited, no independent review or Lean verification, no priority claim. Continues [cofactor matching](ORDINARY-COFACTOR-MATCHING-CERTIFICATE.md), [affine neighborhood](ORDINARY-COFACTOR-AFFINE-NEIGHBORHOOD.md), and [two-sided transport](ORDINARY-TWO-SIDED-COFACTOR-TRANSPORT.md).

## 1. Pairwise compatibility

As before choose C=G−r in the ordinary deck of a simple graph of order N≥3. Put p=p_G, c=p_C, R_C=(xI−A_C)⁻¹. Fix two distinct vertices y,v of C, and candidate local cofactor edges e=(y,D), f=(v,E) with distinct deck occurrences D,E. Write q_y=Q_e,q_v=Q_f and let a_y,a_v be the corresponding missing-neighborhood bits. Complement quantities are treated separately.

For a true identification the adjugate entry at the two remaining vertices is

    T_yv = (p adj(xI−A_C)_(y,v)+q_y q_v)/c.

This follows from the principal-deletion inverse identity R_G[C,C]=R_C+R_G[C,r]R_G[r,C]/R_G[r,r], with R_G[r,r]=c/p and R_G[y,r]=q_y/p. Thus for each pair of candidate edges we may require:

- T_yv is a polynomial of degree at most N−2 (or zero), with positive leading coefficient when nonzero, and coefficient of x^(N−2) equal to A_C(y,v). Complement likewise with bit 1−A_C(y,v).
- Jacobi gives the candidate double-deletion polynomial

      p_DE = (p_D p_E−T_yv²)/p.

  This must be a monic polynomial of degree N−2. Compute its complement counterpart too.
- In the actual ordinary card D there must exist a vertex t such that D−t has those two polynomial values, deg_D(t)=d(E)−A_C(y,v), and

      p B_D(t)=p_D B_G(E)−T_yv B_G(D).

  Here B_G(E) denotes the open-response adjugate polynomial for the omitted vertex of occurrence E. The complementary identity is required for the same t. Apply the symmetric test with E and D exchanged. These are the earlier reciprocal open-response identities applied to a different pair of roots.

All tests are necessary for the true matching, and computable from the available ordinary cards including their actual vertices. They give an incompatibility relation on pairs of local edges. One can use hard forbidden-pair constraints, or lift to pair marginal variables with the usual row and column marginal equalities and zero on incompatible pairs. If already using the two-sided witnesses w_D in D and w_E in E for r, it is also necessary that some t in D and s in E pass the tests above and satisfy A_D(w_D,t)=a_v, A_E(w_E,s)=a_y, and that the corresponding three-deletion subcards agree with C−y−v (spectrally, by color invariants, or by exact isomorphism). The latter strengthening is not used in the examples below.

As in the preceding notes, a single bit pattern among all feasible integral matchings, or one Aut(C)-orbit of patterns, proves ordinary reconstruction. Pair filtering alone is necessary, not asserted sufficient even for generalized-spectral reconstruction.

## 2. A scalar identity exactly characterizes spectral closure

For any complete perfect matching satisfying the initial adjacency square and degree/bit tests, collect the q_y into a column q and their bits into a. Form the symmetric rational matrix

    S = [ c/p                  qᵀ/p                 ]
        [ q/p       R_C + qqᵀ/(cp)                ].

The bottom block equals the Schur reconstruction formula for a genuine resolvent; at this point S is just a candidate function. For its diagonal entries, the defining local square gives

    S_yy = p_(C−y)/c + q_y²/(cp) = p_D_y/p,

and S_rr=c/p. Hence tr S=p'/p, since every card occurrence is used once. At infinity S=I/x+A/x²+O(x⁻³), where A is the adjacency matrix of the explicit extension L of C by a. In particular the sign of q's highest allowed coefficient fixes the extra adjacency bits.

**Scalar closure theorem.** Under these hypotheses, S is the resolvent of L, with parent characteristic polynomial p and the assigned one-vertex-deleted characteristic polynomials, if and only if

    tr(S²) = −(tr S)' = ((p')²−p p'')/p².                    (1)

Equivalently the sum of the two-by-two principal minors of S equals p''/(2p). The forward implication follows by differentiating a genuine resolvent. The reverse implication is proved below and does not require a simple spectrum, an eigenvalue-gap condition, a controllability hypothesis, or any checks of all higher-order minors. Applying the theorem separately to adjacency and complement characterizes paired generalized-spectral extensions; it does not certify the ordinary deck.

### Proof of the reverse implication

All roots of p and c are real, and their multiplicities interlace because the input is an actual ordinary deck. For a real λ let l,m be the multiplicities of λ in p,c. Then |l−m|≤1. For each assigned card D_y, the multiplicity in p_D_y is at least l−1; in p_(C−y) it is at least m−1. For a root of either p or c, the order of vanishing at λ of

    q_y² = c p_D_y − p p_(C−y)

is at least l+m−1. The same lower bound also covers the case of a zero polynomial (infinite vanishing order). Therefore q_y/p has at most a simple pole (use m≥l−1), and q_y q_v/(cp) has at most a simple pole. The other blocks have at most simple poles by the symmetric spectral theorem for the actual card, or the diagonal resolvent c/p of the actual parent. So S has only simple real poles, contained in the union of the spectra of G and C.

Write E_λ for the symmetric residue matrix at λ, with E_λ=0 at an apparent pole that cancels. The trace identity gives tr E_λ=l. Comparing the double-pole coefficients in (1) gives

    tr(E_λ²)=l.

In particular l=0 implies E_λ=0, since a real symmetric matrix with zero squared Frobenius norm is zero. There are no poles outside p.

We next show E_λ is positive semidefinite for every l>0. Put α=c/p, b=q/p. Then S has bottom block R_C+bbᵀ/α. Let P_λ be the orthogonal projector on the λ eigenspace of C, of rank m (zero if m=0).

**Case m=l−1.** The scalar α has a simple pole at λ, of positive residue h>0: it is an actual parent diagonal resolvent entry. Let u be the residue of b. The full residue is

    E_λ = [ h   uᵀ      ]
          [ u   P_λ+uuᵀ/h ],

the sum of a rank-one positive semidefinite matrix and diag(0,P_λ). Hence it is positive semidefinite.

**Case m=l.** The scalar α is analytic and nonzero at λ. From the integer-order bound, ord_λ q_y≥ceil((2l−1)/2)=l, so b is analytic. Therefore E_λ=diag(0,P_λ), positive semidefinite.

**Case m=l+1.** The scalar α has a simple zero, with α'(λ)<0. Indeed α is the actual parent diagonal resolvent, and at a finite point where it vanishes it is analytic and α'(λ)=−Σ_μ w_μ/(λ−μ)², where w_μ≥0 sum to 1 and only nonzero weights are included; at least one summand is strictly negative. Now ord_λ q_y≥l, so b is analytic at λ. The residue becomes diag(0,P_λ−uuᵀ), with u=b(λ)/sqrt(−α'(λ)). Since its trace is l=m−1, ||u||²=1. Its squared trace invariant is

    tr(E_λ²)=m−2||P_λ u||²+1
            =l+2||(I−P_λ)u||².

By (1) this equals l, so u lies in the image of P_λ. Hence P_λ−uuᵀ is itself an orthogonal projector, and E_λ is positive semidefinite.

This exhausts the interlacing cases. Since S has no polynomial part and S=I/x+O(x⁻²), the residues sum to I. Each satisfies 0≼E_λ≼I, so its eigenvalues lie in [0,1]. The identity tr E_λ²=tr E_λ forces every eigenvalue to be 0 or 1. Thus every E_λ is a projector. These projectors are mutually orthogonal: for a vector in the image of one, its quadratic form under the sum of all other positive semidefinite projectors is zero, hence each annihilates that vector. Therefore

    S=Σ_λ E_λ/(x−λ) = (xI−Σ_λ λ E_λ)⁻¹.

The coefficient at x⁻² identifies Σ_λ λ E_λ=A, the explicit adjacency extension from the matching. The projector ranks are l, so its parent characteristic polynomial is p. Finally S_yy=p_D_y/p gives the assigned deleted polynomial by Cramer's rule, and S_rr=c/p gives the chosen card. This proves the theorem. The proof uses actual deck interlacing and actual diagonal-resolvent positivity, not an artificial arbitrary collection of polynomials. For a persistent multiple-eigenvalue root the argument used the full multiplicity l, not the number of distinct eigenvalues.

## 3. Exact implementation via pair costs

After clearing denominators, (1) is the single polynomial equality

    c²(c²+Σ_y p_D_y²+2Σ_y q_y²)
      +2Σ_(y<v) (p adj_C(y,v)+q_y q_v)²
      = c²((p')²−p p'').                               (2)

The first sum involving p_D_y² depends only on the multiset of remaining cards. The sum of q_y² also is fixed over complete matchings: sum the local identities q_y²=c p_D_y−p p_(C−y) and use p' and c'. The last sum is a sum of precomputable polynomial costs associated to pairs of matching edges. Thus (2) is a coefficient-by-coefficient family of *linear* constraints on lifted pair-incidence variables for integral assignments. It is an exact global alternative to the affine spectral equations of the preceding checkpoint, not an assertion that a fractional pair-marginal polytope is exact. The same condition holds for complement. Require ordinary-card witnesses as necessary additional filters to reduce possible neighborhoods.

An optional implication: if the candidate double-deletion polynomials from all unordered pairs of vertices (including pairs involving r, whose polys are actual C−y) form the correct multiset, then the sum identity follows by Jacobi and p''=2Σ_{i<j}p_(G−i−j). That multiset is available from the ordinary deck by taking all single deletions of all cards and dividing every multiplicity by two, so this provides a direct route to the same scalar closure. No individual pairwise polynomiality hypothesis was needed for the closure theorem itself.

## 4. Exact checks on the two previous spectral shadows

Use the same 16-vertex graphs K plus false twins 14 of vertex 0 and 15 of m=2 or 3, as in the preceding notes. Retain all local edges satisfying the previous one-sided tests. For each of their perfect matchings check (2) by evaluating the cleared polynomial at 65 distinct integers 17 through 81. The polynomial degree is at most 4N−4=60, so this is exact, not a heuristic numerical test. A failing evaluation rejects it; if all evaluations agree, polynomial identity follows. Cross-check (2) separately for adjacency and complement against the two global vector/scalar cofactor equations in the original note. Exact equality of acceptance was found for every tested matching, including those rejected.

For m=2 (same counts independently for m=3 with corresponding roots):

| Chosen deleted r | Initial local matches / patterns | Scalar identity (both) matches / patterns | All pair polynomial/leading-bit tests matches / patterns | + actual two-sided card witnesses with rooted response matches / patterns |
|---|---:|---:|---:|---:|
| 0 | 16 / 4 | 4 / 2 | 4 / 2 | 2 / 1 |
| m | 16 / 4 | 4 / 2 | 4 / 2 | 2 / 1 |
| 12 | 768 / 12 | 8 / 2 | 8 / 2 | 8 / 2 |
| 13 | 64 / 16 | 16 / 4 | 64 / 16 | 8 / 2 |

The polynomial/leading-bit column requires both exact T_yv and monic double-deletion polynomial in both adjacency and complement for all y<v, not their occurrence in actual cards. The last column requires the paired deletion polynomial and reciprocal rooted identity to be witnessed in both actual D,E with correct degree. For these examples combining that witness test with scalar closure leaves the same counts as the witness test alone. This is not asserted to hold generally; no common-neighbor or three-deletion filters were used here. The last two patterns for fixed roots 12,13 are in one Aut(C)-orbit by the explicit permutations of the preceding checkpoint. Again, these are illustrative tests, not numerical-instance targets.

Reproduction pseudocode: compute p,B and adj from the Faddeev–LeVerrier matrices (store the entire T_k matrix at each step, rather than only its row sums). For each local match use the existing root square and open-response filters. Enumerate perfect matchings by assigning unused card occurrences in row order. Compute the sum in (2) via the stored coefficient arrays or exact integer Horner evaluation at the stated points. For pair T and p_DE tests divide polynomials exactly by monic c,p with zero remainder, test the leading coefficients and degrees; for the last column loop over actual vertices of D and E, requiring simultaneous paired deletion-polynomial values, the degree difference and the rooted identities. All actual matching edges were retained. No numerical eigensolver used and no new computer-intensive search.

## 5. Sources and gate

The classical basis is Jacobi's complementary minor identity, symmetric-matrix interlacing, and rooted resolvent/adjugate reconstruction (Tutte, Hagos, Godsil–McKay, as linked in the preceding note). Related primary work checked: [Lv–Wang–Wang–Zhang 2026 spectral reconstruction](https://doi.org/10.1016/j.laa.2025.09.020); [Hagos 2000](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf); [Can One Hear a Matrix? Recovering a Real Symmetric Matrix from Its Spectral Data](https://doi.org/10.1007/s00023-021-01135-z), related inverse spectral minor and sign reconstruction; [Computing the determinant of a signed graph](https://doi.org/10.1515/math-2023-0188), related signed extension and projectors. No identical scalar closure in ordinary-card matching was found in the inspected search results. The proof is an elementary consequence of known identities plus the candidate block structure; novelty not established. It does not imply uniqueness of the ordinary deck nor a general solution. The consolidated result remains on research pending independent review, #2397.
