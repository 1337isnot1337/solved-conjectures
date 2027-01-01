# Repeated hidden eigenspaces as totally positive number-field quadratics

1 January 2027. Research on Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This removes the multiplicity-free hypothesis of the [irreducible residual sign reduction](ORDINARY-CARD-IRREDUCIBLE-RESIDUAL-SIGNS.md). It gives exact conditional field-norm pruning of candidate assignments, including rationality obstructions that real spectral checks miss, and a candidate bound depending on the hidden multiplicities, not their algebraic degrees. These are structural reductions and sufficient uniqueness certificates; general reconstruction is unresolved.

## 1. A field-valued positive Gram form for every residual factor

Use the refined ordinary-card setting: A0 is the adjacency of the chosen card, R0=(zI−A0)^(-1), b_obs the fixed rational observation projection, and the unknown residual r=b−b_obs belongs to the rational invariant space K=U^perp∩ker Q(A0). Its full scalar transfer B_res=N(z)/Q(z) is known, in reduced form with square-free Q. Write Q=product of distinct rational monic irreducibles F. The spaces K_F=K∩ker F(A0) are invariant and orthogonal and their direct sum is K.

Fix one nonconstant factor F, and set d=deg F and E=Q[z]/(F), writing theta for the residue class of z. Since F(A0) vanishes on K_F, polynomial evaluation makes K_F a vector space over E, where multiplication by theta acts as A0. Let m=dim_E K_F, so dim_Q K_F=m d. All embeddings of E are real since the roots of F are eigenvalues of a real symmetric matrix.

Pick an E-basis u_1,...,u_m consisting of rational vectors in K_F. It can be found by adding rational vectors whose orbit spans under A0 increase the generated dimension by d. The vectors A0^k u_a, 0<=k<d, form a Q-basis. At a root lambda of F, projection of this spanning set to the corresponding real eigenspace within K_F shows that E_lambda u_1,..., E_lambda u_m span it, because all powers contribute scalar multiples lambda^k. This eigenspace has dimension m: the characteristic polynomial on K_F is F^m by the E-module structure, and A0 is diagonalizable. Hence the projected m vectors are independent at *every* embedding.

For any rational scalar proper function with denominator dividing F, represent its residue at each conjugate root by an element of E: if the function is a(z)/F(z), allowing vanishing numerator, its residue element is a(theta)/F'(theta). This is valid even when the fraction is zero. Similarly the residue of B_res at the roots of F is represented by

    rho = N(theta)/Q'(theta).

Define an m-by-m symmetric matrix H over E by taking the residue elements of u_a^T R0 u_b. Under the embedding theta→lambda it is the Gram matrix of the independent real vectors E_lambda u_a, by the spectral expansion of R0. Thus H is positive definite at every real embedding. In particular it is invertible over E. Also rho is strictly positive under every embedding, because every root of F occurs with nonzero residue in the reduced scalar transfer, which is a sum of squared projections of the actual residual.

Every rational residual component in K_F is uniquely

    r_F = sum_a g_a(A0) u_a,  g_a in E,

using the degree-less-than-d representative polynomials. Its scalar transfer agrees with the prescribed residues for this factor exactly when

    g^T H g = rho.                                      (1)

One implication follows by evaluating at every lambda. Conversely equality in E ensures the equality at every embedding, hence of all the residues of the proper transfer; the denominator divides F and no polynomial part remains. Different factors have no mixed terms. This is an exact field-valued quadratic equation valid for arbitrary hidden multiplicity m. When m=1 it reduces to the square-root sign theorem already recorded.

## 2. Observable rows give finite lists of E-linear constraints

For actual card vertex j form the E-row ell_j with entries the residue elements of e_j^T R0 u_a at F. Under any embedding these rows are the rows of the matrix whose columns E_lambda u_a are independent. It follows that the ell_j span the full E-dual: an m-by-m minor nonzero at an embedding is a nonzero field element, and at least one exists by rank m.

For a retained candidate full paired type i at row j, the prior transfer identity gives T_ji=(f_i−P y_j)/f_v, where y=R0 1. Subtract the known observed transfer t_j=(R0 b_obs)_j, extract its F-part in the proper partial fraction decomposition for Q, and denote its residue element c_ji in E. Discard any edge with a polynomial part or a pole outside Q in T_ji−t_j. Every ordinary-deck mate must assign a type at j satisfying

    ell_j g = c_ji.                                    (2)

Let V_j be the finite set of distinct c_ji values over the still-permitted types at j. If ell_j=0 only value zero is possible. These lists can use all previous actual-card support/reciprocal tests, and exact LP bounds on assignment variables can further remove impossible candidates. A group R with known sum of full numerators likewise gives a fixed value of sum_(j in R) ell_j g by the prior residue observation formula. Such group observations are already zero for directions included in U; additional forced assignment information can be used without assuming an unproved global alignment.

## 3. Exact conditional minimum-energy test

Take any collection of proposed linear observations on this factor, for example values from several candidate edges at distinct actual rows. Solve their linear equations over E. If inconsistent, the joint choice is impossible. Otherwise retain an independent row basis L of rank k with compatible right-hand column c. (For k=0 use g0=0.) Set

    G = L H^(-1) L^T,
    g0 = H^(-1) L^T G^(-1) c,
    q = rho − c^T G^(-1) c.                            (3)

The matrix G is positive definite at every embedding: H is, and L has full row rank at each embedding because a nonzero E-minor remains nonzero under every field embedding. Thus all inverses exist. We have Lg0=c and for h in ker L,

    h^T H g0 = 0.

Accordingly the solutions of the linear equations are exactly g=g0+h and the norm condition is

    h in ker L,   h^T H h = q.                         (4)

This gives the following exact deductions.

* If q is negative at even one real embedding, the proposed observations are impossible. A rational field element's signs at its real embeddings can be tested with exact real algebraic arithmetic.
* If q=0 at one embedding, q=0 in E by injectivity. Positive definiteness then forces h=0 at that embedding, so all its field coordinates are zero. Hence g=g0 is the unique possible full component. This is true at arbitrarily high multiplicity and propagates exact values ell_j g0 to every remaining row.
* If q is positive at every embedding and k=m, the constraints are impossible, because ker L=0.
* If q is positive and k=m−1, pick a nonzero E-vector u spanning ker L. All possible remaining vectors are h=t u, where

      t²=q/(u^T H u).

  This nonzero field element must be a square in E, not just positive in every real embedding. Factor the degree-two polynomial X²−q/(u^T H u) over E: if no root exists, the branch is impossible; otherwise there are exactly two possible h. Rationality may exclude a branch even when every real spectral norm inequality holds.

These deductions are conditional on the proposed observations only. They do not assume that each local permitted type can coexist with all others. They add necessary constraints to the assignment polytope: if a joint set of s distinct candidate edges cannot coexist by (3)–(4), then the sum of their occurrence/type assignment indicators is at most s−1 for every actual deck mate. This is an ordinary linear exclusion constraint, whether the impossibility came from a negative embedding, inconsistent linear equations, or a nonsquare. With a forced component, disallow all other residue values in each row before repeating the full-card LP and matching checks. Such deductions are valid for the full binary reconstruction problem; adding them may cut fractional points, which were only a relaxation.

For one row ell≠0 with candidate value a, the quantity q is simply rho−a²/(ell H^(-1)ell^T). This is the sharp residue-level leverage inequality, here simultaneously at all conjugate roots. The equality rule propagates an entire factor, not just the observed coordinate.

### An arithmetic cut two dimensions before full rank

If k=m−2, diagonalize the restriction of H to ker L over E by ordinary Gram orthogonalization, obtaining

    a x² + b y² = q,

where a,b are nonzero and totally positive. Suppose a finite prime of E has a normalized discrete valuation v, with b/a a valuation-unit, and the residue of −b/a a nonsquare in its residue field (use odd residue characteristic). Then a necessary condition for a solution is

    v(q/a) is even,                                   (5)

when q is nonzero. Indeed if x,y are not both zero, put t=min(v(x),v(y)) and divide by a local uniformizer to that power. At least one normalized variable is a unit. The reduction of x_norm²+(b/a)y_norm² cannot vanish: if y_norm is a unit this would give a square root of −b/a in the residue field; otherwise x_norm is a unit and its square is nonzero. Therefore the original sum has valuation exactly 2t. This contradicts an odd v(q/a). The proof uses the localized valuation ring, not integrality of the graph vector in arbitrary field coordinates. Thus this standard binary quadratic-form norm obstruction provides another exact local exclusion test, even when q is totally positive. We do not assert that passing these finitely chosen prime tests is sufficient for rational solvability.

## 4. Finite candidate bound independent of the algebraic degrees

For any factor F of hidden field dimension m, choose m−1 independent coordinate rows ell_j (the spanning property of §2 guarantees their existence; for m=1 choose none). For each chosen row, assign any value in its list V_j. There are at most the product of these list sizes possibilities. For each joint choice equations (3)–(4) have at most two rational-field solutions, by the previous section (including the zero-budget single solution and inconsistent branches). Thus every actual residual component lies in an explicitly constructible list of size at most

    2 * product_(chosen rows j) |V_j|.                  (6)

There is no need to choose eigenvectors or signs separately for each real root. The number of independent row observations needed is m−1, not m d−1.

If some independent observations are already forced, first include those equations at no branching cost; choose additional independent rows until rank m−1, or if rank m is known, solve the linear system immediately. Any zero-budget deduction can stop that factor earlier. Among possible coordinate sets, choosing a set of least product of list lengths makes the bound tighter; no optimal-choice assumption is needed for the proof.

For the entire residual, multiply these bounds over factors, and assemble b=b_obs+sum_F r_F using the rational basis representations. If there are s factors, with hidden field dimensions m_F and at most n−1 distinct values per row, the crude total bound is

    2^s (n−1)^(sum_F (m_F−1)).

This can exceed naive binary enumeration in an unfavorable regime, and is not claimed as a uniform efficiency improvement. It is useful when hidden factors have large algebraic degree and few independent hidden eigendirections, including repeated original eigenvalues. The stronger list-dependent bound (6) uses actual ordinary-card information. For one factor of multiplicity two, for example, only one coordinate's finite residue list is needed, regardless of its algebraic degree; this is a structural observation, not a claim of unconditional uniqueness at that multiplicity.

Discard assembled candidates failing binary adjacency, full paired spectral inventory, or the actual ordinary-card multiplicities. Every genuine mate occurs in the list, so if all surviving candidates are identified by actual-card automorphisms, reconstruction follows. In the strongest use, equations (3)–(4) and LP matching cuts force every residual factor without enumeration. In general they may leave several nonisomorphic candidates requiring further ordinary-deck constraints; no assertion that the remaining candidates share the deck is made until that test succeeds.

## 5. Audit and prior-art scope

The linear algebra of eigenprojected coordinate bases has classical overlap with graph spectral star-set theory; see Cvetković–Rowlinson–Simić, [An Introduction to the Theory of Graph Spectra, Chapter 5](https://doi.org/10.1017/CBO9780511801518.006), whose definition uses coordinate projections spanning an eigenspace. We use a star-set-like rank condition on the *refined rational residual factor*, and the full ordinary-deck assignment supplies finite alternative residue values at the coordinate rows. Wang–Wen–Guo (EJC 2025), Sciriha–Borg (LAA 2024) and Lv–Wang–Wang–Zhang (LAA 2026) were checked for related rooted spectral and irreducible-factor reconstruction in the previous notes. Fresh targeted searches for spectral reconstruction, repeated hidden eigenspaces, number fields, quadratic norm and star complements found these classical connections but did not verify the exact residual field-norm assignment cuts and candidate bound above. Positive definite Gram minimization, number-field square tests, discrete-valuation norm obstruction and the spectral theorem are classical tools, not claims of new general algebra. Bounded review only; priority is uncertain.

Audit: the E-basis gives independent projected vectors at every embedding by the dimension argument, so positive definiteness and all matrix inverses in (3) are justified. Rational scalar residue elements are defined by simple poles and denominators coprime to F'; none of the formulas require choosing numerical conjugates. The full residual scalar norm is enforced factor by factor since the invariant spaces are orthogonal. Finite row lists are from necessary deck-derived candidate transfers, not guessed surviving labels. Equality at one embedding gives a genuine equality in E, and the rank-m−1 branch requires a square in E, not just a real root. The prime obstruction explicitly assumes a valuation-unit and a nonsquare residue and proves the parity claim for arbitrary field-valued coordinates. The list bound includes every actual mate but gives only a necessary list before all ordinary-card checks.

Self-audited partial structural research on arbitrary graph order and hidden multiplicities. No independent mathematical review, formal verification, complete conjecture resolution or priority claim. Keep on research pending review.
