# Erdős #723 — checkpoint 03
Erdős dot 4; 2026-12-06 16:55:46 UTC check-in. Unreviewed local criterion only, no target resolution and no remote write.

## Sharp-prime local completion of specified Boolean rows
Put v=n²+n+1, k=n+1, let p divide n exactly once, and assume the augmentation quadratic space modulo p is split. This is automatic for every n passing Bruck–Ryser at its sharp primes (checkpoint 02). Let t<v and prescribe t Boolean line rows b_i of weight k and pairwise intersection one. Let H be the sum-zero lattice over Z_p, Q its squared norm divided by 2, 1 the all-ones column, and define:
* x_i=e_i−1/v·1 (positions of the prescribed rows, renumbered consecutively);
* y_i=b_i−k/v·1;
* E=span of y_i mod p in H/pH.

Question here: can we complete these particular rows to a Z_p matrix with both sums k and both Gram equations nI+J? Newness not determined. Exact proposed criterion: **yes unless all three conditions below hold**, in which case no such completion exists:
1. t≡v mod p (equivalently t≡1 mod p);
2. sum_i y_i =0 mod p;
3. z=(sum_i y_i)/p, reduced mod p, belongs to E.

### Proof
Use T on H to denote the augmentation component of A^T, so the prescribed rows are equivalent to Tx_i=y_i and full Gram means Q(Tx)=n Q(x). Vectors x_i are independent mod p: the coordinate vectors of a combination vanish outside {1,…,t} before projection, so they cannot become a nonzero multiple of 1. The equal row weights and intersections imply Q(sum c_i y_i)=n Q(sum c_i x_i) identically, including in characteristic two via the integral quadratic forms. Hence E is totally singular.

Any T has image M which contains pH (T*T=nI and TT*=nI, n/p a unit) and whose mod-p image W has dimension (v−1)/2 by checkpoint 02. W is a maximal totally singular space containing E. Conversely take any such W and take M its inverse image in H. Then (M,Q/n) is unimodular and isometric to (H,Q): choose a hyperbolic basis mod p with first half spanning W; lift it as in checkpoint 02; then M has basis (e_j,p f_j) for that hyperbolic basis (e_j,f_j), and its scaled form is a sum of hyperbolic planes with a unit multiplier. The prescribed map x_i→y_i extends to an isometry (H,Q)→(M,Q/n) if the y_i are independent mod pM. For this extension, reduce the isometry on those vectors mod p and apply the finite-field Witt extension theorem for a nonsingular quadratic space (use the quadratic version at p=2). Lift with prescribed columns fixed: choose a domain basis beginning with the x_i, choose a mod-p lift giving exactly the prescribed first t columns, then correct at each digit via B(Sx,Xx) as in checkpoint 02. The discrepancy polynomial has no monomial supported on the first t variables. It can therefore be written as x^T R x with the first t columns of R zero, and X can be chosen with those columns zero. Necessity of independence in M/pM follows since any T is an isomorphism of modules H→M.

It remains to ask when E can be extended to a W giving independence in M/pM. A dependence coefficient vector c mod p must lie in the relation space K={c:sum c_i y_i=0 mod p}; write w_c=p^(-1) sum tilde(c_i)y_i in H, where coefficients are lifted arbitrarily. The dependence holds mod pM iff w_c mod p is in W. This membership is independent of the lifts, since changes are in E. Since W⊂E^perp, necessarily B(w_c,y_j)=0 mod p for every j. But B(w_c,y_j)=(n/p) B(sum tilde(c_i)x_i,x_j), and the Gram of the x_i is I_t−J_t/v. Its mod-p radical is zero unless t≡v mod p, when it is precisely the span of the all-ones coefficient vector. Therefore the only possible obstruction is the all-ones relation. If this relation exists, z mod p belongs to E^perp. Every W containing E must contain it if z is in E. Otherwise choose W not containing z: in the split quotient E^perp/E, the two complementary maximal totally singular subspaces of a hyperbolic basis intersect trivially, so at least one avoids the nonzero class of z. Pull it back to W. This proves the criterion.

### Consequences and limits
- A collection of t prescribed rows with t not 1 mod p is always completable in the relaxed local problem at a sharp prime. So is every collection that gives no all-ones centered mod-p relation. This is stronger than bare Gram feasibility, but no patch over different primes or Booleanity of the missing rows follows.
- For a full pencil of n+1 rows concurrent at point P, sum b_i=1+n e_P and sum y_i=n(e_P−1/v·1). The centered lines reduce to functions constant on each off-P arm; more precisely if an element of E vanishes off P then all its linear combination coefficients equal the common projection constant, and it also vanishes at P since n+1≡1 mod p. Therefore e_P−1/v·1 is not in E: it has off-P value −1/v, so any coefficients reproducing this value there would force value −1/v at P as well. The obstruction is absent and a full pencil always lifts at a sharp prime under the split hypothesis.
- Next turn: look up overlap in Verheiden, test the criterion against actual planes and nonextendible partial row sets, and look for a geometric argument forcing the exceptional relation or gaining constraints at nonsharp primes. Preserve distinction between local obstruction on a given row pattern and exclusion of an entire order.

## Source audit this turn
Checked publisher record for E. Verheiden, *Integral and rational completions of combinatorial matrices II*, https://doi.org/10.1016/0097-3165(79)90046-3. Get full text or author thesis before declaring independence. Checked catalogued symmetry-restricted and equivalent formulations, and ProofAtlas's evidence status (its rank-increment step is explicitly unproved; verify no actual full document). None settles the full statement. No claim until deep audit and repository access are both in place.

### Arithmetic threshold and exact sanity checks
When the all-ones relation holds, the norm of the divided sum is
Q(z) = n t(v−t)/(2 v p²).
If z is in E modulo p then its norm vanishes modulo p. As p divides n sharply and t≡v≡1 mod p, an actual obstruction therefore requires t≡v mod p² for odd p, or t≡v mod 8 for p=2. In the latter case integrality of the same norm already forces t≡v mod 4 whenever the relation exists. These constraints are necessary, not sufficient.

verify_partial_rows.py checked all 126 nonempty proper row subsets of PG(2,2), all 8,190 of PG(2,3), and 3,000 selected subsets of PG(2,5), along with ten synthetic full-pencil patterns (orders 10, 12, 15, 18, 20, 24, 26 at suitable sharp primes). It found 30 all-ones relations total, with none obstructing as expected. These tests do not exercise the blocked branch; need an explicit nonextendible partial configuration, or investigate whether it is locally impossible to enter that branch for the stated Boolean row conditions.
