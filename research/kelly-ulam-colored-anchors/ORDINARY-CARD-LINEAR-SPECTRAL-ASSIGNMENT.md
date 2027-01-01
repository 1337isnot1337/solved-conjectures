# An exact linear spectral-assignment formulation from one ordinary card

1 January 2027. Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This is a new proposed reduction of the remaining ambiguity to a rational polytope. It is not a proof of the full conjecture, and does not assume the polytope is integral. It strengthens the [point–line incidence test](ORDINARY-CARD-POINT-LINE-INCIDENCE.md) without a bound on walk rank, residual degree, eigenvalue multiplicities or response-class sizes.

## 1. A finite rational linear system

Use the notation of the preceding ordinary-card proofs. We are given the ordinary deck of some graph on n>=3 vertices, with full characteristic polynomial p, full common walk denominator P, and paired fingerprints (f_i,p_i) on each vertex-deleted card occurrence. Here f_i/P is the i-th entry of the full adjacency resolvent applied to the all-ones vector, and p_i is its deleted characteristic polynomial. Fix one actual card omitting v, label its vertices locally, and remove exactly its occurrence from the inventory. Its adjacency is A0, characteristic polynomial p0, R0=(zI−A0)^(-1), y=R0 1, and f_v is known. Write B=z−p/p0 and Q=p0/gcd(p,p0), the reduced denominator of B, which is square-free. Let i index distinct full surviving fingerprint types with multiplicity s_i. Let d_i be the full degree and d_j^0 the degree of actual card vertex j.

For each possible pair (j,i) define

    T_ji=(f_i−P y_j)/f_v,
    epsilon_ji=d_i−d_j^0.

Keep only pairs satisfying all of the following necessary local conditions:

* epsilon_ji is 0 or 1;
* T_ji is proper, has reduced denominator dividing Q, and Laurent coefficient at z^(-1) equal to epsilon_ji (zero is allowed);
* the closed-walk incidence identity holds exactly:

    p_i/p = (R0)_{jj} + T_ji^2/(z−B).                (1)

A genuine completion b in {0,1}^{n−1} gives such assignments by the Schur calculation in the preceding note. No labels on other cards are used.

Introduce real variables x_ji>=0 on the retained pairs, with

    sum_i x_ji=1          for each card vertex j,
    sum_j x_ji=s_i        for each full fingerprint type i.

Set the following linear expressions:

    Tbar_j = sum_i x_ji T_ji,
    b_j = sum_i x_ji epsilon_ji.

In particular 0<=b_j<=1. Add the **linear rational-function recurrence**

    (zI−A0) Tbar = b.                                  (2)

This consists of finitely many rational linear equations: Q T_ji is a known polynomial of degree at most deg Q−1, so (2) is the equality of coefficients of (zI−A0)(Q Tbar) and Qb. For Q=1 all proper T_ji are zero, and the same equation makes b zero. The variables form a bounded rational polytope C. It is nonempty because the actual graph gives an integral type assignment. Every ordinary-deck mate also gives a feasible point. Additional necessary observation equations from residue refinement or local walk bounds may be included, but are not needed for the basic theorem.

## 2. Exactness at every binary neighbor projection

**Theorem.** If x belongs to C and its projected neighbor vector b is binary, adjoining v to A0 with neighbor vector b yields a simple graph having the prescribed full characteristic polynomial p and exactly the prescribed multiset of paired open/closed fingerprints (f_i/P,p_i), including the omitted v occurrence. Moreover each row of x is supported on only one distinct fingerprint type.

The proof is not an assumption of integral assignment. It uses a spectral equality that eliminates any fractional mixing whenever b is binary.

First sum (1) with weights x_ji. Because the row and column sums are fixed, and because sum of all n deleted characteristic polynomials is p' (differentiate the determinant by its diagonal entries), we obtain

    sum_(j,i) x_ji T_ji^2
      = (z−B)((p'−p0)/p − tr R0)
      = −B'.                                            (3)

For the last equality differentiate p=p0(z−B), use tr R0=p0'/p0, and p0/p=1/(z−B). All identities are of rational functions.

For real card eigenvalue lambda, let E_lambda denote its orthogonal spectral projector and let r_ji,lambda be the residue of T_ji at lambda (zero if there is no pole there). Every T_ji has only simple real poles at card eigenvalues by the denominator test. Let rho_lambda be the residue of B there (zero if absent). We know rho_lambda=||E_lambda b_true||^2>=0 for the actual omitted-neighbor vector; this follows directly from its Schur transfer b_true^T R0 b_true. Comparing double-pole coefficients in (3) gives

    sum_(j,i) x_ji r_ji,lambda^2 = rho_lambda.             (4)

By (2), Tbar=R0 b. Hence its j-th residue is (E_lambda b)_j, and it is also the average sum_i x_ji r_ji,lambda. Apply the real scalar variance identity to each row of averaging weights and then sum over j:

    rho_lambda − ||E_lambda b||^2
       = sum_(j,i) x_ji [r_ji,lambda − (E_lambda b)_j]^2
       >=0.                                             (5)

The sum over all distinct card eigenvalues of the rho_lambda is the known omitted degree d_v: the actual binary b_true has squared norm d_v. Independently the row and column constraints and the degree-difference definition imply

    sum_j b_j = sum_i s_i d_i − sum_j d_j^0 = d_v.

Indeed the surviving full degree sum is 2|E(G)|−d_v and the card degree sum is 2|E(G)|−2d_v. Summing (5) and using completeness of the real orthogonal projectors proves the exact variance formula

    sum_(lambda,j,i) x_ji [r_ji,lambda − (E_lambda b)_j]^2
          = d_v−||b||^2 = sum_j b_j(1−b_j).               (6)

If b is binary the right side is zero. Thus every retained pair with x_ji>0 has r_ji,lambda=(E_lambda b)_j for every lambda. Both T_ji and (R0 b)_j are proper rational functions with only simple poles at card eigenvalues, so equality of all residues proves

    T_ji = (R0 b)_j whenever x_ji>0.                      (7)

Consequently in a fixed row all positively assigned full f_i are identical by the definition of T_ji. Then all assigned p_i are also identical by (1). The variables were indexed by *distinct pairs*, not occurrences, so precisely one type has positive weight in each row, necessarily equal to one. This does not claim uniqueness of occurrence matching among identical fingerprints.

Equation (5) also proves ||E_lambda b||^2=rho_lambda for every lambda, so

    b^T R0 b = B.

The new adjacency has characteristic polynomial p by Schur. Its omitted-root open-walk transfer is

    x_v^new = (1+b^T y)/(z−B).

To see that this equals f_v/P, use the full fingerprint inventory and the row/column sums:

    f_v (1^T R0 b)
       = sum_i s_i f_i − P sum_j y_j.

This identity holds both for the new b by definition and (7), and for the actual b_true by the original walk equations. Since R0 is symmetric, 1^T R0 b=b^T y, so the root transfer agrees. The other full open-walk entries are y_j+x_v^new(R0 b)_j=f_i/P for the row's unique type i. The diagonal resolvent at j yields the prescribed p_i by (1), and the new root's deleted characteristic polynomial is p0. This completes the proof, including the chosen root occurrence.

**Exact scope:** the theorem characterizes completions matching this paired spectral inventory (and full p) in the class obtained by adding a vertex to the selected labeled card with the chosen root fingerprint. It does *not* say every such completion has the original ordinary graph deck. The latter is a strictly stronger requirement and is still used in the reconstruction conjecture. If optional constraints have been imposed, the converse is restricted to completions satisfying them. Without additional constraints each such spectral completion yields an integral feasible x by the same Schur identities.

## 3. Polynomial-size certificates and fractional ambiguity

The system has at most (n−1)^2 assignment variables, at most deg Q+1 coefficient equations per coordinate of (2), and ordinary row/column constraints. Rational linear programming can determine the exact minimum and maximum of each b_j over C. If each lower and upper value agrees, every genuine ordinary-deck reconstruction is identical as a completion of the selected card; the common vector is binary because the actual completion is feasible.

More generally partition the actual card into its twin equivalence classes (including singletons). For each class L minimize and maximize sum_(j in L) b_j over C. If every interval collapses, all genuine binary completions have the same neighbor count in every twin class. Since any independent permutation within a twin class is a card automorphism, such binary completions are isomorphic by an automorphism fixing the adjoined vertex. This certificate allows arbitrary multiplicities and does not require unique occurrence assignment.

These are sufficient linear certificates even if C has fractional vertices. An affine nullspace test is a quicker sufficient version: compute the homogeneous difference equations of (2) and the row/column constraints, and check whether their b-projection is zero or is contained in the span of differences within card twin classes. Exact LP can additionally use nonnegativity and thus be stronger. Any reconstruction obstruction surviving these certificates must be a binary neighbor projection in the polytope not exchanged by an actual-card automorphism, not merely an arbitrary alternating cycle of the point–line graph.

Equation (6) describes precisely the failure of an arbitrary fractional solution to match the nonlinear spectral norms; it does not prove fractionality impossible. In particular each (5) is a necessary spectral inequality which follows from linear feasibility automatically, even when hidden eigenvalues repeat. The common denominator need not have degree one. At a binary projection the entire spectral norm constraint and all consistency of the chosen fingerprint transfers follow without imposing quadratic equations. This is the reason the linear reduction is stronger than just a finite neighbor enumeration.

## 4. A useful one-hidden-factor consequence

If the prior residue refinement gives Q_res=z−lambda, every feasible *ordinary-deck* neighbor vector has b=b_obs+r with r in the residual eigenspace K. For each card vertex j, and for a hypothetical bit e=0 or 1, the only possible transfer is

    T_j(e) = (R0 b_obs)_j+(e−b_obs,j)/(z−lambda).

Thus both full fingerprints for that vertex can be computed explicitly from its two hypothetical bits (discard impossible types). In the basic assignment model restricted by these necessary transfers, each unresolved row has two distinct possible types, differing in full degree by one. Each row can be represented as a directed edge from its zero-bit type to its one-bit type, with prescribed type counts equivalent to a flow-balance condition; parallel edges are allowed. Bit differences of any two feasible binary assignments lie in the circulation space of this graph and in K. The intersection being zero or contained in twin differences gives reconstruction.

In the merged geometric incidence graph *within each residue*, a card line has at most two point neighbors: equal full degree in one residue gives the same monic full numerator, and distinct closed fingerprints with the same first coordinate cannot share a line. Its two possible degrees are consecutive. Any simple cycle therefore has even many line nodes (degree steps +1 or −1 sum to zero), and because the type graph is C4-free its length is at least eight and divisible by four. If every full degree inside each residue has only one paired fingerprint type, that merged graph is a forest: each degree-two geometric line subdivides an edge between consecutive integer degrees, and two distinct lines cannot contain the same pair of points. Degree-one line nodes are leaves. Identical line nodes in the same residue are merged only with equal admissible typewise data; arbitrary vertex-specific extra pruning must not be used to assert that a split type graph is C4-free. The preceding note's fixed-flow and twin/spectral refinement criteria then apply (they may still leave nonexchangeable fibers).

## 5. Audit and prior-art scope

The underlying full p and paired open/closed invariants are classical: Godsil–McKay [1981, Theorem 2.4](https://users.cecs.anu.edu.au/~bdm/papers/SpectralReconstructibility.pdf), and Hagos [2000](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r12). Wang–Wen–Guo [2025](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i4p33) gives matrix characterizations of rooted generalized cospectrality and powerful almost-controllable-card results, and Sciriha–Borg [2024](https://www.um.edu.mt/library/oar/handle/123456789/116150) supplements a feasible labeled card with eigenspace invariants. The recent [Spectral reconstruction problem revisited](https://www.sciencedirect.com/science/article/abs/pii/S0024379525003933) studies determination from full/deleted spectra; its publisher abstract/snippet was checked, not its complete algorithm or proof. Fresh targeted searches for one-card spectral reconstruction, doubly stochastic / linear-programming assignment, walk responses and rooted cospectrality did not verify the exact linear-assignment and binary-projection variance identity above. This is bounded prior-art review; no novelty or priority certification.

The central audit points are: all edge data are known before solving; weighted incidence uses row and column sums; derivative p' counts every deleted occurrence, removed exactly once; poles are simple and real before reading double-pole coefficients; taking residues at each eigenvalue is justified by a rational identity; Jensen is applied to real coefficients with nonnegative row weights; binary b is explicitly required for equality in (6); equality of simple-pole residues plus properness proves equality of transfer functions; and root transfer is verified, not assumed. No actual assignment of surviving vertices across different cards is used, and no LP integrality is asserted.

Self-audited proposed general structural reduction and reconstruction certificates, without independent review, Lean certification or an unrestricted proof. General Kelly–Ulam remains open. Keep on research pending review.
