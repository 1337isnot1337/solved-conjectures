# Irreducible hidden factors: exact sign reduction and ordinary reconstruction criteria

1 January 2027, Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The previous [iterated ordinary-card refinement](ORDINARY-CARD-ITERATED-RESIDUE-REFINEMENT.md) leaves an explicit rational invariant residual subspace. We now give a finite number-field reconstruction of its possible vectors when that residual representation is multiplicity-free, even when the original graph/card walk ranks are small or their spectra have repetitions. This uses the classical fact that rational scalar sign multipliers on an irreducible eigenspace are common across conjugates. The new aim is to extract the branches from the ordinary deck, couple them to the paired spectral-assignment polytope, and obtain exact reconstruction certificates. General Kelly–Ulam remains open.

## 1. Rational residual data

Use the notation of the residue algorithm: A0 is the adjacency of a fixed actual card, R0=(zI−A0)^(-1), b the unknown binary omitted-neighbor vector. The invariant rational observation space U (containing the card all-ones walk space) and known projection b_obs have been determined by full-deck transfers. Every ordinary-deck mate, aligned on the chosen card, has the same b_obs. Its residual r=b−b_obs lies in

    K=U^perp ∩ ker Q(A0),

where Q is the square-free reduced denominator of the exact known scalar residual transfer

    B_res=r^T R0 r=N(z)/Q(z).

K is invariant under the symmetric A0. Suppose Q is nonconstant, and factor it into pairwise distinct monic irreducibles over the rationals,

    Q=F_1 ... F_s.

Let K_h=K∩ker F_h(A0). These rational invariant spaces are pairwise orthogonal and their direct sum is K, by the real spectral theorem and coprimality. The essential hypothesis of this note is

    dim_Q K_h = deg F_h  for each h.                    (1)

In other words every spectral root appearing in Q has multiplicity one *within K*. The full card adjacency may have higher multiplicity, since observed components and invisible components absent from Q have already been removed. The real dimension equals the rational dimension here because the spaces are kernels of rational matrices. If Q=1, r=0 and reconstruction is already immediate.

## 2. Extract one exact rational representative per factor

Choose any nonzero rational u_h in K_h. It is cyclic for A0 on K_h: its minimal annihilating polynomial divides the irreducible F_h, is nonconstant, and therefore is F_h. Thus the vectors u_h,A0 u_h,...,A0^(deg F_h−1)u_h form a rational basis of K_h. Write the actual residual component there as

    r_h=g_h(A0)u_h,   g_h in Q[z], deg g_h<deg F_h.

The projection of the rational vector r onto K_h is rational (solve its rational Gram system), so g_h is rational. The reduced denominator of u_h^T R0 u_h is exactly F_h, since cyclicity and real spectral residues imply every root of F_h is visible in u_h. Compute

    u_h^T R0 u_h = N_h(z)/F_h(z).

For a root lambda of F_h, let E_lambda be the card spectral projector. Its component on K_h is a real line; the squared residue of r there is

    Res_lambda B_res = ||E_lambda r_h||²
                     = g_h(lambda)^2 ||E_lambda u_h||².

All denominators are nonzero at the required roots after using the simple-pole residue formula. In the number field E_h=Q[z]/(F_h), this identity determines

    g_h(z)^2 =
      N(z) F_h'(z) / [Q'(z) N_h(z)] mod F_h.            (2)

The inverses exist: Q is square-free and N_h has no common factor with F_h; N has no common factor with Q. The field element on the right is nonzero and is a square because the actual rational graph exists. There are exactly two square roots in the field, g_h and −g_h, since in a characteristic-zero field X²−a has at most two roots and a nonzero root and its negative are distinct. Choose either root using exact algebraic arithmetic (equivalently factor the degree-two polynomial over E_h), represent it by its unique rational polynomial of degree less than deg F_h, and write

    v_h=g_h(A0)u_h.

These vectors v_h are now explicitly known rational vectors, each nonzero, mutually orthogonal, and in their respective K_h. No arbitrary signs of numerical eigenvectors have been matched, and no sign is chosen separately for conjugate roots.

**Sign theorem.** Every ordinary-deck neighbor vector on the chosen card is of the form

    b=b_obs + sum_h sigma_h v_h,   sigma_h in {−1,+1}.   (3)

Conversely every vector in (3) has the prescribed projection to U and exactly the prescribed scalar residual transfer B_res. Indeed the sums over orthogonal invariant K_h have no cross terms, and reversing a factor preserves its transfer. The converse is only about these spectral observations: the vector may fail to be binary, fail the paired full spectral inventory, or fail the whole ordinary deck. Thus there are at most 2^s candidates, controlled by the number of distinct irreducible residual factors rather than their degrees or the graph order. This is an exact symbolic reduction, not a finite-order search.

Equivalently, relative to any one valid completion, the other candidates are obtained by rational orthogonal reflections I−2 Proj_{K_h}, commuting with A0 and fixing U. The rationality/sign fact itself is classical in spectral graph theory; our extraction (2) specifies the actual unknown component from the ordinary-deck residual transfer.

## 3. Use the full paired inventory to constrain signs, before enumeration

The sign reduction can feed into the earlier [linear spectral-assignment polytope](ORDINARY-CARD-LINEAR-SPECTRAL-ASSIGNMENT.md) and the actual-card coupling. Define the known proper rational functions

    t_j=(R0 b_obs)_j,   w_jh=(R0 v_h)_j.

For a candidate edge (j,i) with full paired fingerprint (f_i,p_i), the required transfer T_ji=(f_i−P y_j)/f_v must obey

    T_ji − t_j = sum_h sigma_h w_jh.                    (4)

Each nonzero w_jh has denominator exactly F_h: it is a proper function with denominator dividing F_h, and irreducibility forces that denominator unless the entire function vanishes. Therefore proper partial fractions for the pairwise coprime F_h are unique. For every candidate edge, compute the partial fraction pieces of T_ji−t_j. If any piece outside the allowed factors occurs, or a piece for F_h is neither +w_jh nor −w_jh, discard the edge. If w_jh=0 the piece must vanish, and that row imposes no sign for that factor. If w_jh≠0, a retained edge specifies exactly one sign sigma_h. The tests are finite rational polynomial operations. They do not rely on unknown global assignments.

A nonzero v_h is cyclic on K_h, so w_jh vanishes identically exactly when coordinate j annihilates the whole K_h; equivalently its rational orthogonal projection of e_j onto K_h is zero. This follows by expanding the rational function at infinity and using the cyclic spanning vectors A0^k v_h. Thus the *visible factor set at a row* is intrinsic and may be found before choosing the square-root signs.

Introduce one variable alpha_h in [0,1] representing the positive sign, and for every actual card row j seeing h require

    sum_(i: retained edge (j,i) prescribes + for h) x_ji
          = alpha_h.                                  (5)

These are extra linear necessary constraints: a genuine ordinary-deck mate supplies alpha_h=0 or 1. The equation enforces the same factor decision across all surviving vertices. The earlier recurrence and row/column sums remain in force; the full-card two-deletion variables may also be retained. This is stronger than putting independently signed partial fractions at each vertex. At any point satisfying (5) with every alpha_h binary, all positive edge assignments in each row give exactly the transfer in (4), and its fingerprint is fixed by the two Schur identities. Every such point has the binary neighbor vector in (3), since the edges' leading Laurent coefficients are in {0,1}. At fractional alpha_h we do not assert integrality or exactness. If LP bounds force all alpha_h, then the only value at each is a binary one (a genuine mate is feasible), and all actual ordinary mates agree on b. More generally the earlier twin-count criteria apply.

A direct polynomial logical certificate is possible when every row sees at most two factors. For each row j enumerate its at most four local sign patterns. Use (4) to compute the transfer, then the required full fingerprint P y_j+f_v T, p R0_jj+p0 T² and the leading adjacency bit. Retain the patterns which give an actual admissible paired type and bit 0 or 1. A forbidden pattern on one or two Boolean variables is excluded by a clause of length at most two. Taking all rows gives a 2-SAT instance of size polynomial in the given inventory. Every actual mate is a satisfying assignment. If the 2-SAT instance has exactly one assignment (equivalently each factor is forced; this can be checked by fixing each sign in turn), (3) determines the omitted neighbors and proves ordinary reconstruction. In general there may be many satisfying assignments and some may not respect the full type multiplicities or deck. It is not correct to call these spectral candidates ordinary mates merely from 2-SAT. The exact multiplicities can be imposed by the assignment constraints (5), or checked on the finite sign list.

## 4. A restriction on simultaneous sign flips

Fix any one binary vector b in the sign family. Let s_h denote its current sign. If flipping a subset I of factors leaves another binary vector, set

    delta_I=−2 sum_(h in I) s_h v_h.

Every delta_I coordinate is either zero or 1−2b_j, so any two valid flip differences have nonnegative coordinatewise products, and

    |supp delta_I ∩ supp delta_J|
      = <delta_I,delta_J>
      = 4 sum_(h in I∩J) ||v_h||².                      (6)

The last step uses orthogonality of the factors. Hence disjoint valid factor subsets have disjoint changed vertex supports; their union is again a valid *binary* sign flip. If I⊆J are both valid, (6) says supp delta_I⊆supp delta_J, so J\I is itself a valid binary sign flip. These statements concern binary vectors with the prescribed spectral observations; full paired inventory/deck need not survive the unions or differences. In particular individually valid factor flips act on disjoint actual vertex sets, no matter how large the factor degrees are. This can reduce the sign search and focus attention on simultaneous coupled flips.

One must not infer closure under intersection for arbitrary overlapping factor subsets from this argument. Orthogonal factor cancellation can affect the binary condition; only the disjoint/nested consequences above follow.

If the residual polynomial is a single irreducible factor (of any degree) satisfying (1), there are just two candidates b_obs±v_1. If both are binary, their common midpoint b_obs takes only values 0, 1/2, 1, and their difference is ternary supported exactly on the midpoint-1/2 coordinates Z. In particular, before checking other deck cards, if b_obs has a different value anywhere then exactly one candidate is binary (existence is guaranteed). When both are binary, F_1(A0) annihilates their difference delta. Its entries reduce modulo 2 to 1_Z, so necessarily

    F_1(A0) 1_Z = 0 mod 2.

Here F_1 is monic integral because it is an irreducible factor of the monic integer characteristic polynomial. Failure of this modular test proves ordinary reconstruction as well. If both are binary and the difference is supported only on within-card-twin differences, they are isomorphic by the prior criterion. Otherwise the actual paired inventory and full ordinary cards must still be checked; no claim that the two choices have equal ordinary decks.

## 5. Audit, prior-art scope and open remainder

All claims depend on (1), not necessarily simple eigenvalues of the *whole* card. An observed component of a repeated eigenspace is already fixed; when multiple hidden directions of the same eigenvalue remain in K, a single scalar norm does not determine their vector up to sign, and this proof does not apply. The denominator Q is the reduced residual transfer denominator, not the entire card characteristic polynomial. The number-field ratio is nonzero with invertible denominator and the square-root existence is supplied by an actual rational graph, not guessed from numerical values. The converse sign list preserves the stated scalar data only; the full fingerprint and deck tests remain necessary. The disjoint-support conclusion uses identical directional signs at each coordinate of two binary differences relative to the same binary vector.

Primary context: [Wang–Wen–Guo 2025, EJC 32(4) P4.33](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i4p33) gives the general rooted generalized-cospectral orthogonal-transform characterization and almost-controllable-card criteria. [Lv–Wang–Wang–Zhang, The spectral reconstruction problem revisited](https://www.sciencedirect.com/science/article/pii/S0024379525003933), LAA 729 (2026), DOI 10.1016/j.laa.2025.09.020, explicitly studies the rational commuting orthogonal matrix for **full graph** characteristic polynomials with two irreducible factors and algorithms for hyper-cospectral mates; its primary publisher introduction and theorem/algorithm snippets were checked. Their algebraic factor/sign mechanism is important prior overlap; this note does not claim it as new. The distinction here is the **observed-space residual of one actual ordinary card**, direct extraction of its component via (2), exact paired inventory sign filters and shared sign constraints (5), and the binary-support certificate. Earlier Godsil–McKay, Hagos, and the known card walk-span case remain credited in the preceding notes. Fresh bounded searches on rational orthogonal irreducible factors and rooted/spectral reconstruction found these related papers; no identical combined residual sign certificate was verified, and no priority claim is made.

A remaining general obstruction is multiplicity greater than one in a hidden factor, or several coupled factor signs surviving all paired/ordinary constraints. The full reconstruction conjecture is open. Self-audited partial research only; no independent review or formal verification. Keep on research pending review.
