# Kelly–Ulam: affine cofactor and neighbor-degree reconstruction systems

2 January 2027. **Research only; the general conjecture remains OPEN.** Arbitrary-order sufficient certificate, with an exact spectral-extension lifting lemma. Self-audited, not independently reviewed or Lean verified. No priority claim. Extends [the cofactor-matching certificate](ORDINARY-COFACTOR-MATCHING-CERTIFICATE.md) and the earlier [degree-refinement tests](ORDINARY-INVOLUTION-DEGREE-REFINEMENT.md).

## 1. Affine system on a chosen ordinary card

Use the notation and filters of the preceding cofactor note. The deck is that of G, of order N≥3. Fix one occurrence C=G−r, number its N−1 vertices arbitrarily, and retain occurrences D other than C, including repeated types as separate occurrences. For every surviving edge e=(y,D) of the cofactor bipartite graph, let a_e be its adjacency bit and Q_e, Qbar_e its polynomial roots for G and its complement.

Introduce nonnegative real numbers u_e, constrained to sum to 1 along each left row and right column. Define

    a_y = Σ_(e at y) a_e u_e,
    q_y = Σ_(e at y) Q_e u_e,
    qbar_y = Σ_(e at y) Qbar_e u_e.

A perfect matching is an integral solution of these assignment equations. Impose the following additional equations, coefficient by coefficient in x:

    (xI−A_C) q = p_C a,
    Σ_e a_e Q_e u_e = x p_C − p_G,

and for the complement,

    (xI−A_barC) qbar = p_barC (1−a),
    Σ_e (1−a_e) Qbar_e u_e = x p_barC − p_barG.

Every real graph realizing the deck gives at least one feasible integral assignment, by the proof of Section 3 of the preceding checkpoint. The second equation on either line is linear because a_e and Q_e are fixed edge data. On an integral assignment the left side is precisely aᵀq (respectively (1−a)ᵀqbar); on a fractional assignment it need not be, and we do not replace it by that nonlinear expression.

This is a rational linear system with at most (N−1)² variables and polynomially many equations. The graph and polynomial data are computable in polynomial time from the ordinary deck (truncated Hagos identities in the preceding note).

## 2. Ordinary neighbor-degree row equations

For each occurrence D=G−z let d(D)=e(G)−e(D) and h_t(D) be the number of neighbors of z of degree t in G, for 0≤t≤N−1. These data are reconstructible with the occurrence: let n_t count the vertices of degree t in the parent, determined by the multiset of d(D), and c_t(D) be the number of degree-t vertices of D. Then

    c_t(D)=n_t−[d(D)=t]−h_t(D)+h_(t+1)(D),
    h_N(D)=0.

Back-substitute from t=N−1 down to zero. This is the classical neighborhood-degree census associated with Nash-Williams, not a new invariant. It uses neither parent labels nor a common labeling of the cards.

Put c_y=deg_C(y), d_r=d(C). For every y and t impose

    Σ_(e=(y,D)) h_t(D) u_e
      = [d_r=t] a_y
        + Σ_(v adjacent to y in C) ([c_v=t](1−a_v)+[c_v+1=t]a_v).

Also impose the chosen root's census

    h_t(C) = Σ_y [c_y+1=t] a_y.

These are linear equations: the degree in the parent of a neighbor v already in C is c_v+a_v, while the only possible extra neighbor is r, of degree d_r. The formula is necessary on every integral matching induced by an ordinary-deck realization. Even if some card types coincide, their extracted degree and h_t values agree; occurrence multiplicities are preserved. The root equation similarly counts the parent degrees of the newly inserted vertex's neighbors.

**Affine reconstruction certificate.** Let P_C be the rational polytope comprising assignment, cofactor and neighbor-degree equations and nonnegativity. If each a_y has identical minimum and maximum on P_C, then C's missing neighborhood is uniquely determined by the ordinary deck, and G is reconstructible. Proof: P_C contains an actual matching of G, so the common value of each bit must be 0 or 1. Every other ordinary-deck realization admits such an assignment, and hence the same reconstruction. Each coordinate extremum can be computed by rational linear programming.

A simpler sufficient test drops nonnegativity. Write the remaining equations as M u=b, and let L be the fixed bit projection with rows L_y. If each L_y belongs to the rational row span of M, all solutions have the same bit projection. Indeed any two solutions differ by a kernel vector annihilated by all L_y. Conversely that row-span condition is necessary for constant projection on the unconstrained affine space, since the space is nonempty. Solve, or recover each bit from a row combination applied to b. Failure of this rank test says nothing conclusive about the nonnegative polytope. We can use any subset of valid equations without jeopardizing correctness, and we make no claim that P_C is an integral polytope.

## 3. Differences lie in the nonmain subspace

For two affine solutions u,u', write d=a−a', v=q−q'. The first cofactor equation gives (xI−A_C)v=p_C d. Each local edge satisfied the rooted open-response identity

    p_G B_C(y)=p_C B_G(D)−Q_e B_G(r).

Multiply by the assignments in that row and sum across rows. The column sums are all 1, so

    p_G Σ_y B_C(y)=p_C Σ_(D≠C) B_G(D)−B_G(r) Σ_y q_y.

Everything except the last sum of q_y is fixed, and B_G(r) is monic. Subtracting two solutions yields 1ᵀv=0. Consequently 1ᵀ(xI−A_C)⁻¹d=0. Expanding at infinity and using symmetry, d is orthogonal to each A_C^k 1, i.e. the walk matrix's nonmain subspace. Independently, from the root census equations, Σ_(y:c_y=t)d_y=0 for every t. This is orthogonality to each card-degree indicator, potentially stronger than orthogonality just to 1 and A_C1. The conclusion holds even on the unconstrained affine space, not only on graph extensions.

## 4. Exact binary-projection lifting inside the fractional system

There is a useful converse for the *spectral* part of the system. Suppose a feasible nonnegative assignment has a_y∈{0,1} for every y, without assuming the assignment itself is integral. Then **every** perfect matching in its positive support produces the same neighborhood and a graph extension with the prescribed parent and paired generalized spectral deck.

Proof. In each row all positively weighted edges must have bit a_y, since a_y is an average of zeroes and ones. Thus the scalar cofactor constraint becomes exactly aᵀq=x p_C−p_G. Write R=(xI−A_C)⁻¹. The vector equation gives q=p_C R a, hence

    aᵀ R a=x−p_G/p_C,
    qᵀq=p_C p'_G−p_G p'_C−p_C².

The second equality follows by differentiation: (aᵀ R a)'=−aᵀR²a. Meanwhile the local square identities and row/column sums give

    Σ_e u_e Q_e²
      = p_C Σ_(D≠C) p_D − p_G Σ_y p_(C−y)
      = p_C p'_G − p_C² − p_G p'_C.

Here p'_G=Σ_D p_D over the whole deck (including C), and p'_C=Σ_y p_(C−y). Thus for any real x outside the finite set of poles, the weighted cofactor variance is

    Σ_y Σ_(e at y) u_e (Q_e(x)−q_y(x))²
      = Σ_e u_e Q_e(x)² − Σ_y q_y(x)² = 0.

Each summand is nonnegative. Since this holds for infinitely many x and u_e is fixed, every positively weighted edge in row y has the identical polynomial Q_e=q_y. Repeating on the complement gives Qbar_e=qbar_y. The positive support contains a perfect matching: the assignment row and column sums imply Hall's condition by summing across any left subset, or the Birkhoff–von Neumann theorem applies. For any such matching, its assembled q,qbar and bits are unchanged. Section 3 of the preceding cofactor note then proves the spectral extension assertion. Its ordinary deck is not established by this argument; independent verification of isomorphism types remains necessary unless uniqueness follows from a necessary certificate.

A general variance identity also records exactly what fails if a is fractional. Let

    δ=Σ_e a_e Q_e u_e−aᵀq.

Then aᵀ R a=x−p_G/p_C−δ/p_C, hence

    Σ_e u_e Q_e²−qᵀq = −p_C² (δ/p_C)'.

The left is a sum of nonnegative weighted variances on the real axis. In particular δ/p_C is nonincreasing on any pole-free real interval. The leading coefficient of δ at x^(N−2) is Σ_y a_y(1−a_y) because that coefficient in Q_e is a_e. Thus δ vanishes identically in the binary case; it cannot vanish identically if at least one a_y is strictly between 0 and 1. This identity is a consequence of the constraints, not proof of integrality.

## 5. Exact test beyond the local cofactor criterion

Use both graphs of order 16 described in the preceding cofactor checkpoint, with false-twin copies of 0 and m, m=2 or m=3. Let r=0, or r=m. The same counts apply to r=14 or r=15, respectively. Every chosen card has 15 vertices and 23 surviving local cofactor edges. For r=0 the four ambiguous bit rows are 4,5,6,7; for r=m they are 8,9,10,11.

Direct exact integer computation gives, for m=2 and r=0 or 2:

| Equations added cumulatively | Rank of coefficient matrix | Perfect matchings satisfying equations | Distinct neighborhoods |
|---|---:|---:|---:|
| Assignment alone | 19 | 16 | 4 |
| + global adjacency cofactor | 21 | 4 | 2 |
| + global complement cofactor | 21 | 4 | 2 |
| + neighbor-degree equations (both types) | 22 | 2 | 1 |

In the last row every one of the 15 bit-projection rows lies in the rational row span of the coefficient matrix. The two remaining matchings differ only as occurrences, and the affine certificate proves uniqueness without requiring integer programming. The same ranks and forced-bit conclusions were obtained for m=3 and the corresponding r=0,3 and copies. This example strictly improves the local matching test **on these chosen cards**, and the census equations improve the global spectral-only test. It does not assert earlier criteria fail on every other card of these graphs.

Limitations were checked: for r=12 the 37-edge system has ranks 23,30,30,30; for m=2 it has respectively 768,8,8,8 integral matches, with 12,2,2,2 distinct bit patterns. For r=13 the 27-edge system has ranks 21,23,23,24, with 64,16,16,8 integral matches and 16,4,4,2 bit patterns. Some bits remain unresolved by the affine system and even by these integral equations alone. No claim the surviving alternate neighborhoods have the ordinary deck; they satisfy only the listed constraints.

Reproduction: use the explicit K edges and Faddeev–LeVerrier computation from the previous file. Keep one column for each surviving (y,D) edge. For each vertex y and exponent k=0,…,N−1 in the adjacency vector equation the coefficient of column e=(v,D) is

    [v=y] (coef(Q_e,k−1)−a_e coef(p_C,k)) − A_C(y,v) coef(Q_e,k),

with negative exponents valued zero; scalar coefficient is a_e coef(Q_e,k). Complement similarly. Neighbor-degree row coefficient is

    [v=y](h_t(D)−[d_r=t]a_e)
       − A_C(y,v) a_e ([c_v+1=t]−[c_v=t]),

root census coefficient a_e[c_v+1=t]. Right sides are obtained from the displayed equations; all their values agree with evaluation on the known matching. h_t(D) was computed by back substitution on actual card degree histograms and checked against the parent adjacency directly for all occurrences. For rank, reduce integer rows by eliminating pivot columns with cross-multiplication and divide by the gcd of each resulting row (exact rational row equivalence). Reduce each target bit row through the same basis. For integral counts in the m=2 example, enumerate perfect matchings of the small support by choosing unused right occurrences row by row and evaluate each equation; right sides can equivalently be evaluated on the known true assignment for this check. All actual matching edges survived all local filters. No floating-point eigensolvers or tolerance tests were used.

## 6. Attribution and status

- Nash-Williams's neighborhood-degree census is classical; compare Hagos, [EJC 7 R12 (2000), Section 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf), and [Arvind–Köbler–Verbitsky, arXiv:2406.09351](https://arxiv.org/abs/2406.09351), Lemma 4.
- Kocay-style covering-number linear constraints on reconstruction are studied by Oliveira–Thatte, [arXiv:1301.4121](https://arxiv.org/abs/1301.4121); those variables are covering numbers of parent graph types, unlike per-occurrence cofactor assignments here.
- [Wang–Wen–Guo, arXiv:2408.02488](https://arxiv.org/abs/2408.02488), uses regular orthogonal matrices and controllable or almost-controllable cards; [Lv–Wang–Wang–Zhang, LAA 729 (2026)](https://doi.org/10.1016/j.laa.2025.09.020) treats hypercospectral mates. [Reconstruction from one labelled card and more (2023/2024)](https://www.sciencedirect.com/science/article/pii/S0024379523003142) studies supplementary spectral data for a labeled card. The present inputs are ordinary unlabeled deck occurrences plus an arbitrary labeling of one chosen card.
- Exact searches for cofactor/matching/linear programming in ordinary graph reconstruction surfaced related work, not an identical combined certificate in the inspected sources. This is not an exhaustive priority review. The linear-programming and variance arguments are elementary combinations of established identities.

The unresolved task is to show that some card necessarily forces its neighborhood, or to find and understand genuine ordinary-deck obstructions beyond these necessary tests. General Kelly–Ulam is not resolved. No publication to main pending a consolidated significant result and independent review under #2397.
