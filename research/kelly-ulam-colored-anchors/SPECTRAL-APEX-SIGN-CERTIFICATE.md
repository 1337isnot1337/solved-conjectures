# Kelly–Ulam: arithmetic sign tests for a simple-spectrum card

**2026-12-18, #1643. Restricted research.** This is a sufficient reconstruction test for an ordinary card with simple adjacency spectrum. It restricts the possible missing neighborhoods to a short algebraic list indexed by irreducible factors, and gives a parity obstruction within that list. It is not a general reconstruction proof or a claim that the certificate improves every known spectral criterion.

## Statement

Fix a labeled card C of order m with adjacency matrix A and simple spectrum. Factor its characteristic polynomial into distinct monic irreducibles p_i over the rationals; these may be taken in the integers. Let P_i be the orthogonal projector onto the sum of the eigenspaces for roots of p_i. If b and b' are the two binary missing-neighborhood vectors of parents with the same ordinary full deck, then

    b' = b − 2 ∑_(i in J) P_i b

for some set J involving only factors with P_i 1=0. Moreover b' and b have equal sums in each residual degree class of C. In particular, if the reduced polynomials p_i modulo 2 are pairwise coprime, no nontrivial change is possible, so any parent with this card is reconstructible. A weaker sufficient hypothesis is that each eligible nonmain projector has all entries rational with odd denominator.

## The exact spectral data

From an ordinary deck we can form the paired polynomial deck of the parent and its complement by taking the complement of each card. [Hagos's reconstruction theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r12) consequently gives the adjacency characteristic polynomials of the parent and its complement, including the final constant coefficients. Thus two deck mates have equal parent polynomials and equal complement polynomials.

Write X for the parent adjacency matrix and R=(I−zA)⁻¹. The Schur identities in the [preceding card certificate](WALK-DEGREE-APEX-CERTIFICATE.md) give equality of bᵀRb and b'ᵀRb', by dividing the full parent determinant by the card determinant. For the full walk generating function use the rank-one determinant identity in an indeterminate x:

    det(xI+X−J) = det(xI+X) · [1−1ᵀ(xI+X)⁻¹1].

The left member is the characteristic polynomial of the complement at x−1, because its adjacency matrix is J−I−X. Thus the generalized polynomial data determine the parent walk function. Use its Schur expression and the unique formal square root with constant one to get equality of bᵀR1 and b'ᵀR1 as series to all orders. The residual degree-class statement is entirely combinatorial, from the same earlier certificate.

## Why signs are indexed by rational factors

For each real eigenvalue λ let E_λ be its rank-one orthogonal projector. Equality of the first resolvent quadratic form for b and b' gives equal values bᵀE_λb and b'ᵀE_λb' for every λ. One way is to compare the first m moments and invert the Vandermonde on the distinct λ, which also handles λ=0. Hence E_λb'=±E_λb, with the sign immaterial if the vector vanishes. The second resolvent equality likewise gives 1ᵀE_λb'=1ᵀE_λb. When E_λ1 is nonzero and E_λb is nonzero the sign must be plus, as both lie in a one-dimensional real eigenspace.

Take a splitting field of the characteristic polynomial. The projector E_λ is a polynomial in A with coefficients in that field, obtained by spectral interpolation, so its entrywise Galois conjugates are E_(σλ). Because b, b' and 1 are rational, a sign equality, and also either vanishing condition, are preserved when conjugating. Galois orbits are the sets of roots of the irreducible p_i. Thus signs are constant on each rational factor, and flips only need to be considered where P_i1=0. This proves the list of candidate changes. In particular one nonmain rational factor allows at most one additional completion beyond b, however large the degree of that factor.

## Elimination by reducing modulo 2

If p_i modulo 2 are pairwise coprime, the Chinese remainder theorem over rationals with odd denominator gives each projector with odd denominators. Explicitly let q_i be the product of the factors other than p_i. Their resultant with p_i is odd, so there are integer coefficient polynomials U_i,V_i with U_i p_i+V_i q_i equal to that resultant. Then V_i(A)q_i(A) divided by the resultant is identity on the root spaces for p_i and zero on all other root spaces: it is P_i. This also shows why the weaker hypothesis on nonmain projectors suffices.

If all eligible P_i have odd denominator, then c=∑_(i in J)P_i b does too. Since 2c=b−b' is integral, every coordinate of c is integral, so b−b' is even. Binary coordinates then force equality. Without the oddness hypothesis the exact factor list and degree-class sums still give direct necessary tests, but no general guarantee.

## Sources and limits

[Wang–Wen–Guo](https://doi.org/10.37236/13610) give the broader orthogonal characterization of generalized cospectrality of rooted graphs and reconstruction criteria using almost controllable cards. The common-card resolvent reduction overlaps with that literature; this note isolates the rational-factor list and an explicit odd-denominator sufficient test in the simple-spectrum setting. No strict improvement over all earlier criteria, admissible prevalence, or priority is claimed. Repeated eigenvalues can support rotations instead of signs and are not covered. Later sources continue to discuss ordinary reconstruction as open; the earlier proof claims are addressed separately in this folder. Direct written audit only, no independent review, formal verification or main promotion.
