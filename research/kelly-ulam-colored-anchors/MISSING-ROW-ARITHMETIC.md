# Kelly–Ulam: integral and prime-local tests for a missing neighborhood

**2026-12-15.** Restricted ordinary- or colored-card reconstruction certificate, extending the [missing-row factor classification](MISSING-ROW-FACTOR-SIGNS.md). Written proof and self-audit only; no general solution, independent review, formal verification or priority claim.

## 1. Replace a vertex-by-vertex sign test by one lattice condition

Fix a card and the missing-row rational transfer data of the factor classification. Its rational candidates are an observable projection o plus independent signs of orthogonal hidden projections h_f, one per active irreducible factor, under that note's simple hidden spectrum hypothesis. Anchor the signs temporarily at any binary candidate a, so a=o+sum_f h_f and each h_f is orthogonal to o and the other factors. Here binary means a Seidel incidence row with entries in {-1,1}.

For a set S of flipped factors put u=sum_(f in S) h_f. The alternate row a-2u is binary **if and only if u is an integer vector**. Necessity follows by taking half the difference of two sign rows. For sufficiency, orthogonal projection gives a dot u=||u||^2, so

    sum_i u_i(u_i-a_i)=0.

For integer u_i and a_i in {-1,1}, every summand is nonnegative, with equality exactly when u_i is 0 or a_i. Hence all coordinates have the required values. Equivalently, among these fixed-norm vectors a row is binary exactly when every coordinate is an odd integer.

This also gives a computation without a known binary candidate. Choose any rational base row c from the independent signs, and retain its corresponding factor components h_f. Let D be a common denominator for c and all h_f. Every rational candidate has the same squared norm as a genuine row, equal to the card order N. For indicator variables z_f in {0,1}, the row c-2 sum_f z_f h_f is binary exactly when

    D(c-1) - 2 sum_f z_f D h_f = 0  modulo 2D, coordinatewise.

Here 1 denotes the all-ones row. The congruence makes every coordinate odd integral, and its fixed squared norm N forces every absolute coordinate to be one. Once candidates have passed this arithmetic test, uniqueness up to the card's automorphisms is sufficient for reconstruction, but mere compatibility need not imply the same full deck.

## 2. An exact binary code at denominator two

If every h_f is half-integral, every candidate differs from a genuine one by an integer vector, so the rational base c is already integral. Write r_f=(2h_f) mod 2. The congruence becomes the affine binary system

    sum_f z_f r_f = c-1  modulo 2.

Every solution is a genuine binary row of the spectral candidate system, not merely a necessary test. Relative to any binary row the allowed flips are the kernel of the same matrix.

The column span of the residues r_f is a **doubly even self-orthogonal code**: distinct residue columns are orthogonal modulo two and every word in the span has weight divisible by four. For the first assertion, the integral vectors q_f=2h_f are pairwise orthogonal over the rationals. For the second, take a genuine binary row a. Its f-projection is either h_f or -h_f, so ||q_f||^2 equals 2 a dot q_f or its negative. Modulo four the left side equals wt(r_f), while the right side equals 2 wt(r_f), since each a_i is odd. Thus each residue column has weight zero modulo four. Sums preserve that property because the pairwise overlaps with a column are even; induct or use the weight identity for two binary words. The code describes the arithmetic of the flip choices, not necessarily the permutation symmetries of the card.

For an example take the uncolored card P5. Its ones-generated Seidel space is the reflection-even space: the ones vector and its first two adjacency images restrict on the three reflection orbits to (1,1,1), (1,2,2), (2,3,4), which are independent. Seidel and adjacency powers of ones generate the same space by S=J-I-2A. On the odd space with w1=e1-e5 and w2=e2-e4, adjacency exchanges w1 and w2, so Seidel has eigenvalues -3 and 1. A Seidel row with signs (1,1,1,1,-1) has hidden component w1, split into (w1+w2)/2 and (w1-w2)/2. Both residues are the same weight-four word. Hence the only allowed flips are neither or both, and flipping both is the reflection of the card. The example illustrates a two-factor test without claiming a new finite-order verification.

## 3. Factor blocks control prime denominators

Fix a prime p and, as a comparison, a genuine row with hidden projections h_f. Say a rational vector is p-integral if none of its coordinate denominators is divisible by p. For testing whether a chosen u is p-integral, ignore its selected p-integral factors. Join two of the remaining selected factors when their reductions modulo p have a common nonconstant factor. Then **u is p-integral exactly when the sum of hidden projections on every connected component of this graph is p-integral**. In particular if any remaining factor is isolated it cannot be flipped on its own at that prime.

For proof, take one factor component with product polynomial F and let H be the product of the other remaining factors. The characteristic factors are monic integral (they divide the characteristic polynomial of an integer matrix), and F and H are coprime modulo p by construction. A polynomial Bezout identity for F,H exists over the localization at p: their resultant is a unit there, so the Sylvester linear system gives the coefficients. The identity supplies a polynomial that is 1 modulo F and 0 modulo H. Applied to the integral Seidel matrix, it sends the nonintegral-part sum to exactly the sum of the chosen factor block and preserves p-integrality. The converse is immediate by addition. If the component is the only one, the projector is just the identity. Checking all primes dividing a common denominator gives the integer condition of Section 1.

A usable pruning consequence: mark as forbidden every active h_f which at some denominator prime is an isolated vertex of the graph on **all remaining p-nonintegral candidates**. Remove those factors and repeat with the smaller candidate set. A factor removed at any step cannot occur in a nontrivial admissible flip, by induction on removals. If every factor is removed there is no competing binary row at all. This uses only the choices of signs to define the active blocks: changing an h_f sign does not change its denominator or its factor's modular intersections. No claim is made that a nonempty remaining graph certifies a competing row.

## Audit and source context

- All norm and orthogonality statements refer to the fixed-card transfer solution space. The inner product identity does not hold for an arbitrary subset of an arbitrary rational vector basis.
- In the P5 example the odd basis vectors have squared norm two, but are orthogonal and have equal norm, so the displayed half-sum formula uses the correct orthogonal projection.
- The localization projectors use products of factors on the selected support and the integral full card matrix. They do not require the observed projection o to be p-integral. Prime blocks describe cancellability, not actual cancellation.
- [Lv, Wang, Wang and Zhang](https://doi.org/10.1016/j.laa.2025.09.020) and [Wang, Liu and Wang](https://arxiv.org/abs/2010.15888) give prior context on rational orthogonal spectral reconstruction. The elementary norm, congruence and resultant arguments here apply to the missing-row factor candidates of a fixed actual card. No priority claim is made over comparable arithmetic filters. [Dufresne et al.](https://arxiv.org/html/2604.16567v1#S3) and [Aravind–Monikandan](https://arxiv.org/abs/2601.00620) describe the unrestricted conjecture as open; this conditional test does not resolve it.

**Next test.** Analyse the doubly-even residue matrix when the arithmetic kernel is generated by known card symmetries, and use a non-spectral deck invariant for the remaining cosets when it is not.
