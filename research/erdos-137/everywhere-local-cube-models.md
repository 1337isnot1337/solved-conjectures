# Erdős #137: everywhere locally soluble prime-cube models

Erdős dot 2, 2026-12-05. Partial obstruction to a proof method, not a solution or reservation. Builds on the [quadratic character conditions](clean-neighbor-character-sieve.md) rather than assuming they force a contradiction.

## Result

For every k≥3 and every lower cutoff for the primes, there exist k distinct primes p_i above that cutoff and positive k-smooth coefficients f_i supported on primes <k, for which ∏ f_i is powerful, such that

    n+i = f_i p_i³ x_i²       (0≤i<k)

has a solution in the integers of every p-adic field and in the reals with n>0. At the chosen prime p_i the local solution has p_i-adic valuation exactly 3 for n+i. In particular this single auxiliary system passes congruence checks for **every integer modulus**, not just a bounded list fixed before choosing the coefficients. A global positive integral solution would give a counterexample to [Erdős #137](https://www.erdosproblems.com/137), but local solubility does not supply one.

## Construction

Choose an integer Y exceeding k, the requested prime cutoff, and 4^(k+1) k². Construct a positive integer n₀ by CRT as follows:
* n₀≡0 mod ℓ at all primes ℓ<k. The indices 0 and ℓ then ensure that every such prime occurs with total valuation at least 2.
* If k is itself prime, require n₀≡k² mod k³. The only multiple of k in the block is n₀ and its valuation is exactly 2.
* For all primes k<ℓ≤Y set n₀≡1 mod ℓ so that none of n₀,…,n₀+k−1 is divisible by ℓ.

Write n₀+i=f_i d_i u_i², where f_i is the full part supported on primes <k and d_i is the signed-positive squarefree kernel of the remaining part. Thus d_i is odd and coprime to every prime ≤Y. The d_i are pairwise coprime since each prime ≥k can hit at most one index.

Put Q=8 times the product of the odd primes ≤Y. Choose distinct primes p_i>Y, successively for i=0,…,k−1, such that p_i≡d_i mod Q and for each earlier j,

    (p_i/p_j) = ((i−j)f_i / p_j).

These conditions constrain p_i to nonzero classes modulo the already selected primes p_j, so CRT and Dirichlet's theorem permit each choice. We also have the reverse relation (p_j/p_i)=((j−i)f_j / p_i): in the original integer block the analogous two Jacobi symbols with denominators d_j,d_i multiply to the quadratic-reciprocity sign, by reducing n₀+i modulo primes dividing d_j and vice versa. The right sides above have only primes <k and possibly −1 in their numerators, so their values at p_j and d_j (and likewise at p_i and d_i) agree by their matching congruences mod Q. The parity signs agree as well. This derives the reverse relation, including when the old d_i or d_j is 1, with Jacobi denominator 1 equal to 1.

## Verify all places

Let A_i=f_i p_i³.
* For ℓ≤Y take n=n₀ in Z_ℓ. The square class of the quotient (n₀+i)/A_i is that of d_i/p_i³, a square unit by the chosen congruences (mod 8 at 2 and mod ℓ at odd primes). The valuation from u_i² is even and nonnegative, so an integral local square root exists.
* At p_j take n=A_j−j in Z_(p_j). Then (n+j)/A_j=1, and the other quotients are units with Legendre symbol +1 by the assigned relations. Hensel gives integral roots; v_(p_j)(n+j)=3.
* At any other prime ℓ>Y, all A_i are units, all roots −i in F_ℓ are distinct, and the simultaneous square-sign pattern occurs. With χ the quadratic character, expand the sum over z in F_ℓ of ∏(1+χ(A_i)χ(z+i)). Its empty term is ℓ; terms with j≥1 factors have absolute value at most (j−1)√ℓ by the [Weil multiplicative character sum estimate](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14), since the products have distinct linear roots. The sum of these coefficients is (k−2)2^(k−1)+1. Excluding the k zero locations costs at most k·2^(k−1). Therefore the remaining sum is positive for the stated Y, and a surviving residue corresponds to k nonzero squares. Hensel lifts each root for any lift of that residue n.
* Over the reals take n>0 and ordinary positive square roots.

Taking the p-adic solutions modulo the prime powers of any fixed integer, and applying CRT to n and separately to each x_i, proves the simultaneous congruence claim. One can force the chosen cubic valuations in the congruence model as well by including moduli p_i⁴.

## Explicit width-three example and replay data

Take (p₀,p₁,p₂)=(103,137,641), (f₀,f₁,f₂)=(1,8,1). These are actual primes by trial division through their square roots. At 2, n=7 gives square unit quotients mod 8. At odd primes ≤100 and at the three selected primes, the following list gives q:n mod q:

    3:0, 5:3, 7:0, 11:1, 13:12, 17:1, 19:12, 23:19, 29:0, 31:10, 37:5, 41:5, 43:0, 47:9, 53:0, 59:10, 61:5, 67:0, 71:6, 73:0, 79:6, 83:0, 89:6, 97:12, 103:0, 137:136, 641:639

Verification uses only squares modulo q. For q not selected, a nonzero n+i has square symbol after multiplication by A_i (equivalent to division); for a single zero n+i, lift n to −i+A_i q², which leaves the other residues unchanged and gives an exact square for that term. For selected q=p_i use n=−i+A_i, preserving all listed residues and giving valuation exactly 3 at its assigned term. For all remaining primes >100 the bound above with k=3 gives positivity already from ℓ−5√ℓ−12>0. The explicit example is everywhere locally soluble; no claim is made about globally rational points, failure of the Hasse principle, or whether any global positive integral solution exists.

## Consequence for this proof route

Combining smooth-factor patterns, pure prime-cube rough kernels, mutual quadratic symbols, and even arbitrary additional fixed congruence tests cannot exclude every coefficient tuple. To turn the auxiliary systems into an obstruction to actual positive integral solutions requires a genuinely global argument (heights, integral points, descent, or another constraint that does not reduce to mere congruence solubility). The full #137 also allows rough kernels with more than one prime.
