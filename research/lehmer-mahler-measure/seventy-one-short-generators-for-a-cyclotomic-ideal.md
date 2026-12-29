# Seventy-one short generators for a cyclotomic ideal

Let $`O=\mathbb Z[\zeta_p]`$ for an odd prime $`p`$, and let $`E(g)`$ be the mean of $`|\sigma(g)|^2`$ over the embeddings of $`O`$. Fix $`B<6`$. There is a $`\delta>0`$ such that, for every $`\epsilon>0`$ and all sufficiently large $`X`$, the following holds outside $`O_{B,\epsilon}(X^\epsilon)`$ primes in $`[X,2X]`$. From **any** family of elements of energy at most $`B`$ generating a nonzero ideal $`J`$, one can select at most **71 members of that family** generating a subideal $`I`$ with
```math
                         \log[J:I]\le p^{1-\delta}.
```
The exceptional primes are uniform over the families and their cardinalities. The same conclusion holds for any fixed finite energy bound $`B`$ if the family contains a nonzero sum of at most five distinct powers of $`\zeta_p`$ with coefficients in $`\{1,-1\}`$. We call this member the seed. The proof uses the estimates for a bounded number of generators only on families of bounded size. [Short-generator norm and index estimates](the-norms-of-cyclotomic-ideals-generated-by-short-trace-vectors.md).

## Replacing a bounded family by a sparse principal ideal

Write $`N'`$ for the prime-to-$`p`$ part of the absolute ideal norm and work in $`O[1/p]`$ until the final index estimate. Suppose the chosen $`i`$ rows include a seed with primitive integer coefficient list. Here and below $`i\le72`$. Bounded energy supplies boundedly many bounded integer coefficients for every row. One common Galois automorphism and separate monomial shifts give polynomial representatives $`F_j`$ of degree at most $`D\ll_{i,B}p^{1-\alpha_i}`$, with $`\alpha_i>0`$. This common choice of exponents will be called a chart. The transformations preserve norms and inclusions after transporting the ideals by the same automorphism. Take $`p`$ large enough that $`D<p-1`$.

Let $`G`$ be the primitive gcd in this chart and let $`I_i`$ be the ideal of the chosen rows. With ideals transported back to the original coordinates, write $`A_i`$ for the principal ideal of $`G(\zeta_p)`$. Then
```math
 I_i\subseteq A_i,\qquad
 0\le\log N'I_i-\log N'A_i\ll_{i,B}D+1.
```
Indeed the coefficient matrix of shifted copies of the $`F_j`$ bounds the index after dividing out $`G`$ by Hadamard's inequality. This matrix bound works for every $`G`$ since the seed is primitive. Further, at the good primes every polynomial divisor $`V`$ of any input satisfies
```math
 \log N'\bigl(V(\zeta_p)O\bigr)
       =(p-1)m(V)+O_{i,B,\epsilon}((D+1)\log p),
```
where $`m`$ denotes logarithmic Mahler measure. This follows from the sampled resultant bound. Removing the ramified part costs $`O_{i,B}(\log p)`$, since the Vandermonde bound on the valuation of an input also bounds that of its divisors. [Matrix, sampling and valuation proofs](the-norms-of-cyclotomic-ideals-generated-by-short-trace-vectors.md#evaluating-the-common-polynomial-divisor).

We need a generator $`z_i`$ of $`A_i`$ away from $`p`$ with boundedly many bounded coefficients, even if $`G`$ is dense. The simultaneous Laurent factor templates for the inputs specialize to primitive integral polynomials $`B_j`$, after monomial shifts, with disjoint sets of nontorsion roots. More precisely this disjointness holds for **distinct** blocks, while the factors within a block retain their multiplicities. The templates form a finite list for fixed input size and coefficients. Specialization combines terms, so both coefficient size and term count of each $`B_j`$ are bounded. Write $`v_{aj}`$ for its multiplicity in the template factorization of the input with index $`a`$, before specialization. Form
```math
                 Z=\prod_j B_j^{\min_a v_{aj}},
```
using only blocks with a nontorsion root. The number of blocks and the exponents in this product are bounded. Gauss's lemma shows that $`Z`$ divides every $`F_a`$, since each input is a scalar and monomial times the product of the full specialized blocks to its template exponents. Disjointness of their nontorsion root sets gives $`G/Z`$ cyclotomic up to units and monomials. Every cyclotomic factor has degree at most $`D<p-1`$ and evaluates at $`\zeta_p`$ to a unit away from $`p`$. Transporting $`Z(\zeta_p)`$ back from the chart therefore gives the required $`z_i`$. Its coefficient bounds are uniform over all possible exponents and all choices of the rows. [Simultaneous specialization and multiplicities](a-uniform-gap-for-factors-isolated-by-sparse-polynomial-arithmetic.md#factor-multiplicities-and-mahler-measure).

## Each escaping row consumes a factor

Begin with the seed. If all rows of the original family belong to $`A_i`$ away from $`p`$, the inclusions $`I_i\subseteq J\subseteq A_i`$ give the required prime-to-$`p`$ index bound. Otherwise add a row $`g`$ outside $`A_i`$. Compress $`z_i,g`$ together in a fresh chart and denote their representatives by $`U,V`$, with primitive gcd $`H`$. The coefficient list of $`U`$ stays primitive because $`Z`$ above was primitive, of degree less than $`p-1`$, and shifts and Galois permutations preserve its list. If $`U/H`$ had only monomial and cyclotomic factors, then $`(U(\zeta_p))=(H(\zeta_p))`$ away from $`p`$, which would imply $`g\in A_i`$. Thus $`U/H`$ has a nontorsion root. The sparse-arithmetic quotient gap gives $`m(U/H)\ge c_i>0`$, uniformly in the exponents. [Gap for sparse polynomial arithmetic](a-uniform-gap-for-factors-isolated-by-sparse-polynomial-arithmetic.md).

Apply the sampling bound to $`U,H`$ and the matrix bound to $`U,V`$. They give $`\log N'A_i-\log N'(A_i+(g))\ge c_i p/2`$ for sufficiently large $`p`$. The natural map from $`(I_i+(g))/I_i`$ onto $`(A_i+(g))/A_i`$ is surjective. Consequently each such choice produces an **actual** ideal norm drop
```math
                   \log N'I_i-\log N'I_{i+1}\ge c_i p/2 .
```
Only finitely many bounds for $`i`$, the coefficient lists, and the template representatives enter. Taking the union of their exceptional sets costs $`O_{B,\epsilon}(X^\epsilon)`$ primes.

Suppose 71 successive drops occurred. Compress the resulting 72 original rows in **one chart**. The primitive gcds $`G_1,\ldots,G_{72}`$ of their prefixes now satisfy $`G_{i+1}\mid G_i`$. The same matrix and sampling bounds in this chart give, simultaneously,
```math
                  \log N'I_i=(p-1)m(G_i)+o(p).
```
There are only 71 differences and the minimum of their $`c_i`$ is positive. Thus every quotient $`G_i/G_{i+1}`$ has positive Mahler measure and consumes at least one noncyclotomic irreducible factor of the seed, counted with multiplicity. The signed seed in this chart still has at most five terms. It has at most 70 such factors, a contradiction. Stopping therefore occurs by the 71st row. All the accumulated sublinear error bounds are $`O_{B,\epsilon}(p^{1-\alpha}\log p)`$ for some fixed $`\alpha>0`$. At the single prime above $`p`$, the valuation of $`I_i`$ is bounded by that of the seed and hence by its term count minus one. A smaller positive $`\delta`$ absorbs these errors and the $`O(\log p)`$ ramified index for sufficiently large $`X`$. [Degree and multiplicity bound for a signed five-term seed](a-uniform-gap-for-factors-of-signed-five-term-polynomials.md).

Finally, for fixed $`B<6`$ the integral trace coordinates in the first reference have squared length at most $`B+O_B(1/p)<6`$. Apart from signed seeds, the only nonzero possibilities are $`\pm2\zeta_p^a`$ and $`\pm2\zeta_p^a\pm\zeta_p^b`$ with distinct exponents. If there is a binomial of the latter type, it is primitive and has just one possible noncyclotomic factor in every chart. After a monomial shift and possibly reversal the polynomial is $`X^m\pm2`$ up to sign, Eisenstein at 2. The same argument then stops by the second row. If the family consists entirely of the singletons of magnitude two and zeros, any nonzero member generates $`(2)`$ exactly. This also accounts for the rational content that a primitive gcd would omit.
