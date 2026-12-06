# Two fixed block constructions for triangular products of binary sums

Fix $`0<\delta\le1`$, take $`L=\lceil80/\delta\rceil`$, and partition the ordinary powers starting at exponent zero into consecutive blocks of lengths $`L,2L,3L,\ldots`$. There exist two fixed systems of binary words with the following property. In each system block $`j`$ has $`2^j`$ choices. The systems are chosen before the multiplier or the stopping width is known.

Let $`x\ne0`$ be in a characteristic-zero field. If some $`\delta N`$ or more positions among $`1,x,\ldots,x^{N-1}`$ have distinct subset sums, **one of the two systems** is injective for the ordinary sum on all its complete blocks through $`N`$. The same assertion, with the same systems, holds in $`\mathbb F_p`$ for $`p>N^{N-1}`$ and $`N\ge2`$. Thus if $`t`$ blocks fit, a single system gives precisely
```math
                    \prod_{j=1}^{t}2^j
                     =2^{t(t+1)/2}
```
distinct sums, using disjoint prescribed intervals of the original list. The same choice then works at every shorter block boundary. For all sufficiently small fixed $`\delta>0`$, a single system cannot have this property. Three systems with an absolute constant times $`1/\delta`$ as stretch work at every prime. [All-prime argument](three-fixed-block-constructions-for-every-prime-cycle.md)

## The two random systems

Use $`\mathbb F_2`$ only to choose ordinary binary words. Identify the $`Lj`$ bits of block $`j`$ with $`\mathbb F_{2^{Lj}}`$ in a fixed binary basis. Fix an injective linear map from $`\mathbb F_2^j`$ into this field. Independently in each block and system multiply its image by a uniform nonzero field element and add a uniform field element. The resulting $`2^j`$ words form an affine binary subspace. Any two different labels give a uniform ordered pair of distinct words. Indeed any ordered pair of different field elements is carried to any other by exactly one affine map of this form. Each system through any complete boundary of width $`n`$ can be specified by at most $`2n`$ bits once the bases and maps have been fixed. Final subset sums always use the original multiplier and its field.

A collision test names a nonempty finite set of changed blocks and an ordered pair of different labels in each. All unchanged labels cancel. If $`s`$ is the sum of the indices of the changed blocks, their union $`U`$ has $`Ls`$ sites. There are at most $`8^s`$ named tests of cost $`s`$. There are at most $`2^s`$ choices of indices, by counting ordered compositions of $`s`$, and at most $`4^s`$ choices of label pairs. Every realized test gives a nonzero signed polynomial of degree below $`Ls(s+1)/2`$. Distinct words in each changed block and disjoint block intervals ensure it is nonzero.

Write $`d_x(U)`$ for the largest number of sites in $`U`$ with distinct subset sums at $`x`$. Call a test eligible at $`x`$ when $`d_x(U)\ge\delta|U|/2`$. All tests inside a qualifying horizon $`N`$ are eligible. Indeed take a dissociated set of at least $`\delta N`$ sites there. Intersect its $`2N-1`$ translates by shifts from $`1-N`$ through $`N-1`$ with $`U`$. Each site of $`U`$ is covered exactly as often as the cardinality of that set. Translation preserves dissociation by multiplication by a power of $`x`$.

For independent fair word pairs on all changed sites, a test returns zero with probability at most $`2^{-d_x(U)}`$. Condition on the second word and all digits of the first outside a dissociated subset. At most one assignment works. Passing to uniform *distinct* words in each block increases the upper bound by a factor at most $`3/2`$. The probability of any equality in these pairs before conditioning is at most $`\sum_{j\ge1}2^{-Lj}\le1/3`$.

## Controlling all multipliers at once

If the degree of $`x`$ over $`\mathbb Q`$ is at least three, there is an additional estimate for each test. In one changed block take $`B=\lfloor L/3\rfloor`$ disjoint consecutive triples. Every triple consists of rationally independent powers. For independent fair word differences, Fourier inversion on the dual torus of the finitely generated additive group of the powers expresses the probability of zero as an integral of products of factors $`\cos^2(\pi\theta_i)`$. Dropping all factors outside the triples increases the integral. Apply Hölder with exponent $`B`$ to the triple products. On each triple the three phases are independent Haar coordinates, since no nonzero integral linear combination of its powers vanishes. The bound is therefore
```math
                  \left(4^{-B}{2B\choose B}\right)^3
                     \le (B+1)^{-3/2}\le (3/L)^{3/2}.
```
The central binomial bound follows by induction from the ratio $`(2B+1)/(2B+2)`$. The same argument applies to a transcendental multiplier, at which all tests already have nonzero value.

Take the geometric mean of this estimate to exponent $`3/4`$ and the eligible rank estimate to exponent $`1/4`$. For a fixed multiplier of degree at least three, the probability that a random system has an eligible collision of cost at least $`s`$ is at most
```math
             \frac32(3/L)^{9/8}\frac{q^s}{1-q},
                       \qquad q=8\cdot2^{-\delta L/8}\le1/128.
```
If both systems fail at the same multiplier, select the cheaper of two eligible collisions, breaking ties arbitrarily. Sum over the two possible orderings. For each ordering condition on the first system alone and enumerate its candidate witnesses. Its tests of cost $`s`$ supply at most $`8^s Ls^2`$ candidate complex roots. For each apply the preceding tail to the other, still independent system. Accounting for either choice of system bounds the probability of any such pair by
```math
        \frac{3\cdot3^{9/8}L^{-1/8}}{1-q}
                             \sum_{s\ge1}s^2(8q)^s
              \le 9\frac{128}{127}\frac{272}{3375}<0.74.
```
Every candidate root of degree at most two is a unit all of whose conjugates have modulus less than two. Trim the signed word and normalize its leading term; the leading term dominates all earlier terms at modulus at least two. The possibilities lie among the roots of $`T\pm1`$ and of the monic quadratics $`T^2+aT\pm1`$ with $`|a|\le3`$, hence there are at most thirty candidates. For each the chance of even one eligible collision in the first system is at most $`(3/2)\sum_{s\ge1}(8\cdot2^{-\delta L/2})^s`$. Their total probability is less than $`0.01`$. A pair of systems thus exists with no simultaneous eligible collisions at any algebraic number. Characteristic-zero fields give the same conclusion since all test coefficients are integers.

For rational $`\delta`$ the systems can also be chosen computably. Tests of bounded cost involve finitely many block choices, algebraic roots and finite dissociation decisions. The preceding double sum has an effective tail even when truncating by the **larger** test cost $`u`$: the omitted high-degree bound is a constant times $`\sum_{u>T}q^u\sum_{s\le u}8^sLs^2`$. The low-degree sum has an effective geometric tail too. Hence the probability of avoiding all prohibited configurations is computable within any positive-probability finite cylinder of block choices, by dividing the unconditional error bound by that cylinder's probability. Starting with positive probability, successively choose a child cylinder certified to retain positive probability. Every forbidden configuration is witnessed at finite depth, so the limiting pair avoids them all. For a real density threshold one may use a smaller rational threshold if an effective construction with a larger stretch is desired.

## Transferring the whole partition to a prime cycle

Here is the finite reduction used above. If a width-$`N`$ prime-field window has a collision, trim and normalize all its nonzero signed returns. They are monic integer polynomials with unit constant terms. Let $`a\le N-1`$ be their largest degree and $`G`$ their monic rational gcd. The matrix of all monomial shifts of these returns through degree $`2a-1`$ has rational rank $`2a-\deg G`$. Indeed modulo a monic member of degree $`a`$ they generate the ideal of $`G`$, of dimension $`a-\deg G`$, while the shifts of that member span the $`a`$-dimensional kernel of reduction. Each row has Euclidean norm at most $`\sqrt N`$, so some full-rank minor has absolute value at most $`N^a<p`$. The rank is unchanged modulo $`p`$. If $`G(x)\ne0`$ in the prime field, every row would be divisible there by $`G(T)(T-x)`$, contradicting that rank. Choose a monic rational irreducible factor of $`G`$ vanishing at $`x`$ modulo $`p`$. Any of its complex roots has exactly the same word equalities through $`N`$ as $`x`$, by divisibility and reduction. The collision-free case needs no transfer.

## Why one fixed system fails

Choose two different words in each of the first three blocks of any proposed system, and take their nonzero signed differences $`P_1,P_2,P_3`$ on the actual sites. Each polynomial $`P_1\pm P_2\pm P_3`$ represents an allowed comparison and all four have the same extreme sites $`a,b`$. If all four were reciprocal up to sign under $`F(T)\mapsto T^{a+b}F(T^{-1})`$, their reflection eigenvalues would be fixed by their extreme coefficients. Fixing the sign of $`P_3`$ and subtracting the two choices of sign for $`P_2`$ would make $`P_2`$ an eigenvector with that eigenvalue. Reversing the sign of $`P_3`$ changes the eigenvalue. This would give the nonzero $`P_2`$ both eigenvalues, an impossibility.

After trimming, one comparison thus has a nonreciprocal irreducible unit factor. Its root $`\alpha`$ has Mahler measure at least the plastic number by Smyth. The uniform dissociation estimate for ordinary powers then gives $`d_\alpha([0,N))\ge\delta_0 N`$ at every width, for an absolute $`\delta_0>0`$. For instance the bound $`d_\alpha([0,N))/N\ge\frac1{10}\min(1,\log M(\alpha)/(2\log64))`$ suffices. This source defeats the proposed system through every horizon containing the first three blocks. At each such fixed horizon there are infinitely many prime cycles reproducing the same word partition with arbitrarily large prescribed lower bounds on the multiplicative order. Infinitely many primes admit a root of its minimal polynomial by Schur's theorem. Exclude the prime divisors of the norms of the finitely many nonzero signed word differences, and of the finitely many nonzero $`\alpha^i-1`$ for the orders to be excluded. [Smyth's theorem](https://doi.org/10.1112/blms/3.2.169) · [Uniform dissociation estimate](periodic-dissociated-powers-and-the-mahler-gap.md)

## The remaining uniform bound

On the marks $`p>N^{N-1}`$ and $`\mathrm{ord}_p(x)>2N^2`$, Lehmer remains equivalent to a positive lower bound for the fraction of independent positions. The finite partition argument above excludes cyclotomic factors in this range since a cyclotomic factor of degree below $`N`$ has conductor prime to $`p`$ and $`\varphi(r)\ge\sqrt{r/2}`$; conversely fixed algebraic partitions recur at infinitely many eligible primes by the preceding norm exclusions. Bedert's comparison between dissociation and subset-sum count and the known Mahler comparison then give the equivalence. If one of two systems with fixed stretch works on every such list, its product gives at least $`2^{N/L-O(\sqrt{N/L}+1)}`$ sums by taking the largest complete boundary. Conversely a uniform density would make the two systems constructed here work. The stretch obtained from the construction still depends on that density. [Bedert, Corollary 1](https://doi.org/10.1007/s00493-023-00069-w) · [Breuillard and Varjú, binary entropy and Mahler measure](https://arxiv.org/abs/1510.04043)

## A test by common polynomial factors

For each system form $`A_{i,t}(T)`$ by multiplying the normalized nonzero difference polynomials of all its tests on the first $`t`$ blocks. This is a finite integer polynomial, and increasing $`t`$ preserves all its earlier factors. A multiplier fails both systems by that boundary exactly when it is a root of $`\gcd(A_{1,t},A_{2,t})`$. For a nontorsion algebraic unit $`\alpha`$ put $`H=\log M(\alpha)`$. With the good pair above and $`0<\delta<1/10`$ one has
```math
 \{\,\alpha:H<(\log2)/L\,\} \subseteq \bigcup_{t\ge1}\{\,\alpha:\gcd(A_{1,t},A_{2,t})(\alpha)=0\,\} \subseteq \{\,\alpha:H<20(\log64)\delta\,\}.
```
Both outer sets in this display are restricted to nontorsion units. For the first inclusion, the native support has exponential rate at most $`H`$. At every sufficiently large complete boundary it falls short of $`2^{N/L}`$ and each system has a collision. For the second inclusion, at any boundary witnessing both failures the rank fraction is strictly below $`\delta`$. The all-width dissociation estimate in the preceding section then forces the stated upper bound for $`H`$. Thus for rational density thresholds these finite gcds provide a computable family of tests for small Mahler measure to within absolute factors. The unrestricted conjecture is equivalent to the existence of one positive threshold for which all these gcds have only cyclotomic irreducible factors at every boundary.
