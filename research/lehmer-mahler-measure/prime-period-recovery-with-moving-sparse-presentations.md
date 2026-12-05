# Recovering Mahler measure at short prime periods with moving sparse presentations

Fix $`k\ge2`$, $`B\ge1`$ and $`\eta,\epsilon>0`$. Let $`P=\sum_{j=0}^s c_j X^{e_j}\in\mathbb Z[X]`$, where $`0=e_0<\cdots<e_s=D`$, $`1\le s<k`$ and $`M(P)\le B`$. Remove all cyclotomic factors with multiplicity to obtain $`H`$. Set $`S_p(H)=|\mathop{\mathrm{Res}}(H,\Phi_p)|`$ and $`m=\log M`$. Uniformly in the coefficient list and all the exponents,
```math
 \#\left\{ X\le p<2X:\ p\text{ prime},\quad \left|\frac{\log S_p(H)}{p-1}-m(H)\right|>\eta\right\}
 \ll_{k,B,\eta,\epsilon} X^\epsilon+\frac{\log(2D)}{\log X}
 \qquad (X\ge 3).
```
Outside a set of $`O_{k,B,\epsilon}(X^\epsilon)`$ primes common to the entire class, all bad sufficiently large primes divide a single nonzero integer of size at most $`(2D)^{O_{k,B,\eta}(1)}`$ depending on $`P`$. The same integer can include all prime divisors of $`H(1)`$.

## Removing the cyclotomic part

Start the exceptional integer with the product of the nonzero differences $`e_j-e_i`$ over $`i<j`$. Consider a prime $`p>k`$ outside its prime divisors. No cyclotomic factor of $`P`$ has order divisible by $`p`$. Indeed, write a primitive root of such an order as $`\pi\rho`$ with $`\pi`$ of order $`p^a`$ and $`\rho`$ of order prime to $`p`$. Over $`K=\mathbb Q(\rho,\pi^p)`$ reduce the exponents of $`\pi`$ modulo $`p`$. The resulting polynomial has degree at most $`p-1`$ and fewer than $`p`$ nonzero coefficients, since the residues are distinct. For $`a>1`$ the degree of $`\pi`$ over $`K`$ is $`p`$. For $`a=1`$ its minimal polynomial is $`\Phi_p`$, which has $`p`$ terms. Both cases contradict vanishing.

By the cyclotomic resultant formula,
```math
          S_p(P)=p^v S_p(H),\qquad v=\mathop{\mathrm{ord}}_{X=1}P\le s .
```
Here $`X-1`$ contributes $`p`$ and every factor of order greater than one, prime to $`p`$, contributes one. The multiplicity bound follows from the Vandermonde determinant on $`e_0,\ldots,e_s`$ after applying $`(X\,d/dX)^r`$ for $`0\le r\le s`$. Multiply the exceptional integer by the nonzero integer $`P^{(v)}(1)/v!`$. This quantity is divisible by $`H(1)`$ and is $`O_{k,B}((2D)^s)`$, since $`|c_j|\le\binom{s}{j}M(P)`$. The coefficient inequality also leaves only finitely many coefficient lists for fixed $`k,B`$. [Akhtari and Vaaler, Theorem 1.1](https://arxiv.org/pdf/1810.12413).

## Controlling small values on every primitive sample

For all but $`O_{k,B,\epsilon}(X^\epsilon)`$ primes in the interval, every nonzero value of $`c_0+\sum_{j=1}^s c_j z_j`$ on tuples of $`p`$th roots has absolute value at least $`c^{-1}p^{-\lambda}`$, with $`c,\lambda`$ depending only on $`k,B,\epsilon`$. This is Habegger's theorem applied to the finite coefficient lists. The preceding argument ensures nonvanishing at the sampled primitive points. [Habegger, Theorem 7](https://arxiv.org/pdf/1608.04547#page=7).

To bound the number of small values, put $`L=\lfloor(p-1)^{1/s}\rfloor`$ and partition $`[0,p)^s`$ into $`L^s<p`$ equal boxes. Two of the $`p`$ multiples of the exponent vector modulo $`p`$ lie in one box. Their difference yields $`b\not\equiv0\bmod p`$ and representatives $`a_j\equiv b e_j\bmod p`$ with $`|a_j|\ll_k p^{1-1/s}`$. Put $`a_0=0`$. The Laurent polynomial $`V(z)=\sum c_j z^{a_j}`$ gives exactly the same primitive sample up to permutation.

Shift $`V`$ by a monomial to apply Dobrowolski's form of Lawton's sublevel estimate. Its largest coefficient has modulus at least one. Since the residues are distinct, it has $`s+1`$ terms. The normalized circle measure of $`|V|<e^{-u}`$ is $`O_k(e^{-u/s})`$ for $`u\ge0`$. The real trigonometric polynomial $`|V|^2-e^{-2u}`$ has degree $`O_k(p^{1-1/s})`$. Its extreme Fourier coefficient is nonzero, so the sublevel set has at most $`O_k(p^{1-1/s})`$ boundary points. On each interval the normalized grid count differs from its length by $`O(1/p)`$, and omitting the trivial root costs another $`O(1/p)`$. Consequently the primitive sample has sublevel proportion $`O_k(e^{-u/s}+p^{-1/s})`$. [Dobrowolski, A Note on Lawton’s Theorem](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/note-on-lawtons-theorem/D75136DCD0531A0DFC6CF88FA8DB9A18).

Truncating the sampled logarithm below $`-T`$ costs at most $`O_k(e^{-T/s})+O_{k,B,\epsilon}(p^{-1/s}\log p)`$ in the mean. Integrate the preceding sublevel bound from $`T`$ to the maximum depth $`\log c+\lambda\log p`$ supplied by Habegger. Applying the continuous sublevel bound directly to $`P`$ gives cost at most $`O_k(e^{-T/s})`$ for its circle mean.

## Comparing the truncated logarithms

Choose $`T=T(k,\eta)`$ large enough that each exponential tail bound is below $`\eta/8`$. On the $`s`$-torus the continuous function
```math
      \log\max\left(e^{-T},\left|c_0+\sum_{j=1}^s c_j e^{2\pi i t_j}\right|\right)
```
has a trigonometric polynomial approximant of uniform error below $`\eta/8`$. Only finitely many coefficient lists occur, so the frequency sets and sums of absolute Fourier coefficients have bounds depending only on $`k,B,\eta`$. Crucially, the continuous comparison uses the circle along the actual exponent vector. For a frequency $`\nu`$, put $`r=\sum_j\nu_j e_j`$. If $`r=0`$, its continuous and primitive averages both equal one. Otherwise its continuous average is zero. Multiply the exceptional integer by each such nonzero $`|r|`$, which is $`O_{k,B,\eta}(D)`$. At a prime outside its divisors the primitive average is $`-1/(p-1)`$. The approximant means consequently agree up to $`O_{k,B,\eta}(1/p)`$. Adding the approximation errors, tails and the padding cost $`v\log p/(p-1)`$ proves the required estimate for all sufficiently large good primes. The integral of $`\log|P|`$ on the circle is $`m(P)=m(H)`$ by Jensen's formula. The exceptional integer has logarithm $`O_{k,B,\eta}(\log(2D))`$. Each of its distinct prime divisors in the interval costs at least $`\log X`$.

## Detection on the degree scale

Suppose $`H`$ is monic irreducible, nontorsion, has nonzero constant term, and admits a cyclotomic multiple with at most $`k`$ terms. A least-degree such multiple has $`D\ll_k\deg H`$, and Dobrowolski's theorem gives $`m(H)\ge c_k>0`$. For $`M(H)\le B`$ take $`\eta=c_k/2`$ and $`\epsilon=1/2`$. By the prime number theorem, at least half the primes in each dyadic interval with $`X\ge C_{k,B}\log(2\deg H)`$ satisfy
```math
                \log S_p(H)\ge (p-1)c_k/2,\qquad p\nmid H(1).
```
The good proportion tends to one when $`X/\log(2\deg H)\to\infty`$ and $`X\to\infty`$. Equivalently the first exponentially large primitive prime period is at most logarithmic in the degree, uniformly over all such presentations. The Coxeter examples with six-term numerators attain the logarithmic order for every fixed rate strictly between zero and the logarithm of the plastic number. For reciprocal $`H`$ at a good odd prime, the two reflection sections over a suitable cyclic alphabet each have size $`\sqrt{S_p(H)}`$. [Degree and measure bounds](sparse-multiples-and-primitive-unit-lines.md#degree-and-coefficient-control-for-a-presenting-polynomial). [Sharpness on Coxeter polynomials](the-first-exponential-prime-period-has-logarithmic-worst-case-size.md). [Reflection counts](averaging-reflected-counts-over-prime-cycle-lengths.md).

This detection also applies to every simple irreducible factor isolated from a fixed number of bounded-term, bounded-coefficient inputs by the arithmetic operations in the companion note. That reduction supplies the sparse cyclotomic multiple even when the resulting irreducible polynomial has many coefficients. An arbitrary reciprocal polynomial of small measure is still allowed to require witnesses with unboundedly many terms. [Sparse polynomial arithmetic and isolated factors](a-uniform-gap-for-factors-isolated-by-sparse-polynomial-arithmetic.md).

The [exact finite checks](verify_prime_cycle_averaging.gp) compare the compressed and original primitive products on moving supports of ranks one through six. They also test the cyclotomic support guard and derivative factor on inputs with repeated roots at one.
