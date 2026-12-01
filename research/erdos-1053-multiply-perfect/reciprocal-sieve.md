# A reciprocal-sum bound from repeated divisibility

Let $`n`$ satisfy $`\sigma(n)=kn`$ for an integer $`k`$. All logarithms below are natural. In particular the fourth iterated logarithm of $`n`$ is $`\log\log\log\log n`$. Work with $`n`$ sufficiently large that these expressions are defined.

**Theorem.** Fix an integer $`d\ge2`$ and a real $`A\ge0`$. Write $`a_p=v_p(n)`$. Then

```math
\sum_{\substack{p\mid n,\ p\equiv1\pmod d\\d\mid a_p+1,\ a_p\le p^A}}\frac1p
\le \frac{1}{\varphi(d)}\log\log\log\log n+O_{d,A}(1).
```

In particular this bound with leading constant one holds for the sum over **all primes of exact exponent one**, with the possible prime 2 absorbed into the constant. More generally, it holds with that constant for the odd primes whose exponent is odd and at most $`p^A`$. No condition is imposed on any of the other exponents.

### How integrality limits the forbidden residues

Call the set under the sum $`S`$, put $`g=\varphi(d)`$, and put $`F(t)=\sum_{p\in S,\ p\le t}1/p`$. Every prime $`q\in S`$ has exactly $`g`$ residues of multiplicative order $`d`$ modulo $`q`$. If a prime $`p\in S`$ is in one of those classes, then $`q\mid\sigma(p^{a_p})`$: the numerator of the geometric sum vanishes and its denominator is invertible modulo $`q`$. Consequently, among primes of $`S`$, the number which hit a forbidden class at **some** $`q\in S`$ up to $`z`$ is at most

```math
\sum_{q\in S,\ q\le z}v_q(\sigma(n))
\le z^{A+1}+\frac{\log k}{\log 2}.
```

Here even multiple hits at the same modulus require distinct factors in the divisor sum product when coming from distinct primes $`p`$. The term $`\log k/\log 2`$ pays for all the extra valuations in the multiplier once.

### Uniform upper sieve

We give details of the sieve input so its dependence on the varying set $`S`$ is explicit. Choose a sufficiently large fixed integer $`K=K(d,A)`$ and put $`z=t^{1/K}`$. In the interval $`(t,2t]`$ sieve out the zero class at each prime up to $`z`$. For $`q\in S`$ with $`2(g+1)<q\le z`$ also sieve out the $`g`$ classes of order $`d`$. The number $`\rho(q)`$ of deleted classes is between 1 and $`1+g`$ and is strictly smaller than $`q`$. The uniform upper bound for the number that survive is

```math
\ll_{d,A}\frac{t}{\log t}\exp(-gF(z))+O_d(t^{1/2}).
```

For clarity, Selberg's upper-bound quadratic form at level $`R=z^D`$ bounds the count by $`t/G(R)+O(R^6)`$, where $`G(R)`$ sums the weights $`\prod_{q\mid b}\rho(q)/(q-\rho(q))`$ over squarefree $`b\le R`$ supported on the sieving primes. One can use the elementary Selberg weights from [Yu's sieve proof](https://doi.org/10.5281/zenodo.24714397): the residue-count remainder for a pair of indices $`b,c`$ is at most $`[b,c]`$, while the individual weights have absolute values at most $`b,c`$, respectively. The same residue counts apply to any finite interval, up to an absolute endpoint constant. The proof uses only the number of forbidden classes, so classes of any fixed order $`d`$ work here.

The unrestricted sum of these positive weights is $`W=\prod_{q\le z}(1-\rho(q)/q)^{-1}`$. Under the weights normalized by $`W`$, the probability a factor $`q`$ occurs is $`\rho(q)/q`$. Thus the expected logarithm of the squarefree index is $`O_d(\log z)`$. Choose $`D`$ fixed and sufficiently large in terms of $`d`$. Markov's inequality gives $`G(R)\ge W/2`$. Mertens' theorem gives $`W\gg_d (\log z)\exp(gF(z))`$; the finitely many small excluded moduli change only the constant. Choose $`K\ge12D`$ and $`K\ge2(A+1)`$. This proves the displayed estimate and makes $`z^{A+1}\le\sqrt t`$.

### The reciprocal-sum iteration

For $`t\ge t_0=\max(C_{d,A},(1+\log(2k))^2)`$, the missed primes from the valuation count contribute $`O(\sqrt t)`$ to the count on $`(t,2t]`$. The unrestricted sum of prime reciprocals in $`(z,t]`$ is $`O_K(1)`$ by Mertens' theorem. Hence $`F(z)\ge F(t)-O_K(1)`$. Also $`e^{gF(t)}\ll_d(\log t)^g`$, so the square-root errors can be absorbed into $`t e^{-gF(t)}/\log t`$. Dividing the count by $`t`$ gives

```math
0\le F(2t)-F(t)\ll_{d,A}\frac{e^{-gF(t)}}{\log t}.
```

The increment is bounded. Applying the mean value theorem to the exponential on this increment gives $`e^{gF(2t)}-e^{gF(t)}\ll_{d,A}1/\log t`$. At the initial point the fixed-progression Mertens estimate yields $`F(t_0)\le g^{-1}\log\log t_0+O_d(1)`$, since $`S`$ lies in the single class 1 modulo $`d`$. Summing over $`t=t_0,2t_0,4t_0,\ldots`$ up to $`X=\log n`$ gives

```math
e^{gF(X)}\ll_{d,A}\log t_0+\log\log X\ll_{d,A}\log\log X.
```

For the last inequality $`k\le1+\log n`$ suffices. It also ensures $`t_0\le X`$ for large $`n`$. The prime divisors of $`n`$ above $`X`$ have reciprocal sum at most $`\log n/(X\log X)`$. Taking logarithms proves the theorem.

### What this leaves for the full conjecture

If $`k\ge c\log\log n`$, the Euler product requires $`\sum_{p\mid n}1/p\ge\log\log\log n-O_c(1)`$. The reciprocal mass in the theorem is of smaller order. For every fixed $`B`$, the primes of exponent at most $`B`$ satisfying $`\gcd(p-1,a_p+1)>1`$ therefore account for a vanishing fraction of the required mass. Indeed one may take a union over primes $`d\le B+1`$ dividing that gcd, with $`A`$ fixed sufficiently large. For example, among primes of exponent two, the class 1 modulo 3 cannot supply a positive fraction of the required mass.

Yu's proof uses forbidden roots and an upper-bound sieve to bound the multiplier when the harmonic sum of the primes of exponent above a fixed bound is controlled. Here the same primes serve as both moduli and candidates. Iterating the resulting exponential factor gives the fourth logarithm even when the high-exponent harmonic sum is uncontrolled. Related use of cyclotomic factors and sieves for restricted exponents goes back to [Yamada](https://arxiv.org/abs/math/0511410). The remaining prime divisors can have a large exponent, or an exponent successor avoiding the small divisors of $`p-1`$. The argument leaves their contribution open.
