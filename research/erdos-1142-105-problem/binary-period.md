# Prime divisors required in the binary period of a candidate

Let $n>8$ satisfy the all-prime condition in Erdős #1142 and put $K=\lfloor\log_2 n\rfloor$. Then $n$ is odd, since otherwise $n-2$ is even and exceeds 2. Write $h$ for the multiplicative order of 2 modulo $n$, equivalently the least positive integer with $n\mid 2^h-1$. Let $F$ be the product of the odd primes $p\le K$ for which 2 is a primitive root. All logarithms below are natural.

**Theorem.** For every fixed $1/2\le\theta<1$, as $K$ tends to infinity, one has unconditionally

```math
\sum_{\substack{K^\theta\lt q\le K\\q\mid h,\ q\ \mathrm{prime}}}
\frac{\log q}{q}
\ge \frac{\log F}{K}-\frac14-\log\frac{1}{2(1-\theta)}-o_\theta(1).
```

Assume the quantitative Artin conjecture for base 2, which follows from the generalized Riemann hypotheses in Hooley's theorem. Let $A=0.3739558\ldots$ be Artin's constant. For every fixed $\theta$ between $1/2$ and $1-\tfrac12\exp(1/4-A)$, with the upper endpoint excluded, any sufficiently large candidate has $\gg_\theta K^\theta/\log K$ distinct prime factors of $h$ in $(K^\theta,K]$. Their product is at least $\exp(c_\theta K^\theta)$ for some $c_\theta>0$. The exponent $\theta=0.55$ is admissible.

In particular, under that hypothesis, any sufficiently large odd divisor $n$ of $2^m-1$ has an allowed nonprime difference whenever $m$ has no prime factor in $(K^{0.55},K]$. This places no upper bound on $m$. The same conclusion follows if $m\le\exp(K^{0.54})$, regardless of its factorization. Indeed $h\mid m$ for such a divisor. Every divisor above 105 of $2^m+1$ is [excluded unconditionally](dyadic-quotients.md) by the forced divisibility by 15. The full 105 problem also allows periods containing all the required factors.

## The weight in shifted primitive-root primes

For each $p\mid F$, the first $p-1$ positive powers of 2 cover all units modulo $p$. They occur at exponents at most $K-1$, with differences greater than $p$ for large $K$. Thus $p\mid n$ and $p-1\mid h$. Also 2 is a quadratic nonresidue modulo $p$, so $p\equiv3$ or $5\pmod8$. These facts constrain the prime divisors of all $p-1$ simultaneously. [Primitive-root forcing](forced-valuations.md)

Write the sum of $\log(p-1)$ over $p\mid F$ as the sum of $\log q$ for each prime power $q^a\mid p-1$, counting each exponent $a\ge1$. The original sum differs from $\log F$ by $O(\log K)$, since $\log(p/(p-1))\le1/(p-1)$. The contribution of $q=2$ is $o(K)$, as the two residue classes give $v_2(p-1)\le2$ and there are $O(K/\log K)$ primes.

Put $Y=\sqrt K/(\log K)^B$, choosing $B$ sufficiently large for Bombieri–Vinogradov at error $O(K/(\log K)^3)$ up to modulus $8Y$. For odd $d=q^a\le Y$, the possible primes belong to two reduced classes modulo $8d$, given by $p\equiv1\pmod d$ and $p\equiv3$ or $5\pmod8$. The sum of their counts, weighted by $\log q$, is at most

```math
\frac{\mathrm{li}(K)}{2}
\sum_{\substack{q^a\le Y\\q\ \mathrm{odd\ prime}}}
\frac{\log q}{\varphi(q^a)}+o(K)
=\left(\frac14+o(1)\right)K.
```

Indeed $\varphi(8d)=4\varphi(d)$, the moduli $8d$ are distinct, and multiplying the sum of maximal progression errors by $2\log K$ still gives $o(K)$. The sum over prime powers is $\log Y+O(1)$ by Mertens' estimate for the primes and the convergent contribution of higher powers. [Bombieri, *On the large sieve*](https://doi.org/10.1112/S0025579300005313)

The contribution of powers $q^a>Y$ with $a\ge2$ is $o(K)$ even without the class restrictions. At most $K/q^a$ integers $p>1$ up to $K$ have $q^a\mid p-1$. The tail sum of $(\log q)/q^a$ tends to zero as $Y$ grows, because the series over $a\ge2$ converges.

For each prime $Y<q\le K^\theta$, the Brun–Titchmarsh inequality for the same two reduced classes gives the upper bound $K/((q-1)\log(K/(8q)))$ on the number of possible $p$. Its hypothesis $8q<K$ holds for all sufficiently large $K$ since $\theta<1$ is fixed. By partial summation with $\sum_{q\le t}(\log q)/q=\log t+O(1)$, the sum of these bounds weighted by $\log q$ is

```math
K\left(\int_{\log Y/\log K}^{\theta}\frac{du}{1-u}+o_\theta(1)\right)
=K\left(\log\frac{1}{2(1-\theta)}+o_\theta(1)\right).
```

Replacing $q-1$ by $q$ and dropping $\log 8$ from the denominator together changes the normalized sum by $o_\theta(1)$. [Montgomery and Vaughan, *The large sieve*, Theorem 2](https://doi.org/10.1112/S0025579300004708)

Every remaining prime $q>K^\theta$ that occurs divides $p-1$ for some $p\mid F$ and hence divides $h$. At most $K/q$ integers $p>1$ contribute for this $q$. Subtract the preceding upper bounds from $\log F+O(\log K)$ and divide by $K$ to obtain the unconditional inequality.

Under quantitative Artin, partial summation gives $\log F=(A+o(1))K$. The right hand side of the theorem is bounded below by a positive constant in the specified range of $\theta$. Each summand on the left is at most $(\log K)/K^\theta$, which gives the number of distinct primes. Multiplying the sum by $K^\theta$ gives a lower bound for the logarithm of their product. This proves the period and divisor assertions. [Hooley's theorem and Artin's constant](https://arxiv.org/pdf/0707.3062)
