# Prime exponents and valuations at selected primes

Let $`M`$ be a fixed squarefree integer greater than one and let $`A`$ be a nonempty set of reduced residue classes modulo $`M`$. Put $`\delta=|A|/\varphi(M)`$. Suppose $`n`$ is multiply perfect with integer multiplicity $`k`$. Write $`p^a\parallel n`$ for the exact prime powers in $`n`$ and set $`X=\log n`$. Define

```math
T=\sum_{q\mid M,\ q\ \mathrm{prime}}v_q(kn),
\qquad
E_A=\sum_{\substack{p^a\parallel n,\ p\le X,\ p\bmod M\in A\,;\ \gcd(\sigma(p^a),M)=1}}\frac1p.
```

**Proposition.** For $`X\ge3`$ one has

```math
k\ll_M (\log X)^{1-\delta}\big(\log(2+T)\big)^\delta \exp(E_A).
```

**Proof.** Call a prime divisor $`p`$ charged if its geometric sum $`\sigma(p^a)`$ has a prime factor in $`M`$. The number of charged primes, counted without weights, is at most $`T`$ by multiplicativity and $`\sigma(n)=kn`$. Put $`U=\max(3,T)`$. Charged primes above $`U`$ have reciprocal sum at most $`T/U\le1`$. Below $`U`$, the reciprocal sum in classes $`A`$ is at most $`\delta\log\log U+O_M(1)`$ by Mertens' theorem for fixed arithmetic progressions. Thus the charged primes in these classes contribute at most this last bound plus one, regardless of their exponents.

Among primes up to $`X`$ in the other reduced classes, the entire reciprocal sum is at most $`(1-\delta)\log\log X+O_M(1)`$. Primes dividing $`M`$ contribute a bounded amount. The reciprocal sum over prime divisors of $`n`$ above $`X`$ is at most $`\log n/(X\log X)`$ by bounding their number. Finally,

```math
\log k\le\sum_{p\mid n}-\log(1-1/p)
       \le\sum_{p\mid n}1/p+O(1).
```

Separating the four contributions and exponentiating proves the assertion.

**Consequence.** Suppose $`k\ge c\log\log n`$ for some fixed $`c>0`$ along an unbounded sequence. For every fixed choice of $`M,A`$, one then has

```math
E_A\ge \delta\log\!\left(\frac{\log X}{\log(2+T)}\right)-O_{M,c}(1).
```

In particular, if $`E_A`$ stays bounded then $`T\ge X^\eta`$ eventually for some $`\eta>0`$. Since $`k\le 1+\log n`$ and also $`k\ll\log X`$ by the same Euler-product bound, the contribution of $`k`$ to $`T`$ is $`O(\log\log X)`$ and cannot account for that power. At least one prime dividing $`M`$ must have exponent in $`n`$ of order at least $`X^\eta/\omega(M)`$, up to a constant.

**Reading the exceptional exponents.** For $`p`$ in a reduced class and $`q\mid M`$ prime, if $`p\equiv1\pmod q`$ then $`q\mid\sigma(p^a)`$ exactly when $`q\mid a+1`$. Otherwise it holds exactly when the order of $`p`$ modulo $`q`$ divides $`a+1`$, by summing the geometric series in the field of $`q`$ elements. Thus $`E_A`$ depends on divisibility properties of the exponent plus one and can be small even for arbitrarily large exponents.

For example take $`M=2`$ and its sole reduced class. Then $`E_A`$ counts reciprocals only of odd primes of positive even exponent up to $`X`$. The bound is $`k\ll\exp(E_A)\log(2+v_2(kn))`$. A near-maximal sequence on which those reciprocal sums stay bounded must have $`v_2(n)\ge (\log n)^\eta`$ for some positive $`\eta`$. This alternative alone is consistent with the size of $`n`$.

The upper-bound sieve and high-exponent harmonic sum in [Yu's paper](https://doi.org/10.5281/zenodo.24714397) give another use of the valuation count. The all-primes missing-mass comparison is recorded in the [Erdős Problem a Day report](https://erdosproblemaday.com/report/1053).
