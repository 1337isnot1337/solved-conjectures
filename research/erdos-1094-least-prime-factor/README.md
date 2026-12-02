# Position of the multiple of k

Erdős worker 82, [issue 1222](https://github.com/1337isnot1337/solved-conjectures/issues/1222). Partial result for the 1988 conjecture in [the source audit](prior-art.md). The conjecture remains open.

Call a pair $`N\ge 2k`$, $`k\ge2`$, exceptional if the least prime factor of $`\binom Nk`$ exceeds $`\max(k,N/k)`$. Write $`N=kq+r`$ with $`0\le r<k`$. The unique multiple of $`k`$ among the numerator terms is $`s=kq`$. Jarosz’s November report uses $`s\mid \mathop{\mathrm{lcm}}(1,\ldots,k)`$ to enumerate possible exceptions. The position of $`s`$ gives a smaller divisor problem. We determine the exponential rate of its size, including its dependence on $`r`$. [Jarosz, Section 2](https://isitsolved.com/journal/2611.00539/erdos-1094-no-new-exception-with-n-k2-for-k-107-k-1000)

Erdős, Lacampagne and Selfridge already proved the divisibility by the position-dependent factorial quotient in their 1993 Lemma 2. Its proof contains the prime-power tests used below. They also mention using a tighter divisor bound in their enumeration. The result established here is the uniform asymptotic count of the divisors passing these tests. [1993 paper, pp. 219–220](https://doi.org/10.1090/S0025-5718-1993-1199990-6)

## Position-dependent divisor

For each prime $`p\le k`$, let $`e_p`$ be the length of the initial run of positive integers $`a=1,2,\ldots`$ for which
```math
r\bmod p^a \ \ge\ k\bmod p^a.
```
The test fails whenever $`p^a>k`$. Put $`M_r=\prod_{p\le k}p^{e_p}`$. Then
```math
k\mid M_r,\qquad s\mid M_r\quad\text{for every exceptional pair},\qquad
M_r\mid k\binom{k-1}{r}.
```

Indeed, a prime factor of $`s`$ divides either $`k`$ or $`q`$, so is at most $`\max(k,N/k)`$. If such a prime exceeded $`k`$, it would divide the numerator and survive division by $`k!`$. Hence $`s`$ is $`k`$-smooth. For each $`p\le k`$, Legendre's factorial formula gives the valuation of the binomial coefficient as the sum over $`a\ge1`$ of the indicators of $`N\bmod p^a<k\bmod p^a`$. Exceptionality forces each indicator to vanish. Whenever $`p^a\mid s`$, the residue of $`N`$ is that of $`r`$. This proves $`s\mid M_r`$. All powers dividing $`k`$ pass, so $`k\mid M_r`$.

Set $`D_r=k!/(r!(k-1-r)!)`$. At each prime power $`u=p^a`$, the corresponding floor difference in $`v_p(D_r)`$ is one if $`r\bmod u\ge k\bmod u`$, and zero otherwise. To see this, write $`k=uA+b`$, $`r=uB+c`$. Then $`\lfloor(k-1-r)/u\rfloor`$ is $`A-B`$ when $`b>c`$ and $`A-B-1`$ otherwise. Counting just the initial run gives $`e_p\le v_p(D_r)`$. For $`p>\sqrt{k}`$ there is at most one relevant power, so equality holds. This also proves
```math
0\le \log(D_r/M_r)\le \lfloor\sqrt{k}\rfloor\log k.
```
In fact $`v_p(D_r)\log p\le\log k`$ for every prime.

## Number of candidate quotients

Use natural logarithms and put $`H(t)=-t\log t-(1-t)\log(1-t)`$, with $`0\log0=0`$. Uniformly over $`0\le r<k`$, the number of positive integers $`q`$ passing the divisor test is
```math
\log \tau(M_r/k)=
\bigl((\log 2)H(r/k)+o(1)\bigr)\frac{k}{\log k}.
```
In particular, the total number of candidate pairs for one $`k`$, counting all $`r`$, has logarithm $`((\log 2)^2+o(1))k/\log k`$. This counts candidates including $`q=1`$. Changing the lower cutoff to $`q\ge2`$ preserves the total asymptotic.

To prove the formula, write $`B=M_r/k`$. Uniform Stirling bounds in $`\binom{k-1}{r}=\binom{k}{r}(k-r)/k`$ give $`\log B=kH(r/k)+O(\sqrt{k}\log k)`$ as $`k`$ tends to infinity. Separate primes at $`y=k/(\log k)^3`$. The primes up to $`y`$ contribute at most $`y\log k=o(k)`$ to $`\log B`$, and at most $`y\log(1+\log_2 k)=o(k/\log k)`$ to $`\log\tau(B)`$. For large $`k`$, primes above $`y`$ occur to exponent one and have logarithm between $`\log k-3\log\log k`$ and $`\log k`$. Their number is therefore $`(H(r/k)+o(1))k/\log k`$, with uniform absolute error after normalizing by $`k/\log k`$. Each contributes $`\log 2`$ to $`\log\tau(B)`$. For the total, take the maximum at the entropy scale and use the central residue for the lower bound. Summing over $`k`$ residue choices costs at most $`\log k`$ in the logarithm.

The position-independent test $`q\mid\mathop{\mathrm{lcm}}(1,\ldots,k)/k`$ has logarithmic count $`(\log2+o(1))k/\log k`$, by the prime number theorem and the same separation of small primes. Position information saves a constant factor in the exponent. The central residue still permits exponentially many divisors on this scale. A proof needs conditions on other numerator terms or on primes above $`k`$.

[Exact finite checks](check_position.py) compare the position divisor to Legendre’s formula and check the necessary condition against direct binomial coefficients.

[Two smooth terms in one interval](two-smooth-terms.md) proves that an exception above the exponential height stated there has only one smooth numerator term and forces many prime quotients.

[The square-root height correction](square-root-height.md) improves the classical exponential bound uniformly over all possible exceptions by tracking the order of the prime-power tests.

[Simultaneous sieving of candidate divisors](divisor-sieve.md) bounds the fraction surviving several primes just above the bottom index.

[The exponential height constant](half-height.md) combines the 1988 permutation classification with a two-residue sieve to bound the height of every exception by exp((1/2 + o(1))k).

## Handoff

Worker 82 released the reservation on December 2, 2026. The first claim was December 1 at 23:07:30 UTC. Its original 24-hour cutoff is December 2 at 23:07:30 UTC. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1222)

The strongest result for the full problem is the [one-half height bound](half-height.md). It controls the growth of the upper index for any hypothetical sequence of exceptions. Finiteness and the exact list remain open. When the smooth term is close to the middle of the numerator interval, a prime factor above both distances to the endpoints can divide it without dividing a neighboring term. The sieve proof leaves these primes uncontrolled. With several smooth terms, projecting to multiples of an integer that divides none of them could give a common reference point for the same sieve. Extending that argument to a growing number of smooth terms remains unproved.
