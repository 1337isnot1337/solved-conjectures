# An asymptotic bound for Erdős 1095 and the eight-prime maximum for Erdős 1100

## Erdős 1095

Let $`g(k)`$ be the least integer $`n>k+1`$ for which every prime factor of $`\binom nk`$ exceeds $`k`$. Extending Ethan Yang’s multiplier sieve and Cinna Davis’s [exact classification of the least-common-multiple exceptions](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-1095-uniform-lcm), a square of a truncated centred expansion gives

```math
\limsup_{k\to\infty}\frac{\log g(k)}{k}\le 1-\gamma-\log(\pi/4)\approx0.66435\lt\frac23 .
```

The same bound gives a common admissible upper index in every sufficiently long interval for all columns from $`k`$ through $`k+o(k)`$. A separate carry argument shows that whenever $`k+2`$ is composite, the difference $`D=g(k+1)-g(k)`$ satisfies $`(k+2)\mid D(D-1)`$. [Proof and further bounds](carry.md) · [Original problem](https://www.erdosproblems.com/1095)

## Erdős 1100

Write $`G(k)`$ for the maximum number of coprime consecutive divisor pairs of a squarefree integer with exactly $`k`$ prime factors. Extending [farilyaz’s exact values through seven primes](https://github.com/1337isnot1337/solved-conjectures/pull/1324), we obtain $`G(8)=62`$. The product

```math
11\cdot19\cdot47\cdot61\cdot131\cdot353\cdot1613\cdot1951
=87\,199\,022\,572\,422\,827
```

attains the bound. The relaxed enumeration leaves exactly 128 orders of score 63 and every one requires the same four incompatible strict comparisons of subset weights. [Proof and census](chambers.md) · [Original problem](https://www.erdosproblems.com/1100)

Both growth questions remain open, as do the extreme limits of the successive ratios in Erdős 1095.

## Exact arithmetic replay

The [certificate](certificate.json) gives the divisor witnesses, relaxed census, 128 refuted orders, binomial minima and finite sieve identities. With Python 3.10 or later and a C++17 compiler with OpenMP, run from this directory:

```sh
python3 -I -B verify.py --full --scalar
```

The scalar recurrence enumerates every relaxed seven-atom order and bounds its eight-atom extensions. The verifier checks the complete output against the certificate, verifies the contradiction for each of the 128 leaves, and counts coprime adjacencies independently by integer gcds. The analytic bound follows from the polynomial minorant and prime number theorem in [the proof](carry.md), with rational arithmetic for the strict comparison with $`2/3`$.
