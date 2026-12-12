# Erdős and Szekeres on the least binomial gcd

**Partial theorem for [Erdős #700(iii)](https://www.erdosproblems.com/700).** The pointwise problem remains open.

**Lean status:** none. Written proof with finite arithmetic checks. No independent mathematical review has been obtained.

[Erdős and Szekeres](https://static.renyi.hu/~p_erdos/1978-46.pdf#page=3) ask whether for each $`A>0`$ and every sufficiently large composite $`n`$ one can find $`1\lt k\le n/2`$ with

```math
\gcd\left(n,\binom nk\right)\lt \frac{n}{(\log n)^A}.
```

**Result.** For each fixed $`A>1`$ there is $`c(A)>0`$ such that at most $`O_A(X^{1-1/A-c(A)})`$ composite integers up to $`X`$ fail the displayed inequality. The exponent $`1-1/A`$ is the benchmark from counting integers with all prime factors at most $`(\log X)^A`$. The theorem saves a power even within that family.

More generally, for any $`b>1`$, among integers with all prime factors at most $`(\log X)^b`$ the number of exceptions for any fixed $`A>0`$ is $`O_{A,b}(X^{1-1/b-c(A,b)})`$ for some $`c(A,b)>0`$. The proof gives many indices of polylogarithmic size and also treats a coprime multiplier fixed before counting.

## Proof and checks

1. [Counting the exceptional integers](exceptional.md) combines a digit condition with Bourgain's multilinear exponential sum bound for arbitrary moduli.
2. [Simultaneous binomial indices](digits.md) constructs one index whose binomial coefficient avoids divisibility by all the selected primes.
3. [Separation of frequencies](separation.md) bounds integer points near a Laurent expansion, using a determinant, reciprocal interpolation and a divisor estimate.
4. [Source check and proof audit](audit.md) records prior work, dependencies and limitations. The [arithmetic check](check_digits.py) tests the index construction independently of the asymptotic proof.

The [research thread](https://github.com/1337isnot1337/solved-conjectures/issues/1450) tracks the remaining pointwise problem.
