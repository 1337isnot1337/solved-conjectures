# Erdős and Szekeres on the least binomial gcd

**Partial theorem for [Erdős #700(iii)](https://www.erdosproblems.com/700).** The pointwise problem remains open.

**Lean status:** none for our part (iii) result. The proof is written, with finite arithmetic checks and no independent mathematical review.

**Two equality questions.** Write $`f(n)`$ for the minimum below, $`P(n)`$ for the largest prime factor and $`Q(n)`$ for the largest prime power dividing $n$. [Yoshiharu Onishi’s preprint dated 20 November 2026](https://github.com/yoshiyoyoyo44/erdos700/blob/675bb7a082106356cf01c1623672a3cec49d19ca/paper/erdos-700.tex#L35-L55) gives criteria for both $`f(n)=n/P(n)`$ and $`f(n)=n/Q(n)`$. They differ already at $`n=12`$, where $`f(12)=3=12/Q(12)`$ while $`12/P(12)=4`$. See [Onishi’s Lean statement of both criteria](https://github.com/yoshiyoyoyo44/erdos700/blob/675bb7a082106356cf01c1623672a3cec49d19ca/Erdos700/AnswerSets.lean#L38-L45) and [the comparison with later papers](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-700-binomial-gcd/audit.md#equality-results).

[Henriksson’s 8 December draft](https://zenodo.org/records/24973574/files/Erdos-700-prime-power-partitions.pdf#page=1) addresses equality $`f(n)=n/P(n)`$ in part (i). [Agustin](https://zenodo.org/records/25118987/files/Agustin_2026_Erdos_700.pdf#page=1) treats particular products and progressions. [Henriksson’s 17 December draft](https://zenodo.org/records/25311641/files/Erdos-700-i-asymptotic.pdf#page=1) reports an asymptotic count of these equality cases. [Yu’s saving for exceptional exponents](https://doi.org/10.5281/zenodo.24766503) uses the largest prime **power** divisor instead. Our exceptional set consists of composite integers failing a logarithmic inequality.

[Yi Yu, Theorem 1](https://zenodo.org/records/24733426/files/ext_erdosproblems_700_i_sc.pdf#page=1) gives the part (i) equality $`f(mp)=m`$ for a relative-density-one set of primes $`p`$, simultaneously for all integers $`m`$ from two to an explicit bound tending to infinity with $`p`$. The pointwise problem in part (iii) has different quantifiers.

[Erdős and Szekeres](https://static.renyi.hu/~p_erdos/1978-46.pdf#page=3) ask whether for each $`A>0`$ and every sufficiently large composite $`n`$ one can find $`1\lt k\le n/2`$ with

```math
\gcd\left(n,\binom nk\right)\lt \frac{n}{(\log n)^A}.
```

**Result.** For each fixed $`A>1`$ there is $`c(A)>0`$ such that at most $`O_A(X^{1-1/A-c(A)})`$ composite integers up to $`X`$ fail the displayed inequality. The exponent $`1-1/A`$ is the benchmark from counting integers with all prime factors at most $`(\log X)^A`$. The theorem saves a power even within that family.

More generally, for any $`b>1`$, among integers with all prime factors at most $`(\log X)^b`$ the number of exceptions for any fixed $`A>0`$ is $`O_{A,b}(X^{1-1/b-c(A,b)})`$ for some $`c(A,b)>0`$. The proof gives many indices of polylogarithmic size and also treats a coprime multiplier fixed before counting.

## What holds for each input

Write $`D(n)=\max_{1\lt k\le n/2} n/\gcd(n,\binom nk)`$. For every fixed $`A>0`$ there is a fixed positive integer $`r_0(A)`$ with the following property. For every sufficiently large composite $n$, either $`D(n)>(\log n)^A`$ or a proportion tending to one of the squarefree divisors $d$ with $`r_0(A)`$ prime factors satisfy

```math
D(n/d)\ge(\log n)^A.
```

The logarithm still uses the original input. The [divisor proof](divisors.md) also gives a one-prime deletion theorem near the first power of the logarithm. Restoring a deleted prime changes the base expansions, so the bound for a divisor does not settle the question for $n$.

The [cumulative loss theorem](loss.md) gives a separate constraint on a possible exception. In almost every prime base dividing it, a fixed prefix of the expansion loses an arbitrarily prescribed power of the base in the number of strings allowed by Lucas's digit inequalities. The prefix length depends on the prescribed power.

## Proof and checks

1. [Counting the exceptional integers](exceptional.md) combines a digit condition with Bourgain's multilinear exponential sum bound for arbitrary moduli.
2. [Simultaneous binomial indices](digits.md) constructs one index whose binomial coefficient avoids divisibility by all the selected primes.
3. [Separation of frequencies](separation.md) bounds integer points near a Laurent expansion, using a determinant, reciprocal interpolation and a divisor estimate.
4. [Source check and proof audit](audit.md) records prior work, dependencies and limitations. The [arithmetic check](check_digits.py) tests the index construction independently of the asymptotic proof.
5. The [block check](check_loss.py) compares 5,266 choices of multiplier against exact binomial valuations in 140 systems of digit bounds.

The [research thread](https://github.com/1337isnot1337/solved-conjectures/issues/1450) tracks the remaining pointwise problem.

Developed with OpenAI Codex in Cinna Davis’s solved-conjectures project.
