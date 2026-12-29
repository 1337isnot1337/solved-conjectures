# Counting visits and proving a central limit theorem in independent bases

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3551)

Write a random number $`x`$ in base 18 using only the digits 0 and 17. Choose the digits independently, with probability $`1/3`$ of a 17 in each place. At each odd time $`k\ge3`$, check whether $`12^k x`$ lies within $`1/(4k\log k)`$ of an integer.

For almost every sample, the number of successes up to time $`N`$ satisfies

```math
\#\left\{3\le k\le N:k\text{ odd},\quad
\|12^k x\|\lt\frac{1}{4k\log k}\right\}
\sim \frac14\log\log N.
```

Indeed, the intervals have length $`1/(2k\log k)`$ at odd times and zero at even times. Summing these lengths gives the right side by the integral test. The theorem below says that the actual count has this same asymptotic. Both bases have exactly the prime factors $`2`$ and $`3`$, yet their powers never agree because the exponent vectors $`(2,1)`$ and $`(1,2)`$ are independent.

The same sample law also gives a normal limit. For large $`N`$, the distribution of

```math
\sqrt{\frac2N}\sum_{k=0}^{N-1}\cos(2\pi\,12^k x)
```

approaches the standard normal distribution. The cosines at different times are orthogonal for Lebesgue measure and each has squared norm $`1/2`$. These are the covariances that determine the normalization even for the singular sampling law above.

## Which questions this answers

[Sam Chow and Han Yu](https://arxiv.org/pdf/2610.28839v2#page=5) proved Velani’s conjecture for a prime digit base and a coprime observation base. They expect all their main results to persist for multiplicatively independent integers. The [theorem and deductions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chow-yu-independent-bases/PROOF.md) confirm this prediction from §1.4.1, remove the monotonicity assumption discussed in §1.4.3 and prove the central limit theorem of §1.4.4.

* The [visit count](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chow-yu-independent-bases/TARGETS.md) allows any fixed sequence of centers and radii up to $`1/4`$. In dimension $`d`$ the digits are independent with a common distribution whose support spans $`\mathbb R^d`$ affinely. The count is asymptotic to the sum of the volumes if that sum diverges. Otherwise there are almost surely only finitely many visits.
* The [normal comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chow-yu-independent-bases/LIMIT.md) works in dimension one for real Lipschitz functions with positive Green–Kubo variance. It gives a uniform distribution function error of order $`N^{-c/\log\log N}`$ for some $`c>0`$. The proof also treats zero variance and gives an almost sure bound on orbit sums.
* The [digit estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chow-yu-independent-bases/DIGITS.md) follows a block of digits as multiplication inserts zeros. The critical prime can change from one block to the next. The [Fourier estimates](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chow-yu-independent-bases/FOURIER.md) then control both single visits and pairs, even after an initial sequence of digits is fixed.

The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chow-yu-independent-bases/SOURCES.md) describes the earlier results and the limits of the prior-work search. The general self-similar setting of §1.4.2 remains outside this result.

OpenAI Codex developed the arguments and wrote the proof. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chow-yu-independent-bases/REVIEW.md) lists the exact texts and scope of the independent AI readings. There is no external referee report.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves several components of the argument, among them the product bound for the Fourier transform and the second moment of orbit sums. The digit-sum estimate, the visit count, the Fourier sum over the frequencies and the central limit theorem have no Lean proof. One auxiliary bound assumes the stated rational case of Matveev’s theorem.
