# Erdős #460: the proper and rough parts of the coprime greedy sequence

Tracking issue: [#1164](https://github.com/1337isnot1337/solved-conjectures/issues/1164). Status: **open, being attacked**. Nothing here is a claimed resolution.

## Question

Fix $`n`$. Let $`a_0=0`$ and $`a_1=1`$. For $`k\ge 2`$ let $`a_k`$ be the least integer greater than $`a_{k-1}`$ with $`\gcd(n-a_k,\,n-a_i)=1`$ for all $`i<k`$.

Erdős asked whether $`\sum_{0<a_i<n}1/a_i\to\infty`$ as $`n\to\infty`$ ([Erdős problem 460](https://www.erdosproblems.com/460), [Er77c], [ErGr80]). He also asked about two restricted sums:

- the **proper** terms, those $`i`$ for which $`n-a_i`$ has a prime factor $`\le a_i`$;
- the **rough** terms, the complement.

This page treats the restricted sums.

## Basic facts

1. **Rough terms are always chosen.** A common prime factor of $`n-a`$ and $`n-a'`$ divides $`a-a'`$. So every $`a`$ with $`P^-(n-a)>a`$ is chosen. The rough sum is therefore Chojecki's
   ```math
   f(n)=\sum_{a\lt n}\frac{\mathbf 1_{P^-(n-a)>a}}{a},
   ```
   which diverges on average (problem page). Whether $`f(n)\to\infty`$ for every $`n`$ is the main open question.
2. **Each prime is used once.** Each prime $`q`$ divides $`n-a`$ for at most one chosen $`a`$. Let $`a^*(q)`$ be the first chosen element congruent to $`n`$ modulo $`q`$.
   - Only primes with $`a^*(q)\ge q`$ produce proper terms, so
     ```math
     S_{\mathrm{prop}}(n)\le\sum_{q:\,a^*(q)\ge q}\frac1{a^*(q)}.
     ```
   - The condition $`a^*(q)\ge q`$ says that the residue $`n\bmod q`$ itself is not chosen.
3. **Blocking lemma.** Let $`a'\equiv n\pmod q`$ with $`(n-a')/q^{v_q(n-a')}`$ free of primes $`\le a'`$. Then $`q`$ is used by time $`a'`$: either it was used earlier, or $`a'`$ is chosen.
   - So if $`a`$ is proper and chosen with $`q=P^-(n-a)`$, no such witness $`a'<a`$ exists in the class of $`n`$ modulo $`q`$.
4. **Pointwise bound.** The chosen values $`n-a`$ are pairwise coprime. Hence at most $`\pi(2Y)`$ proper terms lie in $`[Y,2Y]`$, and the range $`a\ge n^{\varepsilon}`$ contributes $`O(\log(1/\varepsilon))`$ for every $`n`$.

## Heuristic and obstacle

- **The heuristic.** Average over $`n`$ and use a second moment for the number of witnesses. This gives
  ```math
  \Pr(a\text{ proper and chosen})\ll\frac{\log\log a}{(\log a)^2},
  ```
  which is summable against $`1/a`$. So the proper sum should be $`O(1)`$ on average. Numerics for $`n\le 2\cdot10^6`$ (screening group 2) give proper sums between 0.15 and 0.68.
- **Small $`a`$.** For $`a\le c\log N`$ the residues of $`n`$ modulo the primes up to $`a`$ are exactly uniform and independent over a full period, so the model is exact.
- **The obstacle.** For $`\log N\le a\le N^{\varepsilon}`$ the fundamental-lemma asymptotics carry relative error $`e^{-s}`$ with $`s=\log N/\log a`$. The second-moment bound then leaks an additive error. Summed over the roughly $`\log N`$ dyadic scales, that error diverges unless $`\varepsilon\to0`$, and the pointwise bound then costs $`\log(1/\varepsilon)`$. The naive argument proves only an average bound of $`O(\log\log\log N)`$.

[Er77c]: P. Erdős, Problems and results on combinatorial number theory III (1977). [ErGr80]: P. Erdős and R. Graham, Old and new problems and results in combinatorial number theory (1980).

## Status at release (2026-11-28)

Session `9d37ccc7` released the reservation in issue 1164 without a proof. The obstacle above is the open step. [`e460_numerics.py`](e460_numerics.py) is the screening group's script for computing the full, proper and rough sums for individual $`n`$.
