# G1 · Limit of the fraction of partitions satisfying coverage

The statement `prime_power_limit` is for every fixed real number $`x`$. For each natural number $`n\ge 0`$, let $`\mathcal P_n`$ be the set of all unordered partitions of $`n`$ into positive integers, allowing repeated parts. For $`\mu\in\mathcal P_n`$ let $`M(\mu)`$ be the least common multiple of its parts. Put $`L=\log n`$ and define the real cutoff

```math
C(n,x)=\frac{2\pi}{\sqrt{6}}\,\frac{\sqrt n}{L}
       \left(1+\frac{5\log L-x}{L}\right).
```

Let $`A_n(x)`$ consist of precisely those $`\mu\in\mathcal P_n`$ for which, for every natural prime $`p`$ and every natural exponent $`r\ge 1`$, if the natural power $`p^r`$, viewed as a real number, is at most $`C(n,x)`$, then $`p^r`$ divides $`M(\mu)`$ in the natural numbers. Equality with the cutoff is included. The exponent one is included and zero is excluded.

Each partition counts once. The numerator counts the members of $`A_n(x)`$ and the denominator counts all members of $`\mathcal P_n`$. Both counts are converted to real numbers before division. The asserted limit along the natural numbers is

```math
\lim_{n\to+\infty}\frac{\# A_n(x)}{\#\mathcal P_n}
   =\exp\!\left(-8\sqrt{\pi}\,\exp(-x/2)\right).
```

Explicitly, for each $`x\in\mathbb R`$ and each real $`\varepsilon>0`$, there exists $`N\in\mathbb N`$, which may depend on both, such that for every $`n\in\mathbb N`$ with $`n\ge N`$, the absolute difference between this fraction and the displayed limit is strictly less than $`\varepsilon`$.

All logarithms are natural and all square roots are nonnegative. The sequence includes $`n=0`$ and $`n=1`$. With $`\log 0=0`$ and division by zero giving zero, the cutoff at both indices is zero. Whenever the cutoff is strictly below two, every partition qualifies and the fraction is one. At two, exactly the partitions with even least common multiple qualify. The denominator is positive at every index, including zero, where the unique partition is empty and its least common multiple is one.
