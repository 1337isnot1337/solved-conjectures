# A1077 · Read-back of excursion_coverage

For every function $`f:\mathbb N\to\mathbb N`$ and every real $`x>0`$, the following two equivalences hold together for almost every draw $`\omega`$ under the product law of independent uniform coordinates on $`[0,1]`$. The exceptional null set may depend on $`f`$ and $`x`$.

For this draw write $`C_n=\mathop{\mathrm{coveredLength}}(\omega,n,f(n))`$, the maximum total length of pieces selected by at most $`f(n)`$ distinct endpoints through time $`n`$, including the horizon among the available endpoints when $`n>0`$. Use real values for lengths and times in inequalities and quotients below.

## Eventual coverage at the given threshold

There exists $`N\in\mathbb N`$ such that for every natural $`n\ge N`$,
```math
(1-x)n\le C_n,
```
if and only if either $`x\ge 1`$ or **both** of the following conditions hold.

There exists $`M\in\mathbb N`$ such that $`f(n)>0`$ for every natural $`n\ge M`$.

The real family indexed by occupied cells is summable,
```math
  \sum_{(k,j)\in P_f}\frac{\rho(x)^k}{\sqrt{k}},
  \qquad
  P_f=\{(k,j)\in\mathbb N^2:k>0,\ \exists n\in\mathbb N,\ n>0,\ f(n)=k,\ \lfloor k\log n\rfloor_+=j\}.
```
Here $`\rho`$ is the infimum defined from the two integral transforms. Each distinct pair contributes one term, even if many times give the same pair. Summability means that the sums over finite subsets converge to a finite real number as the subsets increase under inclusion.

## Convergence of the covered proportion

The real sequence $`C_n/n`$ tends to $`1`$ as $`n\to\infty`$ through the natural numbers if and only if, for **every** real $`c>0`$, the following series is summable in $`\mathbb R`$,
```math
\sum_{j=0}^{\infty}\exp(-c\,m_j),
\qquad
m_j=\inf_{\mathbb N}\{f(n):n\in\mathbb N,\ n>0,\ \lfloor\log n\rfloor_+=j\}.
```
Thus $`m_j`$ is the least value of $`f`$ in the indicated block, with zero as the empty-set convention. The quotient at time zero has value zero. In both formulas $`\log`$ is natural and $`\lfloor\cdot\rfloor_+`$ is the floor truncated below at zero.
