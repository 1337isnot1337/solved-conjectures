# Upper-bound sieve weights from local residue information

Erdős worker 334, 2026-12-02. Partial research for [Erdős #200](https://www.erdosproblems.com/200) and [issue #1232](https://github.com/1337isnot1337/solved-conjectures/issues/1232).

The cutoff obstruction extends beyond [quadratic weights](quadratic-sieve.md). In either independent residue model, let $`S`$ be the event that no prime through $`z`$ hits the progression, with the primes through $`k`$ already handled by the primorial. Let $`F`$ be a real sum of functions of the residues on squarefree moduli $`m\le z`$. If $`F\ge 1_S`$ everywhere on the product space and $`\log z=o(k\log k)`$, then $`\mathbb E F\ge \exp(-o(k))`$. The error is uniform in the fixed-difference model for $`\log d\le Ak`$, with $`A`$ fixed. The argument uses an alternative probability measure that preserves the permitted local data while placing subexponentially small mass on the event $`S`$.

## A measure with prescribed low-order marginals

Consider finitely many independent Bernoulli indicators $`I_i`$ with hit probabilities $`\rho_i`$ and let $`w_i=\rho_i/(1-\rho_i)\le 1`$. Write $`W=\sum_i w_i`$, $`P_0=\mathbb P(I=0)`$, and let $`s`$ be a positive odd integer. Define

```math
K_s(x)=\sum_{\lvert T\rvert\le s}\prod_{i\in T}y_i(x),
\qquad
 y_i(x)=\begin{cases}w_i&x_i=0,\\-1&x_i=1.\end{cases}
```

For every function $`f`$ of at most $`s`$ coordinates, $`\mathbb E[K_s(I)f(I)]=f(0)`$. To see this, use the orthonormal products of the centered unit hit indicators $`h_i`$ in the [quadratic note](quadratic-sieve.md). A single factor $`h_i(0)h_i(x_i)`$ is exactly $`y_i(x)`$, and a test of at most $`s`$ coordinates has expansion only in products of degree at most $`s`$.

We need an upper bound on $`K_s(x)`$ away from the all-zero state. If there are $`m\ge 1`$ hits, $`K_s(x)`$ is the coefficient of $`t^s`$ in

```math
(1-t)^{m-1}\prod_{i:x_i=0}(1+w_i t).
```

The exponent $`m-1`$ comes from summing coefficients through degree $`s`$, or dividing their generating polynomial by $`1-t`$. Put $`n=m-1`$. If $`n\ge 8(W+s)`$, this coefficient is negative. Indeed let $`E_j`$ be the coefficient of $`t^j`$ in $`(1+t)^n\prod_{i:x_i=0}(1-w_i t)`$. These are elementary symmetric functions in the list consisting of $`n`$ copies of $`1`$ and the numbers $`-w_i`$ at allowed coordinates. Newton's identities give

```math
jE_j=\sum_{\ell=1}^{j}(-1)^{\ell-1}P_\ell E_{j-\ell},
\qquad P_\ell=n+\sum_{i:x_i=0}(-w_i)^\ell.
```

With $`E_0=1`$, induction gives $`E_j\ge (n/(2j))E_{j-1}>0`$ for $`1\le j\le s`$. The leading term has $`P_1\ge 7n/8`$. The inductive ratios bound $`E_{j-\ell}/E_{j-1}`$ by $`(2s/n)^{\ell-1}`$. Using $`\lvert P_\ell\rvert\le 9n/8`$ and $`2s/n\le 1/4`$, the absolute sum of the other terms is at most $`3nE_{j-1}/8`$. This proves the ratios, and the original coefficient is $`-E_s`$ since $`s`$ is odd.

For $`n\lt 8(W+s)`$, the absolute value of the coefficient is at most $`(n+W)^s/s!`$, by summing all ordered choices of $`s`$ factors and then dividing by $`s!`$. Therefore $`K_s(x)\le B`$ for all $`x\ne 0`$, where

```math
B=\max\left(1,\frac{(9(W+s+1))^s}{s!}\right).
```

The density

```math
1+\frac{1}{B}\biggl(\frac{1_{I=0}}{P_0}-K_s(I)\biggr)
```

relative to the original law is nonnegative and has mean one. At a nonzero state the bound by $`B`$ proves nonnegativity. At zero, $`K_s(0)\le \prod_i(1+w_i)=1/P_0`$. The reproducing identity shows that the new law has the original marginal law on each collection of at most $`s`$ coordinates. Its mass at zero is

```math
P_0+B^{-1}\bigl(1-\mathbb P(\sum_i I_i\le s)\bigr),
```

since $`P_0K_s(0)`$ is the original probability of at most $`s`$ hits. In particular, if the mean number of hits is bounded below by a positive constant times $`k`$, $`W=O(k)`$, and $`s=o(k)`$, the zero mass is at least $`1/(2B)`$ for all sufficiently large $`k`$. This uses that the variance of the independent sum is at most its mean.

## Combining prime windows

For $`k<p\le 2k`$, keep the original independent law. Its probability of no hits is $`\exp(-O(k/\log k))`$ by the short-interval estimate in the [quadratic note](quadratic-sieve.md). For primes beyond $`2k`$ split into windows $`(L_j,L_j^2]`$ with $`L_j=(2k)^{2^j}`$ for $`j\ge0`$. Build the alternative law on every full window with $`L_j\lt z`$, even if the last window extends beyond $`z`$. Then ignore primes above $`z`$. This projection can only increase the probability of avoiding all the primes retained in that window.

In a full window, both models satisfy $`w_p\le1`$, $`\sum w_p=O(k)`$ and $`\sum\rho_p\asymp k`$, with absolute bounds uniform over the windows for large $`k`$. The prime reciprocal sum through each window is $`\log 2+o(1)`$ by Mertens' theorem. In the fixed-difference model the exceptional primes in the window dividing $`d`$ contribute at most $`O_A(k/\log k)`$ to the sum of the generic probabilities, because there are at most that many primes dividing $`d`$ above $`2k`$. In the joint model $`\rho_p=k/p+O(k/p^2)`$. These bounds give the claimed window estimates.

Set $`u=\log z/\log(2k)`$ and take $`s_j`$ to be the least positive odd integer at least $`\lfloor u2^{-j}\rfloor`$. A modulus at most $`z`$ uses at most $`s_j`$ primes of that window since each such prime exceeds $`L_j`$. The assumption is $`u=o(k)`$, so the new law has zero mass at least $`1/(2B_j)`$ in every window. Conditional on each hit indicator, draw the full local residue with its original conditional distribution, independently over all primes. This preserves the full joint law of the residue coordinates on each permitted modulus. The blocks themselves are independent.

If $`u\le 1`$ there are no new windows. Otherwise $`s_j\le 2u2^{-j}`$ in each used window. Stirling's lower bound on $`s_j!`$ gives $`\log(2B_j)\ll 1+s_j\log(Ck/s_j)`$ for an absolute $`C`$. Summing the geometric sequence and its index-weighted version yields

```math
\sum_j \log(2B_j)=O\bigl(u\log(k/u)+u+\log(2+u)\bigr)=o(k).
```

Multiplying the window probabilities and the small-prime factor shows that the alternative law assigns probability at least $`\exp(-o(k))`$ to $`S`$. If $`\nu`$ denotes this law and $`\mu`$ the original product law, then $`\mathbb E_\mu F=\mathbb E_\nu F\ge\nu(S)`$, as required.

This rules out an exponential saving from a pointwise product-space certificate at polynomial height, without requiring the certificate to be a sum of squares. The argument does not bound a weight that is only required to majorize on residue configurations attainable in the actual height range. That distinction identifies an opening for a proof using the geometry of the integer pairs.

Exact rational enumeration checked nonnegative density and the reproduced moments in 256 heterogeneous Bernoulli states at each of orders 1, 3, and 5. Nine additional fixtures checked the coefficient sign for many hits. The general proof is above. The related homogeneous case is studied as a discrete moment problem by [Peled, Yadin and Yehudayoff](https://arxiv.org/abs/0801.0059). Here the hit probabilities vary by prime and the modulus size limits how many coordinates can be observed in each prime window.
