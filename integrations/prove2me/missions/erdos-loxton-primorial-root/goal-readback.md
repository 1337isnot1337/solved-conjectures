# The limiting ratio for the root of a count of distinct chain sums

Let $`\mathbb N=\{0,1,2,\ldots\}`$, and let $`p_0=2,p_1=3,p_2=5,\ldots`$ be the primes in increasing order. For every $`h\in\mathbb N`$ define
```math
P_h=\prod_{0\le i\lt h}p_i.
```
Each of the first $`h`$ primes occurs once, and the empty product is $`P_0=1`$.

For each $`m\in\mathbb N`$, define $`C(m)`$ to be the number of distinct integers $`n`$ with $`1\le n\le m`$ for which there exist $`k\in\mathbb N`$ and positive integers $`a_0,\ldots,a_k`$ satisfying
```math
a_0<\cdots\lt a_k,\qquad
a_i\mid a_j\quad(0\le i\lt j\le k),\qquad
a_k\mid m,\qquad
\sum_{i=0}^k a_i=n.
```
All the terms divide $`m`$. A chain may begin above $`1`$ or end below $`m`$. Each term is used once. Empty chains are excluded, and $`k=0`$ allows a single positive divisor. The count includes a sum only once even if chains of different lengths give it, as happens for $`(3)`$ and $`(1,2)`$ when $`m=6`$. A chain whose sum exceeds $`m`$ contributes nothing.

For positive integer $`h`$, form the real ratio
```math
R_h=\frac{C(P_h)^{1/h}}{h/(e\ln 2)},
\qquad e=\exp(1),
```
where $`\ln`$ is the natural logarithm. The positive real $`h`$-th root applies to the count alone. The claim is
```math
\lim_{h\to\infty} R_h=1.
```
Equivalently, for every real $`\varepsilon>0`$ there exists $`H\in\mathbb N`$ such that for every $`h\in\mathbb N`$ with $`h\ge H`$, one has $`|R_h-1|<\varepsilon`$.

The counting interval is empty at $`m=0`$, giving $`C(0)=0`$ even though every positive integer divides zero. For positive $`m`$, both $`1`$ and $`m`$ count by singletons. At $`m=1`$ these coincide, so $`C(P_0)=1`$. To define the displayed ratio at $`h=0`$, take division by zero to have value zero. Then the exponent is zero, the numerator is $`1`$, the denominator is zero, and $`R_0=0`$. This initial value has no effect on the limit, since one may take $`H\ge1`$.
