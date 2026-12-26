# An eventual power lower bound for distinct chain sums

Let $`\mathbb N=\{0,1,2,\ldots\}`$. For $`h\in\mathbb N`$, let
```math
P_h=\prod_{i=0}^{h-1}p_i,
\qquad p_0=2\lt p_1=3\lt p_2=5<\cdots,
```
where the $`p_i`$ list all primes in increasing order. Each of the first $`h`$ primes occurs exactly once, with $`P_0=1`$ by the empty product convention.

For $`m\in\mathbb N`$, let $`C(m)`$ count the distinct integers $`n`$ in the inclusive interval $`1\le n\le m`$ for which there exist $`k\in\mathbb N`$ and positive integers $`a_0,\ldots,a_k`$ such that
```math
a_0<\cdots\lt a_k,\qquad
a_i\mid a_j\ \text{for every }0\le i\lt j\le k,\qquad
a_k\mid m,\qquad
n=\sum_{i=0}^k a_i.
```
Every term divides $`m`$. There is no requirement to start at $`1`$ or end at $`m`$. Each term occurs once. The chain must be nonempty, and $`k=0`$ permits any single positive divisor of $`m`$. Multiple representations contribute only one count for the same $`n`$. For example, when $`m=6`$, both $`(3)`$ and $`(1,2)`$ represent $`3`$. Sums above $`m`$ are discarded even when the divisibility conditions hold.

The claim is
```math
\forall\delta\in(0,1)\subset\mathbb R,\qquad
\exists H\in\mathbb N\quad
\forall h\in\mathbb N,\quad
\bigl(h\ge H\ \Longrightarrow\ P_h^{\,\delta}\le C(P_h)\bigr).
```
The threshold may depend on $`\delta`$. The inequality must hold at the threshold and for every larger integer index. The power is a real power, and the count is compared to it as a real number. Equality is allowed. Neither endpoint $`\delta=0`$ nor $`\delta=1`$ is asserted.

For $`m=0`$ the counting interval is empty, so $`C(0)=0`$, even though every positive integer divides zero. For $`m>0`$ both endpoints count by singleton chains, coinciding when $`m=1`$. In particular $`C(P_0)=C(1)=1`$, so the inequality holds with equality at $`h=0`$ if that index is included. The threshold is allowed to be positive.
