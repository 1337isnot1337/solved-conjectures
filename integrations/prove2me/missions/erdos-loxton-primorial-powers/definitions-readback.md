# Prime products and sums along divisibility chains

Write $`\mathbb N=\{0,1,2,\ldots\}`$. List the primes in increasing order as $`p_0=2,p_1=3,p_2=5,\ldots`$. For every $`h\in\mathbb N`$, put
```math
P_h=\prod_{0\le i\lt h}p_i.
```
Each of the first $`h`$ primes occurs once. The empty product is $`P_0=1`$.

For $`m,n\in\mathbb N`$, say that $`n`$ has a chain representation for $`m`$ if there exist $`k\in\mathbb N`$ and positive integers $`a_0,\ldots,a_k`$ satisfying
```math
a_0<\cdots\lt a_k,\qquad
a_i\mid a_j\quad(0\le i\lt j\le k),\qquad
a_k\mid m,\qquad
\sum_{i=0}^k a_i=n.
```
Thus every term divides $`m`$, and each term contributes once. The first term may exceed $`1`$, and the last term need only divide $`m`$. A single term is allowed when $`k=0`$. An empty chain is excluded.

For each $`m\in\mathbb N`$, let
```math
C(m)=\#\{n\in\mathbb N\mid 1\le n\le m\text{ and }n\text{ has a chain representation for }m\}.
```
The range restriction applies to the count. A valid chain may have sum greater than $`m`$, as $`(1,2)`$ does for $`m=2`$. Each eligible sum counts once regardless of the number or lengths of its representations. For instance, $`(3)`$ and $`(1,2)`$ contribute just one value $`n=3`$ for $`m=6`$.

Zero has no representation. For $`m=0`$ every positive integer has a singleton representation since every positive integer divides zero, but the counting interval is empty, so $`C(0)=0`$. For $`m=1`$ the sole possible chain is $`(1)`$, giving $`C(1)=1`$. For every positive $`m`$, the upper endpoint $`m`$ itself counts via $`(m)`$.
