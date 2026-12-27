# The largest size satisfying a displacement bound

Write $`\mathbb N=\{0,1,2,\ldots\}`$. For each positive integer $`n`$, let $`I_n=\{0,\ldots,n-1\}`$ and let $`S_n`$ be the set of all permutations of $`I_n`$. For $`\pi\in S_n`$ and any function $`f:I_n\to I_n`$, set
```math
D(\pi,f)=\max_{i\in I_n}\bigl|\pi(f(i))-i\bigr|.
```
This is the ordinary absolute difference of integer representatives. For each $`s\in I_n`$, let
```math
R_s(i)=(s+i)\bmod n,\qquad
F_s(i)=\bigl(s+(n-1-i)\bigr)\bmod n,
```
using remainders in $`I_n`$. Define the dihedral radius by
```math
H(n)=\max_{\pi\in S_n}\ \min_{s\in I_n}
     \min\{D(\pi,R_s),D(\pi,F_s)\}.
```
Set $`H(0)=0`$.

There exist a real constant $`C>0`$ and a positive integer $`k_0`$ such that for every integer $`k\ge k_0`$ there is a natural number $`N`$ that is the greatest element of
```math
\{n\in\mathbb N: 0\lt n\ \text{and}\ n\le H(n)+k\}
```
and satisfies
```math
\left|N-\left(k(k-1)+2\sqrt{2}\,k^{1/4}\right)\right|\le C.
```
In particular, $`N`$ must itself be positive and satisfy $`N\le H(N)+k`$, and every positive integer $`n`$ satisfying $`n\le H(n)+k`$ must obey $`n\le N`$. The estimate uses real arithmetic and the positive real fourth root of $`k`$. The same $`C`$ and $`k_0`$ work for all such $`k`$.
