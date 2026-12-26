# Counting sizes with equal dihedral and cyclic radii

Let $`\mathbb N=\{0,1,2,\ldots\}`$. For every positive integer $`n`$, write $`I_n=\{0,\ldots,n-1\}`$ and let $`S_n`$ consist of all bijections from $`I_n`$ to itself. For each $`\pi\in S_n`$ and each function $`f:I_n\to I_n`$, define
```math
D(\pi,f)=\max_{i\in I_n}\bigl|\pi(f(i))-i\bigr|,
```
where the difference is taken between ordinary integer representatives. For $`s\in I_n`$, define
```math
R_s(i)=(s+i)\bmod n,\qquad
F_s(i)=\bigl(s+(n-1-i)\bigr)\bmod n.
```
Both remainders are in $`I_n`$. The cyclic radius $`A(n)`$ and the dihedral radius $`H(n)`$ are given by
```math
\begin{aligned}
A(n)&=\max_{\pi\in S_n}\ \min_{s\in I_n}D(\pi,R_s),
\\ H(n)&=\max_{\pi\in S_n}\ \min_{s\in I_n}
       \min\{D(\pi,R_s),D(\pi,F_s)\}.
\end{aligned}
```
Set $`A(0)=H(0)=0`$.

For $`X\in\mathbb N`$, let
```math
E(X)=\#\{n\in\mathbb N:1\le n\le X,\ H(n)=A(n)\},
```
where $`\#`$ denotes the cardinality of the finite set. Each qualifying positive integer is counted once, including $`X`$ itself if it qualifies.

There exist a real constant $`C>0`$ and a positive integer $`X_0`$ such that for every integer $`X\ge X_0`$,
```math
\left|E(X)-\frac{8\sqrt{2}}{5}\,X^{5/8}\right|
\le C\sqrt{X}.
```
The estimate uses real arithmetic, the real power $`X^{5/8}`$, and nonnegative square roots.
