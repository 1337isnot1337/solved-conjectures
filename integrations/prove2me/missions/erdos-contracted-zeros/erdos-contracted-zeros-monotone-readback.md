# A criterion for weights with monotone tails

Let $`\mathbb N=\{0,1,2,\ldots\}`$. For every function $`w:\mathbb R\to\mathbb R`$, every real $`X`$, and every sequence $`P:\mathbb N\to\mathbb R[t]`$, write $`P_n=P(n)`$ and assume the following.

There exists a real $`C`$ such that $`0<w(x)<C`$ for every real $`x`$. For every $`m\in\mathbb N`$, the function $`x\mapsto |x|^m w(x)`$ is Lebesgue integrable on $`\mathbb R`$.

$`X>0`$. For every pair of reals $`X\le x\le y`$, both $`w(x)\ge w(y)`$ and $`w(-x)\ge w(-y)`$ hold.

For every $`n\in\mathbb N`$, $`P_n`$ is monic of degree $`n`$ and, for every $`m\in\mathbb N`$ with $`m<n`$,
```math
  \int_{\mathbb R}P_n(x)x^m w(x)\,dx=0.
```

Let $`M_n`$ be the multiset of real roots of $`P_n`$, with multiplicities, and $`Z_n`$ its underlying set. Define
```math
L_n=\inf Z_n,\qquad S_n=\sup Z_n-L_n,\qquad
\theta_n(x)=\arccos\!\left(\frac{2(x-L_n)}{S_n}-1\right)
\quad (x\in M_n),
```
using the inverse cosine with values in $`[0,\pi]`$. For each real $`s`$, put
```math
W_X(s)=
\sup\{x\in\mathbb R:x\ge X,\ w(-x)\ge e^{-s}\}
+\sup\{x\in\mathbb R:x\ge X,\ w(x)\ge e^{-s}\}.
```
Division by zero gives zero. An empty set has infimum and supremum zero by convention, and a set unbounded above has supremum zero.

Under the stated hypotheses, **(A) holds if and only if (B) holds, and (B) holds if and only if (C) holds**, for this same $`w,X,P`$.

**(A) Angular distribution.** For every pair of reals $`0\le a<b\le\pi`$,
```math
\lim_{\substack{n\to\infty\\ n\in\mathbb N}}
\frac{\#\{x\in M_n:a<\theta_n(x)\lt b\}}{n}
=\frac{b-a}{\pi}.
```
The count includes each occurrence of a root and excludes both angular endpoints.

**(B) Slow variation of the root span.** For every real $`c>0`$,
```math
\lim_{\substack{n\to\infty\\ n\in\mathbb N}}
\frac{S_{\lfloor cn\rfloor}}{S_n}=1,
```
where $`\lfloor cn\rfloor`$ is the greatest natural number at most $`cn`$.

**(C) Slow variation of the level width.** For every real $`c>0`$,
```math
\lim_{\substack{s\to+\infty\\ s\in\mathbb R}}
\frac{W_X(cs)}{W_X(s)}=1.
```
