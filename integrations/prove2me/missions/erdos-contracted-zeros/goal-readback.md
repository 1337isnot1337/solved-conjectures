# A counterexample under rapid decay

There exist functions $`Q,w:\mathbb R\to\mathbb R`$ and a sequence $`P:\mathbb N\to\mathbb R[t]`$ satisfying all the following conditions simultaneously. Write $`P_n=P(n)`$ and include zero in $`\mathbb N`$.

**1.** There exists a function $`F:\mathbb C\to\mathbb C`$, complex differentiable everywhere, such that $`F(x)=Q(x)`$ for every real $`x`$, identifying real numbers with their images in $`\mathbb C`$.

**2.** For every real $`x`$, $`Q(-x)=Q(x)`$ and $`Q''(x)\ge 2`$. For every pair of reals $`0<x\le y`$,
```math
   \frac{Q'(x)}{x}\le\frac{Q'(y)}{y}.
```

**3.** For every real $`x`$, $`w(x)=\exp(-Q(x))`$. There exists a real $`C`$ such that $`0<w(x)<C`$ for every real $`x`$. For every $`m\in\mathbb N`$, $`x\mapsto |x|^m w(x)`$ is Lebesgue integrable on $`\mathbb R`$. For every real $`k>0`$,
```math
   \lim_{|x|\to\infty}\frac{w(x)}{\exp(-|x|^k)}=0.
```

**4.** For every $`n\in\mathbb N`$, $`P_n`$ is monic of degree $`n`$, and for every $`m\in\mathbb N`$ with $`m<n`$,
```math
   \int_{\mathbb R} P_n(x)x^m w(x)\,dx=0.
```
For each such $`n`$, the multiset of real roots of $`P_n`$ has cardinality $`n`$ and has no repetitions.

**5.** Let $`Z_n`$ be the set of these roots. Put $`L_n=\inf Z_n`$, $`S_n=\sup Z_n-L_n`$, and define
```math
   A_n=\frac{\#\left\{x\in Z_n:
       \frac{\pi}{3}<\arccos\!\left(\frac{2(x-L_n)}{S_n}-1\right)
       <\frac{2\pi}{3}\right\}}{n}.
```
Here $`\arccos`$ takes values in $`[0,\pi]`$, the infimum and supremum of the empty set are taken as zero, and division by zero gives zero. The sequence $`A_n`$ fails to converge to $`1/3`$. Explicitly, there exists a real $`\varepsilon>0`$ such that for every $`N\in\mathbb N`$ there exists $`n\in\mathbb N`$ with $`n\ge N`$ and
```math
   \left|A_n-\frac13\right|\ge\varepsilon.
```
