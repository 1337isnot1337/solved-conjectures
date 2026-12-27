# Gaussian limit for cosine sums with stretched exponential frequencies

Let $`\mathbb N=\{0,1,2,\ldots\}`$, and let $\lambda$ denote Lebesgue measure on $\mathbb R$ with its Borel $\sigma$-algebra.

For every choice of real numbers $c,\alpha,A,C$ satisfying
```math
c>1,\qquad \alpha>0,\qquad A\ge 0,\qquad C\ge 0,
```
take any sequence $m\colon\mathbb N\to\mathbb Z$ such that, for every $k\in\mathbb N$ with $k\ge 1$,
```math
\bigl|m(k)-c^{\,k^\alpha}\bigr|\le C k^A.
```
Here the powers are real powers, with $k$ and $m(k)$ interpreted as real numbers in the inequality. There is no upper bound on $\alpha$ and no separate assumption that the frequencies are positive, distinct or increasing.

For every phase sequence $\theta\colon\mathbb N\to\mathbb R$, every Borel set $B\subseteq[0,1)$ with $\lambda(B)>0$, and every real threshold $t$, the proportion of points in $B$ where the sum is at most $t$ converges to the standard normal distribution function at $t$.
```math
\lim_{\substack{N\to\infty\\ N\in\mathbb N}}
\frac{\lambda\bigl(\{x\in B:S_N(x)\le t\}\bigr)}{\lambda(B)}
=\Phi(t).
```
For every $N\in\mathbb N$ and $x\in\mathbb R$, the normalized sum is
```math
S_N(x)=\sqrt{\frac{2}{N}}\,\sum_{k=1}^{N}
\cos\!\bigl(2\pi m(k)x+\theta(k)\bigr),
```
and the standard normal distribution function at $t$ is
```math
\Phi(t)=\frac{1}{\sqrt{2\pi}}\int_{(-\infty,t]} e^{-y^2/2}\,dy.
```

The sum includes both endpoint indices and uses phases in radians. Neither sequence's entry at $0$ is used. All arithmetic in the summand and the normalization is real, and square roots are nonnegative. At $N=0$ the sum is empty and division by zero has value zero by convention, so $S_0(x)=0$. The integral uses Lebesgue measure. Both measures in the ratio are finite since $B\subseteq[0,1)$, and their values are taken as real numbers.

All parameters, both sequences, $B$ and $t$ are fixed as $N$ grows. Explicitly, for every real $\varepsilon>0$ there exists $N_0\in\mathbb N$ such that for every $N\in\mathbb N$ with $N\ge N_0$,
```math
\left|\frac{\lambda\bigl(\{x\in B:S_N(x)\le t\}\bigr)}{\lambda(B)}-\Phi(t)\right|<\varepsilon.
```
