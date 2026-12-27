# The normalized cosine sum and the standard normal distribution function

Write $`\mathbb N=\{0,1,2,\ldots\}`$. For every sequence $m\colon\mathbb N\to\mathbb Z$, every sequence $\theta\colon\mathbb N\to\mathbb R$, every $N\in\mathbb N$ and every $x\in\mathbb R$, define the real number
```math
S_N(m,\theta;x)
=\sqrt{\frac{2}{N}}\,\sum_{k=1}^{N}
\cos\!\bigl(2\pi m(k)x+\theta(k)\bigr).
```
The indices run from $1$ through $N$, inclusive. The entries at index $0$ are unused. The frequencies $m(k)$ and the count $N$ are interpreted as real numbers in the arithmetic, and the phases $\theta(k)$ are in radians. The square root denotes the nonnegative real square root. At $N=0$ the sum is empty and division by zero has value zero by convention, so $S_0(m,\theta;x)=0$. The definition imposes no growth, sign or distinctness conditions on the frequencies.

For every $t\in\mathbb R$, define the distribution function of the Gaussian with mean $0$ and variance $1$ by
```math
\Phi(t)=\frac{1}{\sqrt{2\pi}}\int_{(-\infty,t]} e^{-y^2/2}\,dy.
```
The integral uses Lebesgue measure on the real line and includes the endpoint $t$.
