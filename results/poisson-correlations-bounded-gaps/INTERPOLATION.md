# A small interpolation correction for Poisson counts

This proves the interpolation lemma used to [remove empty runs](FINITE-ORDER.md). All logarithms are natural.

**Lemma.** Let $`K`$ be a sufficiently large integer and let

```math
 \lambda=K/2+8\sqrt{K\log K}.
```

There exist $`K`$ distinct positive integers $`n_1\lt\cdots\lt n_K`$ such that the coefficients

```math
 b_i=\prod_{j\ne i}\frac{n_j}{n_j-n_i}
```

satisfy

```math
 p(0)=\sum_i b_i p(n_i)\quad(\deg p\le K-1),
 \qquad
 \max_i \frac{|b_i|n_i!}{\lambda^{n_i}}\le\frac1{10K}.
```

The identity is Lagrange interpolation. To bound its cost we choose quantiles of a density of mass $`K`$, bounded by one so that rounding gives distinct integers. We first calculate the logarithmic potential that controls the product.

## 1. The continuous calculation

Put $`t=K/(2\lambda)\lt1`$. For $`0\lt s\le t`$ let $`\omega_s`$ be the law of

```math
 1+s+2\sqrt{s}\cos\theta,\qquad 0\le\theta\le\pi
```

with $`\theta`$ uniform. Define $`\nu=2\int_0^t\omega_s\,ds`$, of mass $`2t`$, supported on

```math
 [a,b]=[(1-\sqrt t)^2,(1+\sqrt t)^2].
```

For $`x`$ in the interior of this interval write $`s_-=(\sqrt{x}-1)^2`$ and $`s_+=(\sqrt{x}+1)^2`$. The arcsine density and the factorization $`4s-(x-1-s)^2=(s-s_-)(s_+-s)`$ give

```math
 \frac{d\nu}{dx}
 =\frac{2}{\pi}\int_{s_-}^t
 \frac{ds}{\sqrt{(s-s_-)(s_+-s)}}
 =\frac2\pi\arccos\frac{1+x-t}{2\sqrt x}\le1 .
```

The density is positive throughout the interior. In particular the following logarithmic integrals are finite. We claim that, throughout the support,

```math
 x\log x-x+\int\log\frac{y}{|x-y|}\,d\nu(y)
 =-1+t-t\log t. \tag{1}
```

To see this, put $`U_s(x)=\int\log|x-y|\,d\omega_s(y)`$ and $`d=x-1-s`$. We have

```math
 U_s(x)=
 \begin{cases}
 \tfrac12\log s & |d|\le2\sqrt{s},\\ \log\!\left((|d|+\sqrt{d^2-4s})/2\right)&|d|\gt2\sqrt{s}.
 \end{cases}
```

Indeed the average can equally be taken over the full circle. Multiply $`d-2\sqrt{s}\cos\theta`$ by $`e^{i\theta}`$ and factor the quadratic. Each root $`z`$ contributes the circle average of $`\log|e^{i\theta}-z|`$, equal to $`\log\max(1,|z|)`$ by the power series inside the circle, inversion outside, and the integrable logarithmic limit on the circle. The two roots have product one. This gives the formula, including $`U_s(0)=0`$ since $`s\lt1`$.

For fixed $`s`$ this potential is absolutely continuous on $`[a,b]`$, with integrable inverse square root singularities in the derivative at the two edges. For $`x\in[a,b]`$ and $`x\ne1`$ the derivative vanishes for $`s\gt s_-`$. For $`0\lt s\lt s_-`$ it has sign $`\mathop{\mathrm{sgn}}(x-1)`$. Integrating gives

```math
 2\int_0^t U'_s(x)\,ds
 =2\mathop{\mathrm{sgn}}(x-1)
 \int_0^{s_-}\frac{ds}{\sqrt{(s_--s)(s_+-s)}}
 =\log x.
```

For the last equality substitute $`u=(1+x-s)/(2\sqrt x)`$. The integral without the prefactor is $`\mathop{\mathrm{arcosh}}((1+x)/(2\sqrt x))=|\log x|/2`$. The same computation with absolute values gives an integrable bound $`|\log x|`$, justifying integration of the derivative by Fubini. Consequently $`2\int_0^t U_s(x)\,ds`$ differs from $`x\log x-x`$ by a constant on the support. At $`x=1`$ the integrated potential is $`\int_0^t\log s\,ds=t\log t-t`$. Together with $`U_s(0)=0`$ this proves (1).

## 2. Quantiles and rounding

Let $`\mu`$ be $`\lambda`$ times the pushforward of $`\nu`$ under $`x\mapsto\lambda x`$. It has mass $`K`$ and density at most one on $`[A,B]=[\lambda a,\lambda b]`$. For large $`K`$ we have $`\lambda\le K`$, $`B\le4\lambda`$ and

```math
 A=\lambda(1-\sqrt{t})^2
 \ge \frac{(\lambda-K/2)^2}{4\lambda}
 \ge16\log K .
```

Take $`u_i`$ to be the quantile of mass $`i-1/2`$ from the left and put $`n_i=\lfloor u_i\rfloor`$. Then $`u_{i+1}-u_i\ge1`$, so the integers are strictly increasing and positive.

For every continuous function $`f`$ of bounded variation on $`[A,B]`$,

```math
 \left|\sum_{j=1}^K f(u_j)-\int f\,d\mu\right|
 \le \mathop{\mathrm{Var}}_{[A,B]} f .
```

Partition into successive intervals of mass one. Each contains its corresponding quantile and contributes error at most its oscillation. Apply this first to $`\log v`$ and then to $`\log\max(1,|u_i-v|)`$. Their variations are at most $`\log(4\lambda)`$ and $`2\log(4\lambda)`$ respectively. The latter function is zero at $`u_i`$, agrees with the untruncated logarithm at every other quantile and dominates it in the integral. Hence

```math
 \begin{split}
 \sum_{j\ne i}\log n_j
 &\le \int\log v\,d\mu(v)+\log(4\lambda),\\ \sum_{j\ne i}\log|u_i-u_j|
 &\ge \int\log|u_i-v|\,d\mu(v)-2\log(4\lambda).
 \end{split}
```

Since $`|u_i-u_j|\le |n_i-n_j|+1`$ and $`|n_i-n_j|\ge|i-j|`$, rounding reduces the second sum by at most

```math
 2\sum_{h=1}^{K-1}\log(1+1/h)=2\log K .
```

Finally integrating the increasing function $`\log v`$ gives $`\log(n!)\le n\log n-n+1+\log n`$. On $`[1,4\lambda]`$ the derivative of $`v\log(v/\lambda)-v`$ has absolute value at most $`\log(4\lambda)`$. It follows that

```math
 \log(n_i!/\lambda^{n_i})
 \le u_i\log(u_i/\lambda)-u_i+1+2\log(4\lambda).
```

Adding these estimates and scaling (1) at $`x=u_i/\lambda`$ gives

```math
 \log\frac{|b_i|n_i!}{\lambda^{n_i}}
 \le -\lambda(1-t+t\log t)
       +1+5\log(4\lambda)+2\log K .
```

For $`0\lt t\le1`$, $`1-t+t\log t\ge(1-t)^2/2`$ by the second derivative bound $`1/t\ge1`$ and vanishing value and derivative at one. Therefore

```math
 \lambda(1-t+t\log t)
 \ge\frac{(\lambda-K/2)^2}{2\lambda}
 \ge32\log K .
```

The error terms leave the right side of the logarithmic bound at most $`-\log(10K)`$ for all sufficiently large $`K`$. This proves the lemma.
