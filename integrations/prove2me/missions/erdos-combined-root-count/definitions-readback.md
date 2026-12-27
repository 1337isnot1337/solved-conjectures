# Interval norm, root windows and peak scale

For any polynomial $`P\in\mathbb C[X]`$, its interval norm is

```math
\|P\|_{[-1,1]}=\sup_{x\in[-1,1]}|P(x)|.
```

Here $`x`$ is real, the endpoints are included, and the absolute value is the complex modulus. The zero polynomial has norm zero.

For any integer $`n\ge 0`$ and any real $`\theta,t`$, put $`h=t/n`$ if $`n>0`$ and $`h=0`$ if $`n=0`$. Define

```math
a=\cos(\theta-h),\qquad b=\cos(\theta+h),\qquad
I_n(\theta,t)=[\min\{a,b\},\max\{a,b\}].
```

For $`P\ne 0`$, let $`m_P(z)`$ denote the multiplicity of a root $`z`$. The window count is

```math
N_P(n,\theta,t)=
\sum_{\substack{z\in\mathbb C,\ P(z)=0
                 \\ \mathop{\mathrm{Im}}z=0,\ \mathop{\mathrm{Re}}z\in I_n(\theta,t)}}
m_P(z),
```

where the sum runs over distinct roots satisfying the displayed conditions. An empty sum is zero, and by convention $`N_0(n,\theta,t)=0`$. The interval includes both endpoint values regardless of their order. If they coincide, a root there contributes its multiplicity once. In particular, for $`n=0`$ the window is $`\{\cos\theta\}`$. The parameter $`n`$ need not equal the degree of $`P`$.

Given real $`d,t_1,R`$, the combined count condition for $`P,n,\theta,d,t_1,R`$ means

```math
\forall t\in\mathbb R,\qquad
t_1\lt t\lt R\quad\Longrightarrow\quad
\frac{2dt}{\pi}\lt N_P(n,\theta,t).
```

Neither endpoint is tested. The condition holds vacuously if $`t_1\ge R`$. There is no separate positivity restriction on $`t`$.

For all real $`d,R`$, define the peak scale by

```math
S(d,R)=
\begin{cases}
1 & d<1,
\\ \displaystyle\frac{\exp(-K(d)R)}{\sqrt R} & d\ge 1,\ R>0,
\\ 0 & d\ge 1,\ R\le 0,
\end{cases}
\qquad
K(d)=\frac{2d}{\pi}\log\!\left(\frac{\cos u}{\sin u}\right),
\quad u=\frac{\pi}{4d}\quad(d\ge 1).
```

The logarithm is natural. At $`d=1`$ the coefficient $`K(1)`$ is zero. The value for $`d\ge1`$ and $`R\le0`$ uses the conventions that the real square root is zero on nonpositive arguments and division by zero gives zero.
