# A radial difference bound on arbitrary angular meshes

This estimate replaces the near and far pair calculation in the
[earlier proof](large-orders.md). We apply it in the
[odd-order theorem above 1,000](thousand.md).
The regularization below uses the resolvent of the circle operator
with Fourier multiplier $`|k|`$. We separate its contribution from the
error for short angular intervals.

## Statement

Use the increasing angles $`\theta_j`$, empirical probability measure
$`\mu=n^{-1}\sum_j\delta_{\theta_j}`$, image measure $`\nu`$ and mean
circular log loss $`A`$ as in the [angular transport lemma](transport.md).
Integrals on the circle use $`d\sigma=d\theta/(2\pi)`$. For $`n\ge1000`$,
suppose $`U`$ is a real periodic Lipschitz function satisfying

```math
U_1=0,\qquad
\|U'\|_\infty\le\tau=0.38,\qquad
D=\int |U'|^2\,d\sigma\le0.0086,
```

where $`U_k`$ are its Fourier coefficients with the convention
$`e^{-ik\theta}`$. Put

```math
G=\sum_k |k|\,|U_k|^2,\qquad V=\sum_{k\ne0}|U_k|^2,\qquad
B=\frac1{n(n-1)}\sum_{i\ne j}
\frac{(U(\theta_i)-U(\theta_j))^2}{4\sin^2((\theta_i-\theta_j)/2)}.
```

Then

```math
B\le0.402(G+V)+0.25D+0.41A. \tag{1}
```

All decimals in the proof denote exact rational values.

## 1. Regularizing the kernel

Write $`P_t`$ for the Poisson kernel, with coefficients $`e^{-t|k|}`$.
The following two expressions agree by computing the Fourier
coefficients of the periodized Cauchy density,

```math
P_t(x)=\frac{\sinh t}{\cosh t-\cos x}
=\sum_{l\in\mathbb Z}\frac{2t}{(x+2\pi l)^2+t^2}.
```

Take $`\lambda=2/n`$. Let $`R`$ be the operator with multiplier
$`(1+\lambda |k|)^{-1}`$. Its convolution kernel is $`2\lambda H_\lambda`$,
where

```math
\begin{aligned}
H_\lambda(x)&=\frac{1}{2\lambda}\int_0^\infty e^{-v}P_{\lambda v}(x)\,dv
\\ &=\sum_{l\in\mathbb Z}\int_0^\infty
\frac{v e^{-v}}{(x+2\pi l)^2+\lambda^2v^2}\,dv .
\end{aligned}
```

At $`\lambda=0`$ use $`H_0(x)=\sum_l(x+2\pi l)^{-2}
=1/(4\sin^2(x/2))`$. Let $`B_\lambda`$ be the double integral of
$`(U(x)-U(y))^2H_\lambda(x-y)`$ against $`\mu`$ twice, defining the
integrand as zero on the diagonal. For $`\lambda>0`$ this integrand is
continuous, since $`H_\lambda`$ has at most a logarithmic singularity.
Thus $`B_0=(1-1/n)B`$ with the same zero convention.

We claim

```math
B_0-B_\lambda\le16D/n+\tau^2 A. \tag{2}
```

For each translated difference $`s\ne0`$, Jensen's inequality for the
probability density $`v e^{-v}`$ bounds the difference of the kernels
on the line by

```math
\frac1{s^2}-\frac1{s^2+6\lambda^2}
=\frac{1}{s^2}\frac{1}{1+s^2/(6\lambda^2)} .
```

We will use, for $`p>0`$ and $`X\ge0`$,

```math
\frac{1}{1+Xp^2}\le\frac{8p}{1+X}+\psi(p),
\qquad \psi(p)=p-1-\log p. \tag{3}
```

For $`p\ge1/2`$ the first term on the right suffices by multiplication.
For $`p<1/2`$, the supremum of the difference of the two fractions is
$`(1-\sqrt{8p^3})^2/(1-p^2)`$, by differentiation. This supremum is
decreasing in $`p`$ by the original two fractions. For $`9/32\le p<1/2`$,
$`(1-p)^{3/2}\ge1-3p/2\ge1-\sqrt{8p^3}`$ and
$`\psi(p)\ge(1-p)^2/(1+p)`$ by the log series at $`(1-p)/(1+p)`$.
Below $`9/32`$, use monotonicity of both functions. In each row the
supremum at the left endpoint is at most the third entry, and
$`\psi`$ at the right endpoint exceeds it.

| Left | Right | Bound |
| --- | --- | --- |
| 0 | 0.15 | 1 |
| 0.15 | 0.20 | 0.72 |
| 0.20 | 0.24 | 0.59 |
| 0.24 | 9/32 | 0.48 |

These bounds follow by squaring and using the first eight terms of
$`-\log p=2\sum_{j\ge0}((1-p)/(1+p))^{2j+1}/(2j+1)`$.

For step $`k\ge1`$, set $`s=\theta_{j+k}-\theta_j`$,
$`p=s/(2\pi k/n)`$ and $`b=(U(\theta_{j+k})-U(\theta_j))^2/s^2`$.
The positive translates run over these steps and negative ones give
the same sum after reversal. Multiples of $`n`$ contribute zero.
We have $`b\le\tau^2`$ and $`\langle p b\rangle_j\le D`$, by
Cauchy–Schwarz along the interval followed by counting each angle
$`k`$ times. Thus the line estimate and (3) give

```math
B_0-B_\lambda\le
\frac2n\sum_{k\ge1}
\left(\frac{8D}{1+\pi^2 k^2/6}
+\tau^2\langle\psi(p)\rangle_j\right).
```

The first series without $`8D`$ sums to at most one by comparison with
$`6/(\pi^2 k^2)`$. The other series uses equation (1) of the
[transport lemma](transport.md). This proves (2).

## 2. A variational estimate

Use $`P_t`$ also for convolution with the Poisson kernel and put

```math
Q(t,\theta)=P_t U,\qquad w(t,\theta)=P_t R(\mu-\sigma).
```

Here and below $`R`$ acts on a measure by multiplying its Fourier
coefficients. Use $`\int_{\mathcal C}`$ for integration in $`dt\,d\sigma`$
on the half cylinder $`t>0`$, and $`\nabla`$ for both derivatives.
We will prove

```math
B_\lambda\le
G+2\int_{\mathcal C} w|\nabla Q|^2+
\int_{\mathcal C} |U'|^2 w^2. \tag{4}
```

First suppose $`U`$ and the density $`m`$ of $`\mu`$ are smooth. For the
operator $`\Lambda=(I-R)/\lambda`$ we have

```math
\langle f,\Lambda f\rangle
=\min_F \left\{
\int_{\mathcal C}|\nabla F|^2
+\frac1\lambda\int |F(0)-f|^2\,d\sigma
\right\}.
```

Here the inner product is in $`L^2(\sigma)`$ and one can use smooth
extensions approaching a constant at infinity. The minimizer is
$`P_t R f`$. Indeed at a fixed trace the harmonic extension minimizes the
Dirichlet integral, by integration by parts. Its cost at frequency $`k`$
is $`|k|`$ times the squared trace coefficient, giving the formula by
scalar minimization. In particular for $`f=m`$ the minimizer is $`1+w`$,
with outward derivative $`\Lambda m`$ at $`t=0`$.

Expanding the squared difference in the kernel gives

```math
B_\lambda=\langle Um,\Lambda(Um)\rangle
-\langle U^2m,\Lambda m\rangle .
```

Use $`F=Q+Uw`$ in the first term. The boundary penalty is
$`\lambda^{-1}\int U^2(1+w(0)-m)^2\,d\sigma`$.
In the second term, write $`m=(1+w(0))+\lambda\Lambda m`$.
The penalty cancels exactly, and the rest of that term is
$`\int_{\mathcal C}\nabla w\cdot\nabla(U^2(1+w))`$ by harmonicity.
All such integrations by parts are valid by truncation, since the
normal derivatives decay exponentially at infinity.

On subtraction, the terms quadratic in $`w`$ leave $`|U'|^2w^2`$
pointwise. In the linear terms replace $`Uw`$ by $`Qw`$ when paired in
the Dirichlet integral with $`Q`$, and $`U^2`$ by $`Q^2`$ when paired with
$`w`$. These replacements preserve the traces and the respective other
factors are harmonic. The linear terms now give

```math
2\nabla Q\cdot\nabla(Qw)-\nabla w\cdot\nabla(Q^2)
=2w|\nabla Q|^2 .
```

Finally $`\int_{\mathcal C}|\nabla Q|^2=G`$. This proves (4).

The same argument applies to our data by Poisson smoothing. In detail,
smooth $`U`$ first with $`m`$ fixed. The smoothed functions converge
uniformly with a common Lipschitz bound and their derivatives converge
in $`L^2`$. The harmonic gradients converge in $`L^2(\mathcal C)`$ and
$`w`$ is bounded with exponential decay. Next approximate $`\mu`$ by its
Poisson smoothings. The left side converges by continuity of the
regularized integrand. On the right, $`w`$ converges in $`L^2(\mathcal C)`$
by its Fourier series since $`\sum_{k\ge1}1/(k(1+\lambda k)^2)<\infty`$.
Also $`\nabla Q\in L^4(\mathcal C)`$. Indeed

```math
|\nabla Q|^2=4\left|\sum_{k>0} k U_k e^{-kt+ik\theta}\right|^2.
```

Square the analytic series inside the modulus and apply Parseval.
At frequency $`j`$ the squared modulus of the convolution coefficient
is at most $`(j-1)\sum_{k=1}^{j-1}|k U_k|^2 |(j-k)U_{j-k}|^2`$.
Integration supplies $`1/(2j)`$, giving
$`\int_{\mathcal C}|\nabla Q|^4\le 2D^2`$. These facts justify the limit.

## 3. The linear term and the norm of the regularization

Set $`L^2=\int_{\mathcal C} w^2`$ and $`m_k=\widehat\mu_k`$.
Then

```math
L^2=\sum_{k\ge1}\frac{|m_k|^2}{k(1+\lambda k)^2}
\le A+0.17/n. \tag{5}
```

To see this, compare the angular energy smoothed by $`e^{-ak}`$ with
that of the regular polygon, for $`a>0`$. The difference is

```math
\sum_{k\ge1}\frac{e^{-ak}}{k}|m_k|^2
-\sum_{j\ge1}\frac{e^{-anj}}{nj}.
```

The diagonal terms cancel. For the other pairs, the sine-product
remainder in the [transport lemma](transport.md), with imaginary shift
$`a/2`$ in the sine argument, is bounded above by the unsmoothed
remainder on every translated interval. The tangent terms sum to zero
for each step. Thus the difference is at most $`(1-1/n)A`$.
Average with $`a=\lambda v`$ against $`v e^{-v}\,dv`$ to obtain (5), since
$`\sum_{j\ge1}1/(j(1+2j)^2)<0.17`$ by summing through $`j=4`$ and bounding
the rest by $`\int_4^\infty dx/(4x^3)`$.

The linear term in (4) satisfies

```math
\left|2\int_{\mathcal C}w|\nabla Q|^2\right|
\le 2\sqrt2\,L\sqrt{D(D-3G+2V)}. \tag{6}
```

Indeed, putting $`b_l=m_l/(1+\lambda l)`$, the integral including its
factor two is

```math
8\mathop{\mathrm{Re}}\sum_{l\ge1} b_l
\sum_{k\ge2} k U_k\overline{U_{k+l}} .
```

This follows by multiplying the series above and integrating the
exponential of rate $`2(k+l)`$. We used $`U_1=0`$. Apply Cauchy–Schwarz
twice with

```math
\sum_{l\ge1}\frac{|b_l|^2}{l}=L^2,\qquad
\sum_{k\ge2} k^2|U_k|^2=D/2 .
```

The remaining factor squared is
$`\sum_{j\ge3}(j-2)(j-1)|U_j|^2/2=(D-3G+2V)/4`$,
which proves (6). In particular this estimate also justifies absolute
summation of the integrated terms.
By (5), (6) is bounded above by

```math
0.2(D-3G+2V)+10 D(A+0.17/n). \tag{7}
```

## 4. The quadratic term

Write $`J=\int_{\mathcal C}|U'|^2w^2`$. If $`D\ge0.001`$, (5) gives

```math
J\le \tau^2(A+0.17/n)\le0.1444 A+0.02455 D. \tag{8}
```

For smaller $`D`$ the constant in (5) needs attention. We use a second
estimate

```math
\sqrt J\le0.448\sqrt A+0.071\sqrt D. \tag{9}
```

Split the measure into $`\nu-\sigma`$ and $`\mu-\nu`$. For the first part
we may discard the multiplier of $`R`$ when bounding the unweighted
squared norm. By the proof of the transport lemma,
$`\sum_{k\ge1}|\widehat\nu_k|^2/k\le1.387 A`$, since
$`c_1(0)=2\log 2`$ and $`c_k(0)\le1+1/(6(k^2-1))`$ for $`k\ge2`$.
This contributes at most $`\tau\sqrt{1.387A}<0.448\sqrt A`$ for positive
$`A`$, and zero otherwise.

For the second part, a primitive of the difference in densities relative
to $`\sigma`$, in distributions, is the periodic function equal to
$`\pi/n-(\theta-\theta_j)/a_j`$ in the $`j`$th gap, with
$`a_j=n(\theta_{j+1}-\theta_j)/(2\pi)`$. Its absolute value is at most
$`\pi/n`$. Since $`\int|P_s'|\,d\sigma=2/(\pi\sinh s)`$, we obtain

```math
\|P_t R(\mu-\nu)\|_\infty
\le\frac2n\int_0^\infty \frac{e^{-v}}{t+\lambda v}\,dv .
```

The integral in $`t`$ of the square of the last bound is
$`\pi^2/(\lambda n^2)`$. Indeed after scaling to $`\lambda=1`$, expanding
the square of the inner integral and integrating in $`t`$ gives

```math
\int_0^\infty\int_0^\infty
e^{-v-u}\frac{\log(v/u)}{v-u}\,du\,dv
=\int_0^1\frac{\log(x/(1-x))}{2x-1}\,dx
=\frac{\pi^2}{4}.
```

Use $`x=v/(v+u)`$ and for the last step expand the log in odd powers
of $`2x-1`$. Thus the second contribution to $`\sqrt J`$ is at most
$`\pi\sqrt{D/(2n)}`$, proving (9).

## 5. Collecting the constants

By (2), (4) and (7),

```math
\begin{aligned}
(1-1/n) B\le{}&0.4(G+V)
+(0.2+17.7/n)D
\\ &+(10D+0.1444)A+J .
\end{aligned}
```

For $`D\ge0.001`$ substitute (8) and use $`D\le0.0086`$.
For $`D<0.001`$ square (9) and bound the cross term by
$`0.064\sqrt{AD}\le0.022 D+0.047 A`$.
In both cases multiply by $`n/(n-1)\le1000/999`$ to get (1).
