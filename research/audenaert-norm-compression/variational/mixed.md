# The mixed interpolation kernel between two and four

[Completion theorem](completion.md) · [Pointwise estimate](majorant.md) · [Larger exponents](kernels.md) · [Exact diagnostics](check_mixed.py)

**Lemma.** Use the [interpolation convention](kernels.md) for every
$`m>0`$, including $`0<m<1`$. If $`1<r<2`$, then for each fixed
positive $X$ both kernels
```math
 K_r(u,v;X)\ \pm\ \sqrt{X}\, K_{r-1}(u,v;X)                 \tag{1}
```
are positive semidefinite in the positive nodes $u,v$.

Only the two signs in (1) are needed for the
[second derivative comparison](completion.md). The proof represents
the first term by a diagonal measure and the second by a symmetric
integral operator relative to that measure. We dominate the latter
in absolute value by a kernel admitting a Schur test.

## 1. Boundary values

Write $`g=1/r`$, $`b=1-g`$, $`c=\cos(\pi b)`$, $`j=\sin(\pi b)`$.
Thus $`0<b<1/2`$. Set $`z=u^r`$, $`w=v^r`$, $`t=X^r`$ and put
```math
 H(z)=\frac{z-1}{z^g-1},\qquad
 J(z,w)=\frac{(t^b-w^b)H(z)+(z^b-t^b)H(w)}{z^b-w^b}-H(t).
```
Here and below powers are principal, with the removable values
understood. Then $`J=K_{r-1}`$, because $`F_r(u)=u^{r-1}+F_{r-1}(u)`$
and interpolation in $`u^{r-1}`$ reproduces the first summand.

For positive $s$ let $`h_s=H(-s+i0)`$ and $`\lambda_s=\mathrm{Im}\,h_s`$.
Use the functions
```math
 R_z(s)=\frac{z-t}{z+s},\qquad
 f_z(\log s)=R_z(s)\sqrt{\frac{s\lambda_s}{\pi(s+t)}} .
```
By the single-variable integral in the [first lemma](kernels.md),
```math
 K_r(u,v;X)=\int_{\mathbb R} f_z(x) f_w(x)\,dx.             \tag{2}
```
In particular each $f_z$ is square integrable.

For $`s,h>0`$ take the double boundary difference
```math
 N(s,h)=\tfrac12\,\mathrm{Re}\big[
 J(-s+i0,-h-i0)-J(-s+i0,-h+i0)\big].
```
For $`x=\log s,\ y=\log h`$ put
```math
 M(x,y)=\frac{t^{g/2}}{\pi}
 \sqrt{\frac{s h}{(s+t)(h+t)\lambda_s\lambda_h}}\ N(s,h).
```
The corresponding identity is
```math
 \sqrt{X}\,K_{r-1}(u,v;X)
 =\int_{\mathbb R}\int_{\mathbb R} f_z(x) M(x,y) f_w(y)\,dy\,dx .
 \tag{3}
```

Indeed apply Cauchy's formula successively in the two slit planes to
$`J(z,w)/((z-t)(w-t))`$. For a fixed second argument this function
is bounded at zero and $`O(1/z)`$ at infinity. The numerator vanishes
at $t$, and the only possible coincidence in the divided difference
is $`z=w`$, removable by differentiation. These same statements
apply with the arguments exchanged, even with the fixed argument a
one-sided boundary value away from zero. At a coincidence on the same
bank the branches extend locally, and the powers on opposite banks
are different. Circular ends of the keyhole contours therefore
give zero in the limit. Each variable contributes the lower
boundary value minus the upper one divided by $`2\pi i`$, integrated
against $`ds/(s+z)`$ or $`dh/(h+w)`$. Conjugation gives
$`N(s,h)/\pi^2`$ for the double difference of the numerator.
The two remaining denominator factors give $`(s+t)(h+t)`$.
This proves (3) as an iterated integral after rescaling. Absolute
convergence follows below.

## 2. The majorant

Put $`\tau=\log t`$ and write
```math
\begin{aligned}
 w_0(x)&=\cosh(bx)-c,\qquad
 W_x=\frac{w_0(x)+w_0(x-\tau)}2,
 \\ D_x&=\cosh(x-\tau/2)+\cosh(\tau/2)
 =2\cosh(x/2)\cosh((x-\tau)/2),\qquad
 l(x)=\sqrt{W_x/D_x},
 \\ k(d)&=\frac{j}{2\pi}
 \frac{\sinh d\,\coth(bd)}{\sinh^2(bd)+j^2},\qquad
 V(x,y)=l(x)k((x-y)/2)l(y).
\end{aligned}
```
The value at $`d=0`$ is continuous. The
[pointwise calculation](majorant.md) proves $`|M(x,y)|\le V(x,y)`$.
We next prove that the nonnegative symmetric kernel $V$ has
operator norm at most one on $`L^2(\mathbb R)`$.

## 3. A scalar integral

For $`a(x)=\cosh(x/2)`$ we have
```math
 \int_{\mathbb R} k((x-y)/2)\frac{dy}{a(y)}
 =\frac{2a(x)}{w_0(x)}.                                  \tag{4}
```
To verify this, divide by $`2a(x)`$ and write $`f(x)=\tanh(x/2)`$.
With $`u=x-y`$ the left hand side becomes
```math
 \frac{j}{4\pi}\int_{\mathbb R}
 \frac{\coth(bu/2)}{\sinh^2(bu/2)+j^2}
 \big(f(x)-f(x-u)\big)\,du.
```
Set $`L(u)=\log((\cosh(bu)-\cos(2\pi b))/(\cosh(bu)-1))`$.
The quotient of hyperbolic functions in this integral is
$`-L'(u)/(bj^2)`$. Thus the integral with its prefactor is
$`(L*f')(x)/(4\pi b j)`$ by integration by parts. The boundary
term at zero vanishes since the logarithm is multiplied by a
difference of order $`O(u)`$.

Use the Fourier transform with kernel $`e^{-i\xi u}`$. For
$`0<\theta<\pi`$,
```math
 \int_{\mathbb R}
 e^{-i\xi u}\frac{\sin\theta}{\cosh u-\cos\theta}\,du
 =2\pi\frac{\sinh((\pi-\theta)\xi)}{\sinh(\pi\xi)}.
```
This follows by shifting the line up by $`2\pi i`$, picking up
the poles at $`i\theta`$ and $`i(2\pi-\theta)`$, and by continuity at
zero frequency. Dividing by $`\sin\theta`$ and taking $`\theta\to\pi`$
gives the transform of $`f'=1/(1+\cosh u)`$ as
$`2\pi\xi/\sinh(\pi\xi)`$. To transform $L$, scale by $b$
and integrate the displayed formula in $`\theta`$ from zero to
$`2\pi b`$. The positive untransformed integrand has finite double
integral by the zero-frequency formula. This gives
```math
 \widehat L(\xi)=\frac{4\pi}{\xi}
 \frac{\sinh(\pi g\xi/b)\sinh(\pi\xi)}{\sinh(\pi\xi/b)}.
```
Consequently the transform of the convolution with its prefactor
equals that of $`1/w_0`$ by the same formula at $`\theta=\pi b`$.
All functions transformed are integrable and the resulting
identity is continuous. This proves (4).

## 4. Schur test

Use the positive weight
$`h(x)=(1/a(x)+1/a(x-\tau))/l(x)`$. Applying (4) and its translate
gives $`Vh\le h`$ exactly when
```math
 W_x\left(\frac{a(x)}{w_0(x)}+
          \frac{a(x-\tau)}{w_0(x-\tau)}\right)
 \le a(x)+a(x-\tau).
```
This holds since $`a/w_0`$ and $`w_0`$ are even and nondecreasing
on the positive half-line. For the ratio, expand both in $`x^2`$.
The ratios of coefficients are $`1/(1-c)`$ followed by
$`(2b)^{-2n}`$ for $`n\ge1`$. These are nondecreasing since
$`1-\cos(\pi b)\ge4b^2`$ by concavity of sine on
$`[0,\pi/4]`$. Pairing indices in the numerator of the derivative
proves monotonicity of the ratio of the series.

The symmetric Schur test now bounds the integral of
$`|f(x)| V(x,y)|g_1(y)|`$ by $`\|f\|_2\|g_1\|_2`$.
Indeed apply Cauchy–Schwarz inserting
$`\sqrt{h(y)/h(x)}`$ and its reciprocal. This also proves the
absolute convergence needed in (3). For any finite linear
combination of the functions $f_z$, the absolute value of the
quadratic form of $M$ is bounded by the squared norm. Equations
(2) and (3) give both signs of (1), including repeated nodes.
