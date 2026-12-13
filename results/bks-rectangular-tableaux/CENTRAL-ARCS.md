# Positive first differences near the middle

Use [the rectangle setup](RECTANGLES.md), $`n=dL\ge1024`$, $`s=nt\le8`$. Set $`X=7/2`$. We show that the contribution of $`|n\theta|\le X`$ to (R2) exceeds $`0.64`$ and that the absolute contribution from the rest is smaller than $`0.3`$. Every terminating decimal used in an inequality is exact.

## Variances

Write

```math
 f(x)=\frac{x^2}{4\sinh^2(x/2)},\qquad f(0)=1.
```

Logarithmically differentiating the full quotient (R1) twice gives

```math
 V(t)=t^{-2}\left(\sum_h f(th)-\sum_{j=1}^n f(tj)\right),
 \qquad V(0)=\frac{n^3}{36}(1-d^{-2})(1-L^{-2}).
 \tag{C1}
```

For zero use $`f(x)=1-x^2/12+O(x^4)`$ and sum the squares of the hooks. The variance decreases as $`t`$ increases. In fact the negative derivative is the same difference of sums with prefactor $`t^{-3}`$ and function $`2f-xf'=x^3\cosh(x/2)/(4\sinh^3(x/2))`$. This function decreases since, with $`y=x/2`$,

```math
 3y\cosh^2 y-y\sinh^2 y-3\sinh y\cosh y
 =2y+y\cosh(2y)-\tfrac32\sinh(2y)\gt0
```

by the power series for $`y\gt0`$. Pair the hook $`h=i+j-1`$ with the integer $`p=(j-1)d+i\ge h`$.

For integer $`1\le a\le8`$ and $`a-1\le s\le a`$ bound $`V(t)`$ below by $`V(a/n)`$. Let $`d_*=2,\ b_*=2/1024`$ for two rows, and $`d_*=3,\ b_*=1/32`$ otherwise. For $`(p-1)/n\le y\le p/n`$,

```math
 \frac hn\le\frac{y}{d_*}+b_* .
```

Indeed $`h=p/d+i(1-1/d)`$, and $`d\le\sqrt n`$. Since $`f`$ decreases, (C1) gives $`V(t)\ge n^3v`$ with

```math
 v=\frac1{a^2 N}\sum_{\ell=0}^{N-1}
 \left[
 f\left(a\left(\frac{\ell+1}{N d_*}+b_*\right)\right)
 - f\left(\frac{a\ell}N\right)
 \right],\qquad N=1024 .
```

This is lower and upper rectangle integration on $`[0,1]`$ for the two terms respectively.

## A bound from the zeros

The zeros of $`F(e^{-z})`$ are at $`z=\mathrm i\alpha`$ with real $`|\alpha|\ge2\pi/n`$, including all periodic translates with multiplicities. This follows from (R1), positivity at one and $`F(0)=1`$. Put

```math
 U=\sum_\alpha\frac{1}{t^2+\alpha^2},
 \qquad R=\frac{\sqrt{s^2+4\pi^2}}{n}.
```

For $`H(z)=\log F(e^{-z})+Dz/2`$ the product over roots expresses $`H'`$ as a sum of $`\frac12\coth((z-\mathrm i\alpha)/2)`$ over one period of roots. By the classical partial fraction expansion of the cotangent,

```math
 H'(t)=tU,\qquad
 \frac{H^{(j)}(t)}{j!}
 =\frac{(-1)^{j-1}}{j}\sum_\alpha(t-\mathrm i\alpha)^{-j}
 \quad(j\ge2).
```

For the first equality take real parts, which converge absolutely. In particular $`U\le V(0)`$ by the limit at zero and termwise comparison. Also $`U\le D/(2t)`$. Thus $`U\le n^3u`$, where $`u_0=1/48`$ for two rows and $`1/36`$ otherwise, and

```math
 u=\min\left(u_0,\frac{b}{a-1}\right),\qquad
 b=\begin{cases}1/8& d=2,\\1/4& d\ge3,\end{cases}
```

omitting the second bound if $`a=1`$. Here the letter $`b`$ is only a numerical bound for $`D/(2n^2)`$.

Write $`x=\sigma\theta`$ and

```math
 \rho=(a-1)^2+4\pi^2,\quad
 E=1024\,\rho v,\qquad
 P=\frac{u}{4v(1-X^2/\rho)},\quad Q=\frac43 P,\quad
 C=1-\frac{2P X^2}{\rho}.
```

On $`|n\theta|\le X`$ use the branch of $`\log\phi`$ vanishing at zero. With $`J=\Im\log\phi`$ we have

```math
 \left|\Re\log\phi+x^2/2\right|\le
 P\frac{x^4}{\sigma^2 R^2},\qquad
 |J|\le Q\frac{|x|^3}{\sigma R}\min(1,3t/R).
 \tag{C2}
```

Indeed centering cancels the first derivative and the second gives the variance term. Each log coefficient of order $`j\ge3`$ has absolute value at most $`U/(jR^{j-2})`$. For odd $`j`$ use also $`U t/R^{j-1}`$. This follows by pairing opposite roots, since $`|\Re(t-\mathrm i\alpha)^{-j}|\le jt |t-\mathrm i\alpha|^{-j-1}`$ by the multiple-angle sine inequality. Sum even terms from four and odd terms from three separately as geometric series using $`\theta^2/R^2\le X^2/\rho`$. This gives (C2). In particular

```math
 |\phi|\le e^{-C x^2/2},\qquad \sigma^2 R^2\ge E .
```

## Numerical bounds and integration

The routine `center` in [the interval checker](check_center.py) evaluates the following 16 cases, with $`d_*=2,3`$ and $`a=1,\ldots,8`$. It verifies

```math
 v\gt0.0045,\quad C\gt0.63,\quad
 CvX^2/2\gt0.018,\qquad
 \frac{3P+(15/2)Q^2 C^{-7/2}+9.03\,Q C^{-5/2}}{E}\lt0.34 .
 \tag{C3}
```

When $`a\le2`$ it verifies also $`CvX^2/2\gt2u_0+0.033`$. The modulus bounds include the case of zero tilt by continuity.

On this arc $`\Re(M\phi)`$ is bounded below by

```math
 |\phi|\left(1-\theta^2/8-J^2/2
     -\tfrac12\coth(t/2)|\theta J|\right).
```

Use $`\cos A\cos B=(\cos(A+B)+\cos(A-B))/2`$ and $`|\sin A|\le|A|`$. For the positive term use $`|\phi|\ge e^{-x^2/2}(1-Px^4/E)`$. For the losses use $`|\phi|\le e^{-Cx^2/2}`$. By (C2) the last term in parentheses in absolute value is at most $`3.01 Qx^4/E`$ because $`(t/2)\coth(t/2)\le1+t^2/12`$ and $`t\le8/1024`$. After integration the loss from the terms involving $`P,Q`$ is at most the last quantity in (C3), using the fourth and sixth standard Gaussian moments 3 and 15. The term $`\theta^2/8`$ costs at most $`1/(8VC^{3/2})\lt0.001`$. The omitted standard Gaussian tail has mass below $`0.001`$ since $`X\sigma/n\ge X\sqrt{1024v}\gt7`$. Thus this part of (R2) exceeds $`0.64`$.

## Remaining angles

For $`2\le s\le8`$, [the outer estimates](OUTER-ARCS.md) give $`|\phi|\le e^{-0.018 n}`$ there. Since $`|M|\le 4/t`$, their absolute contribution is at most

```math
 \frac{n^{3/2}}{6\sqrt{2\pi}}\,2\pi\,(2n)e^{-0.018 n}\lt0.3
```

by evaluation at $`n=1024`$ and monotonicity.

For $`0\lt s\lt2`$ move the remaining arcs up to height $`2/n-t`$, so the new tilt is $`2/n`$. The integrand in (R2) is entire and periodic, and the two sides at $`\pm\pi`$ cancel. At height $`y`$ the modulus of $`\phi(\theta+\mathrm i y)`$ is the normalized modulus for tilt $`t+y`$ multiplied by

```math
 e^{y(k-1/2)} F(e^{-t-y})/F(r) \le e^{2u_0 n}.
```

The log of this factor starts at zero with zero slope and second derivative at most $`u_0 n^3`$. On the connectors use $`CvX^2/2\gt2u_0+0.033`$ from (C3) at the intermediate tilt. On the displaced arcs use the strengthened bound at $`s=2`$ from [the same outer estimates](OUTER-ARCS.md). Thus $`|\phi(\theta+\mathrm i y)|\le e^{-0.033 n}`$ on the entire new contour outside the small arc.

We have $`|M(\theta+\mathrm i y)|\le4/t`$ there as well by the elementary complex sine and cosine bounds. Since the tilted mean has dropped by at least $`1/2`$ from the center and $`V(t)\le n^3/36`$, we have $`t\ge18/n^3`$. The absolute contribution is at most

```math
 \frac{n^{3/2}}{6\sqrt{2\pi}}\,(2\pi+4/n)\,(4n^3/18)e^{-0.033 n}\lt0.01 .
```

Again the bound decreases from $`n=1024`$. This proves positivity throughout the central range.
