# Bounds off the central arc

Use [the rectangle setup](RECTANGLES.md). Let $`2\le s=nt\le8`$, $`X=7/2`$, $`x=n\theta`$, and $`X\le x\le\pi n`$. Define

```math
 R_j=\tfrac12\log\left(1+\frac{\sin^2(j\theta/2)}{\sinh^2(jt/2)}\right),
 \qquad
 B=-\frac1n\log|\phi(\theta)|
 =\frac1n\left(\sum_h R_h-\sum_{j=1}^n R_j\right)
 =\frac1n\left(\sum_b R_b-\sum_a R_a\right).
```

We show $`B\ge0.018`$, strengthened to $`B\ge2u_0+0.033`$ at $`s=2`$. Here $`u_0=1/48`$ for two rows and $`1/36`$ otherwise. Symmetry supplies the same estimate for negative angles.

## When $`(L+d)\theta\le\pi`$

First let $`x\le2\pi`$. Pair each hook $`h`$ with a dominating $`j`$ as in [the central estimate](CENTRAL-ARCS.md). Each $`R_h-R_j`$ is nondecreasing in $`x`$ on this range. In fact, differentiating $`R_j`$ in $`x`$ gives

```math
 \frac1{2x}\frac{u\sin u}{\cosh(su/x)-\cos u},\qquad u=xj/n.
```

For fixed $`s,x`$ the fraction decreases on $`[0,\pi]`$, since it equals $`u\cot(u/2)`$ divided by $`1+(\sinh(su/(2x))/\sin(u/2))^2`$. It is nonpositive on $`[\pi,2\pi]`$, while $`xh/n\le\pi`$. Thus the endpoint bounds at $`X`$ in (C3) apply throughout.

Let now $`x\gt2\pi`$, and set $`y=x/s`$. We use the estimate

```math
 \frac1n\sum_{j\ge1}R_j\le\frac{\pi^2}{6s}\frac{y^2}{1+y^2}.
 \tag{O1}
```

To see this expand $`R_j=\sum_{\ell\ge1}e^{-tj\ell}(1-\cos(j\ell\theta))/\ell`$. With $`w=t\ell/2`$ and $`u=\theta\ell/2`$ the sum over $`j`$ before division by $`\ell`$ is

```math
 \tfrac12\coth w\,\frac{\sin^2 u}{\sinh^2 w+\sin^2 u}
 \le \frac1{2w}\frac{u^2}{w^2+u^2}.
```

Indeed $`\csc^2 u\ge 1/u^2+1/3`$ by the paired partial fractions on $`(0,\pi)`$ and trivially for $`u\ge\pi`$ away from poles. Also $`\sinh^2 w\ge w^2(1+w^2/3)`$ by the series and $`w\coth w\le1+w^2/3`$ by partial fractions. Combining gives $`1+\sinh^2 w/\sin^2 u\ge w\coth w(1+w^2/u^2)`$. Zeros of the sine are immediate. Summing gives (O1).

For hooks, $`h\theta\le\pi`$ gives

```math
 R_h\ge\tfrac12\log(1+y^2)-0.046\,x^2h^2/n^2 .
```

In fact $`\log(\sin z/z)\ge (4/\pi^2)\log(2/\pi)\,z^2`$ for $`0\le z\le\pi/2`$ since $`\log(\sin z/z)/z^2`$ decreases by the sine product. Also $`\log(\sinh z/z)\le z^2/6`$ for $`z\ge0`$ by the hyperbolic sine product. Apply the tangent inequality for the convex function $`w\mapsto\tfrac12\log(1+y^2 e^{2w})`$ at zero to the difference of these log ratios at $`h\theta/2,ht/2`$. The slope $`y^2/(1+y^2)`$ converts the resulting bound into the displayed estimate.

The average of $`h^2/n^2`$ is at most $`(L+d)^2/(3n^2)`$ by summing squares. The resulting loss is at most $`0.046\pi^2/3`$. Thus before that loss, (O1) gives the following lower bound since $`s\ge\max(2,2\pi/y)`$:

```math
 g(y)=\tfrac12\log(1+y^2)
 -\min(\pi^2/12,\pi y/12)\frac{y^2}{1+y^2},
 \qquad y\gt\pi/4 .
```

This is increasing. Up to $`\pi`$ use $`\pi y(3+y^2)/(12(1+y^2))\lt1`$, verified at $`\pi`$ since the expression is increasing. Above $`\pi`$ the derivative is positive directly. For $`y\ge7/8`$ use $`g(7/8)\gt0.184`$. At $`s=2`$ we have $`y\gt\pi`$ and $`g(\pi)\gt0.44`$. If $`y\lt7/8`$ then $`x\lt7`$ and $`d\ge3`$ since $`x\gt2\pi`$. Thus $`(L+d)/n\le1/3+3/1024`$, so the average of $`h^2/n^2`$ is at most $`0.038`$. Now $`g(\pi/4)\gt0.161`$ and the loss is at most $`0.046\cdot49\cdot0.038`$. These bounds suffice.

## At least fifteen rows and $`(L+d)\theta\ge\pi`$

Set $`w=L\theta/2,\ u=d\theta/2`$. The average cosine over all hooks is

```math
 \frac1n\sum_h\cos(h\theta)=
 \frac{\sin w}{L\sin(\theta/2)}
 \frac{\sin u}{d\sin(\theta/2)}
 \cos(w+u)\le0.266.
```

For $`w\ge\pi`$ and $`\theta\le1`$ use $`|\sin w|/w\le1/(1+\pi)`$ by $`|\sin w|\le\min(1,w-\pi)`$, together with $`\sin(\theta/2)/(\theta/2)\ge23/24`$. For $`\theta\ge1`$ use $`L\ge32`$. If $`w\le\pi`$, the product is nonpositive unless $`w+u\ge3\pi/2`$. Then $`w\ge3\pi/4`$, $`u\ge\pi/2`$ and $`\theta/2\le\pi/32`$. The two sinc factors are bounded by their values at $`3\pi/4,\pi/2`$ respectively, divided in each case by $`\sin(\pi/32)/(\pi/32)`$.

By the chord inequality for the concave logarithm,

```math
 R_h\ge\sin^2(h\theta/2)\log\coth(th/2).
```

Use $`h/n\le1/15+15/1024`$ and (O1). We obtain

```math
 B\ge0.367\log\coth\left(\frac{s}{2}(1/15+15/1024)\right)-\frac{\pi^2}{6s}.
```

This exceeds $`0.02`$, and $`0.09`$ at $`s=2`$, by the 120 interval checks below.

## Two through fourteen rows and $`(L+d)\theta\ge\pi`$

Here use the canceled quotient. Write $`y=L\theta,\ c=d/1024\ge1/L`$ and let

```math
 G(v)=\int_v^\infty\log\coth(u/2)\,du
 =\mathop{\mathrm{Li}}_2(e^{-v})-\mathop{\mathrm{Li}}_2(-e^{-v}).
```

The identity follows by the logarithm series. Decreasing rectangle integration gives

```math
 \frac1n\sum_a R_a
 \le\frac{G(s/d)-G(s)}{s}.
```

For $`\ell\ge1`$ put $`w=\ell(s/d-\mathrm i y)`$ and

```math
 Z_\ell(y)=\frac1d\sum_{i=1}^{d-1} e^{-wi/L}
     \left(\frac1L\sum_{j=1}^{L-1}e^{-wj/L}\right).
```

By the expansion used in (O1), the denominator contributes $`\sum_{\ell\ge1}(Z_\ell(0)-\Re Z_\ell(y))/\ell`$, all terms nonnegative. We use just two of them.

### Details of the interval certificate

The routine `outer` in [the checker](check_center.py) takes $`[s_0,s_1]`$ in steps of $`1/20`$ from 2 to 8. It uses the following outward bounds.

* Use $`s_0`$ for the numerator bound since $`(G(s/d)-G(s))/s=\int_{1/d}^1\log\coth(su/2)\,du`$. For the fifteen-row estimate use $`s_1`$ in the log and $`s_0`$ in the subtracted term.
* For the positive terms $`Z_\ell(0)`$, with $`a=\ell s_1/d`$, use the lower bound
```math
 \frac{d-1}{d} e^{-a d c/2}\left(\frac{1-e^{-a}}{a}-c\right)
```
  by Jensen on the first sum and lower bounding the second by its integral minus $`1/L`$.
* For $`y\ge14`$ and $`\theta\le4\pi/5`$, use $`\ell=1,2`$. The geometric sum gives
```math
 |Z_\ell(y)|\le \frac{d-1}{d}
 \frac{1+\exp(-(\ell s_0/d)(1-c))}{0.99\cdot14\ell}.
```
  Indeed $`2L\sin(\ell\theta/2)\ge0.99\cdot14\ell`$ by considering both endpoints in $`[14/L,4\pi/5]`$, since $`L\ge74`$. The geometric denominator uses $`|e^{w/L}-1|\ge2\sin(\ell\theta/2)`$.
* For $`\theta\ge4\pi/5`$ take $`\ell=1,3`$. Use $`|Z_\ell(y)|\le(d-1)/(1024\,|\sin(\ell\theta/2)|)`$ and lower bounds $`0.95,0.58`$ on the two absolute sines.
* For $`y\le14`$ use $`\ell=1,2`$. We have $`y\ge\pi/(1+d^2/1024)\gt2.6`$. Cover $`[2.6,14]`$ in steps of $`1/20`$, skipping boxes with $`y(1+d^2/1024)\lt\pi`$ throughout. On each remaining box enclose
```math
 \Re\left(e^{-wu}\frac{1-e^{-w}}{w}\right)
 \qquad(0\le u\le(d-1)c).
```
  Add $`c+|wc|^2/12`$ to the upper bound, then multiply by $`(d-1)/d`$ to bound $`\Re Z_\ell(y)`$. In fact the expression replaces the inner sum by the integral. The composite trapezoidal error is at most $`|w|^2/(12L^2)`$ by the second derivative bound, and the two half endpoints together cost at most $`1/L`$.

Subtracting the two oscillatory terms with their $`1/\ell`$ weights and the numerator bound, the program verifies a lower bound strictly above $`0.02`$ on each box and above $`0.09`$ throughout the first tilt interval. This finishes the estimates used in [the central argument](CENTRAL-ARCS.md).
