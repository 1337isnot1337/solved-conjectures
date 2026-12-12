# Tail estimates when the scaled width is at least four

Use [the tail notation](TAILS.md). Thus $`W=Lt\ge4`$ and $`t\le\min((d-1)/80,1/7)`$. Put $`l=L-1,\ b_0=d-1,\ w=lt,\ z=b_0 t`$. In particular $`w\ge27/7`$ and $`z\ge80t^2`$. We shall use

```math
 B=\sum_b e^{-tb}=\frac{(1-e^{-w})(1-e^{-z})}{(e^t-1)^2}\gt33,\qquad
 tB\gt0.78 .
```

For the first bound replace $`w,z`$ by $`27/7,80t^2`$. Evaluate at $`t=1/7`$ since $`(1-e^{-80t^2})/t^2`$ and $`t/(e^t-1)`$ decrease. For the second use $`z\ge t`$ to get $`tB\ge(1-e^{-27/7})e^{-t} t/(e^t-1)`$. When $`b_0\ge2`$ we gain a factor $`1+e^{-t}`$ in this last bound, giving $`tB\gt1.45`$.

## Lower bound for the variance

We claim $`D_2/B\gt2.8`$. This ratio is the mean of the increasing function $`F(x)=(x/(1-e^{-x}))^2`$ at $`x=t(i+j)`$ with weights proportional to $`e^{-t(i+j)}`$, for $`1\le i\le b_0,\ 1\le j\le l`$. Dropping $`i`$ inside the function decreases the mean. The law of $`tj`$ is obtained by rounding an exponential random variable of rate one conditioned to $`[0,w]`$ upwards to the next multiple of $`t`$. Removing the rounding and lowering the truncation point to $`a=27/7`$ gives

```math
 D_2/B\ge\frac{\int_0^a f_2(x)\,dx}{1-e^{-a}}
 \ge\frac{\pi^2/3-H(a)}{1-e^{-a}}\gt2.8,
```

using (T1). Since $`U-t=W+z\ge4`$, (T1) gives $`A_2/B\le H(4)/(tB)\lt0.64`$. Thus

```math
 E\gt2.16B,\qquad D_2/E\lt1.31.
```

If $`b_0\ge2`$ use $`H(4)/1.45\lt0.35`$ to obtain $`E\gt2.45 B\gt79`$. Otherwise $`t\le1/80`$ gives $`B\gt62`$, again enough.

## Upper bounds for the moments

Write

```math
 S_j=\sum_{a\ge1}(a-1)f_j(at).
```

For the sums over $`b=i+j`$, removing the upper bounds on both indices gives multiplicity $`a-1`$ at $`a\ge2`$. The fraction retained in the finite rectangle is nonincreasing with $`a`$: the multiplicity is successively $`a-1`$, $`b_0`$, $`l+b_0+1-a`$ and zero. Consequently a mean of an increasing function with positive weights can only increase on passing to the unrestricted sums. This follows by pairing terms in the cross-multiplied inequality.

Apply this to $`f_2(x)e^x`$, $`f_3(x)/f_2(x)=x\coth(x/2)`$ and $`f_4(x)/f_2(x)=x^2+6 f_2(x)`$. For the last function, $`f_2(\sqrt y)`$ is convex with derivative $`-1/12`$ at zero, by its product as in the [short-row estimate](SHORT-ROWS.md). We get

```math
 D_2/B\le (e^t-1)^2 S_2,\qquad
 D_3/D_2\le S_3/S_2,\qquad D_4/D_2\le S_4/S_2 .
```

The required integral bounds are

```math
 \begin{aligned}
 6\zeta(3)-\tfrac32 t\pi^2/3 &\le t^2 S_2\le6\zeta(3),
 \\ t^2 S_3&\le24\zeta(3),
 \\ t^2 S_4&\le120\zeta(3)+48t\zeta(4)+6t^2\zeta(3).
 \end{aligned}
```

For the lower bound integrate the inequality

```math
 t^2\sum_{1\le j\le x/t}(j-1)\ge x^2/2-3tx/2
```

against $`-f_2'(x)\,dx`$ and integrate by parts. For the upper bounds use the intervals $`[(j-1)t,jt]`$. On each such interval $`(j-1)t\le x`$ and $`f_2(jt),f_3(jt)`$ are bounded by their values at $`x`$. For $`f_4(jt)`$ use $`f_2(x)((x+t)^2+6f_2(x))`$. The resulting integrals use $`\int_0^\infty x f_j(x)\,dx=(j+1)!\zeta(3)`$ and $`\int_0^\infty x^2 f_2(x)\,dx=24\zeta(4)`$ by the defining series.

Using $`1.202\lt\zeta(3)\lt1.203`$ and $`\zeta(4)=\pi^4/90`$ gives

```math
 E\le D_2\le9B,\quad D_3/D_2\lt4.45,\quad D_4/D_2\lt23.5 .
```

The bounds on $`\zeta(3)`$ also follow by summing the first hundred terms and using the integral tail. Thus $`D_4/(24E)\le1.3,\ D_3/(6E)\le0.98`$. Also $`A_4/(24E)\le73/(24tE)\lt2`$. This proves the long-row entries in the [derivative table](TAILS.md).

## Remaining frequencies

Take $`0\lt\theta\le\pi`$ and $`x=\theta/t\ge1/2`$. Let $`T_j`$ be the normalized geometric sum in [the short-row proof](SHORT-ROWS.md). As in (S2), retaining only the first denominator harmonic, and using (T2),

```math
 \frac{-\log|\phi|}{B}
 \ge1-\Re(T_l T_{b_0})-0.048 .
```

Indeed $`(2+0.468e^{-8}) e^{-4}/0.78\lt0.048`$. By geometric summation we may replace $`T_l`$ on the right by

```math
 T_\infty=\frac{(1-e^{-t})e^{\mathrm i\theta}}{1-e^{-t+\mathrm i\theta}}
```

at an additional cost at most $`2/(e^w-1)\lt0.044`$, since $`|T_{b_0}|\le1`$.

First let $`1/2\le x\le3`$. Then $`\Im T_j\ge0`$ for every positive integer $`j`$. For $`j\theta\le\pi`$ this follows termwise. Otherwise use

```math
 T_j=T_\infty\frac{1-e^{-jt+\mathrm i j\theta}}{1-e^{-jt}},\qquad
 e^{-jt}\frac{|T_\infty|}{\Im T_\infty}
 \le e^{-\pi/x}\frac{t+\theta}{\sin\theta}
 \le1.04 e^{-\pi/x}(1+1/x)\lt1.
```

Here $`\theta\le3/7`$ and $`|1-e^{-t+\mathrm i\theta}|\le t+\theta`$. Also $`\Re T_\infty\ge0`$ since $`\cos\theta\ge1-9t^2/2\ge e^{-t}`$ for $`t\le1/7`$. Consequently $`\Re(T_\infty T_{b_0})\le\Re T_\infty`$. Direct calculation gives

```math
 1-\Re T_\infty
 =\frac{1+e^t}{2}
 \frac{\sin^2(\theta/2)}{\sinh^2(t/2)+\sin^2(\theta/2)}
 \ge\frac{0.98x^2}{1+0.98x^2},
```

since $`\sin(\theta/2)/(\theta/2)\ge1-\theta^2/24`$ and $`\sinh(t/2)/(t/2)\le1.001`$. Thus the absolute contribution in (R2) of $`a\le|\theta|/t\le b`$ is at most

```math
 0.8\cdot3\sqrt B\,(b-a)(1+1.01 b)
 \exp\left(-B\left(\frac{0.98 a^2}{1+0.98a^2}-0.092\right)\right).
```

For the intervals with successive endpoints $`0.5,0.6,0.75,1,3`$ these bounds are less than $`0.070,0.014,0.0012,0.0002`$ respectively, by substitution at $`B=33`$ and monotonicity.

Finally for $`x\ge3`$,

```math
 |T_\infty|=\left(1+\frac{\sin^2(\theta/2)}{\sinh^2(t/2)}\right)^{-1/2}\le0.321,
```

using $`\sin(\theta/2)\ge\sin(3t/2)`$. This gives $`-\log|\phi|\ge0.58 B`$. By $`|M|\le4/t`$, $`E\le9B`$ and $`1/t\le B/0.78`$ the remaining contribution in absolute value is at most

```math
 12\sqrt{2\pi B}\,(B/0.78)^2 e^{-0.58 B}\lt0.002.
```

Together these estimates cost less than $`0.1`$, completing the long-row case.
