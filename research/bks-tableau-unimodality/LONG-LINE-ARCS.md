# The integral when a row contains at least four fifths of the cells

We prove the middle tilt case in [the long-line theorem](LONG-LINE.md). Here $`L\ge4m`$, $`m\ge27`$, $`s=nt\ge5`$, $`y=mt\le\max(2,(\log m)/2)`$. We use (L1) from that theorem. Write

```math
 z=\theta/t,\quad Y=m\theta=yz,\quad
 K(z)=\tfrac12\log(1+z^2),\quad B(u)=\log\coth(u/2),\quad
 g(u)=\frac{u^2}{4\sinh^2(u/2)} .
```

For $`0\le\theta\le\pi`$ set

```math
 R_j=\tfrac12\log\left(1+z^2g(jt)
            \mathop{\mathrm{sinc}}^2(j\theta/2)\right),\qquad
 \Gamma=\sum_{h\in\nu}R_h-\sum_i R_{a_i} .
```

Here $`\mathop{\mathrm{sinc}}(u)=\sin(u)/u`$ with value one at zero. The centered characteristic function $`\phi_t`$ has modulus $`e^{-\Gamma}`$. Each $`R_j`$ is at most $`B(jt)`$ and at most $`z^2g(jt)/2`$. We also have

```math
 \sum_{h\in\nu}R_h\ge\sum_{j=1}^m R_j ,
 \tag{L3}
```

by nonnegativity of the coefficients of $`F_\nu`$, using its hook formula at the actual tilt. Put $`Q=\sum_{h\in\nu}g(ht)\le m`$.

## A common central calculation

Use $`W=m`$ for $`y\le2`$, and $`W=Q`$ otherwise. We verify below that

```math
 W\ge27,\qquad m/W^{3/2}\le0.235,\qquad t\le2/27.
 \tag{L4}
```

Scale the [half-step integral (R2)](RECTANGLES.md) by a positive constant, using $`w=\sqrt W z`$. The quantity whose positivity suffices is

```math
 \sqrt{2/\pi}\int_0^{\pi\sqrt W/t}\Re(M\phi_t)\,dw,
 \quad M=\cos(\theta/2)-\mathrm i\coth(t/2)\sin(\theta/2),\qquad
 |M|\le\sqrt{1+z^2}.
```

Writing $`J=\Im\log\phi_t`$ continuously from zero, we have

```math
 |J|\le m z^3/3,\qquad \Gamma\le w^2/2 .
 \tag{L5}
```

For the first bound consider the magnitude of the centered phase from a single reciprocal factor, with $`u=jt`$. It is the nonnegative sum

```math
 \sum_{\ell\ge1}\frac{e^{-u\ell}}{\ell}
 (zu\ell-\sin(zu\ell))
 \le\frac{z^3}{3}\frac{(u/2)^3\cosh(u/2)}{\sinh^3(u/2)}
 \le z^3/3.
```

The first inequality uses $`x-\sin x\le x^3/6`$ for $`x\ge0`$ followed by geometric summation. For the second, $`3\log(\sinh v/v)-\log\cosh v`$ is nondecreasing from zero. Its derivative has the sign of $`v(3+2\sinh^2 v)-3\sinh v\cosh v`$, whose derivative is $`4\sinh v(v\cosh v-\sinh v)\ge0`$. The two sets of $`m`$ factors in (L1) have opposite signs of phase, so their difference gives (L5) without an extra factor of two. The modulus estimate follows from $`Q\le W`$.

Through $`w=b=2.3`$, use $`r=0.235`$ and (L4)–(L5). As in [the wider interval](BAND.md),

```math
 e^\Gamma\Re(M\phi_t)\ge
 1-\frac{4w^2}{8\cdot27^3}-\frac{r^2w^6}{18}
 -\frac{1.001 r w^4}{3\sqrt{27}}\gt0 ,
```

since $`(t/2)\coth(t/2)\le1+t^2/12`$. Thus we can use $`e^{-w^2/2}`$ as a lower bound for the modulus here. Subtracting the full Gaussian moments for the three losses and bounding the discarded Gaussian tail gives at least

```math
 1-0.8 e^{-b^2/2}/b-\frac4{8\cdot27^3}
 -\frac{15r^2}{18}-\frac{1.001r}{\sqrt{27}}\gt0.88 .
```

For a remaining range where $`z\le1,\ \Gamma\ge d w^2`$ the absolute loss above $`b`$ costs at most

```math
 0.8\sqrt2\,\frac{e^{-db^2}}{2db}.
 \tag{L6}
```

This is below $`0.43`$ at $`d=0.20`$ and below $`0.56`$ at $`d=0.175`$.

## Summing at larger angles

For future use suppose $`Y\ge A`$ with $`A\le\pi m`$ and put

```math
 r_A(m)=\frac1{2m}+\frac1{2m\sin(A/(2m))}.
```

If $`r_A(m)\le r\lt1`$, then

```math
 \frac1m\sum_{j=1}^m R_j\ge\frac12\int_r^1 B(yv)\,dv .
 \tag{L7}
```

Indeed $`R_j\ge B(jt)\sin^2(j\theta/2)`$ by concavity of the log. The partial sine-square sum divided by $`m`$ through $`\lfloor vm\rfloor`$ is at least $`(v-r)_+/2`$ by the [geometric sum in the previous width estimate](BAND-WIDTHS.md). Sum by parts against $`B(yv)`$, which is decreasing, to obtain (L7). The boundary term at zero vanishes since the partial sum is zero below $`1/m`$. Note that $`r_A(m)`$ decreases with $`m`$ by monotonicity of sinc on the first lobe.

## The case y at most two

Here (L4) follows directly from $`W=m\ge27`$. We use

```math
 \frac1m\sum_i R_{a_i}\le\min(0.05,0.172z^2).
 \tag{L8}
```

Indeed [(V1)](BAND-WIDTHS.md) gives the first bound by $`B(4)+1/81\lt0.05`$. For the second, $`ta_i\ge3`$, $`tL\ge4`$ and $`-g'(u)=g(u)(\coth(u/2)-2/u)\le g(u)`$ by $`e^u\ge1+u`$. Hence the derivative has magnitude at most $`g(3)\lt1/2`$ on this range. Since $`\sum\nu_i=m`$ the average of $`g(ta_i)`$ is at most $`g(4)+t/2\le g(4)+1/27\lt0.344`$.

### Through z equal to one

By (L3) and the tangent estimate in [(T4)](BAND-OUTER.md), the average loss in replacing the first $`m`$ integers' terms by $`K(z)`$ is at most

```math
 0.353\frac{z^2}{1+z^2}
 \left(-z^2\log(\sin 1)+1/6\right)\lt0.061 z^2
 \quad(0\lt z\le1).
```

Here $`Y\le2z`$ and we used the mean of $`(j/m)^2`$, at most $`0.353`$. Also $`-\log(\mathop{\mathrm{sinc}} u)/u^2`$ increases up to one. The last comparison is strongest to check at $`z=1`$ since $`-\log(\sin 1)\gt1/6`$ by the sine product. Thus

```math
 \Gamma/m\ge K(z)-0.061z^2-\min(0.05,0.172z^2)\ge0.20 z^2 .
```

The second inequality follows by concavity in $`z^2`$ on either side of $`0.05/0.172`$, checking the endpoints. This costs below $`0.43`$ by (L6).

### Beyond z equal to one, with Y at most four

Use the three ranges $`Y\le2.5`$, $`2.5\le Y\le3`$ and $`3\le Y\le4`$. The respective lower bounds $`X`$ on $`z`$ and upper bounds $`D`$ on $`Y`$ are $`(1,2.5),(1.25,3),(1.5,4)`$. Arguing as in (V1) and (T4) with the tangent prefactor bounded by one,

```math
 \Gamma/m\ge J+\tfrac12\log(z/X),\quad
 J=K(X)-0.353\left(\log\frac{D/2}{\sin(D/2)}+1/6\right)-0.05 .
```

The log gain uses $`zK'(z)\ge1/2`$. Integrating $`1+z`$ with this exponential bound from $`X`$ to infinity gives

```math
 0.8\sqrt m\,e^{-mJ}
 \left(\frac{X}{m/2-1}+\frac{X^2}{m/2-2}\right).
```

Each bound decreases from $`m=27`$ and the three together cost below $`0.03`$.

### The rest of the angles

For $`0\lt u\le2`$,

```math
 B(u)\ge\log(2/u)+u^2/16.
```

Indeed, for $`v=u/2\le1`$ the partial fractions for coth give $`v\coth v\ge1+v^2/(3(1+1/\pi^2))`$ by comparison with the quadratic term. This dominates $`1+(e^{1/4}-1)v^2\ge e^{v^2/4}`$.

Use successive endpoints $`4,6,10,20,40,\infty`$. On a piece starting at $`A`$ use $`r=r_A(27)\lt0.27`$. By (L3), (L7) and (L8),

```math
 \Gamma/m\ge
 \tfrac12\big((1-r)(1+\log(2/y))+r\log r+(1-r^3)y^2/48\big)-0.05.
```

The right side is at least its value $`J`$ at two plus $`0.28\log(2/y)`$ by differentiation. For an upper endpoint $`D\lt\infty`$ integrate $`1+z`$ from $`A/y`$ to $`D/y`$. In the final piece the full integral of the weight bound $`1+(2/t)\sin(tz/2)`$ from zero to $`\pi/t`$ is $`\pi m/y+4(m/y)^2`$. Because $`0.28m\gt2`$ we can take $`y=2`$ throughout the resulting bounds. Each $`J`$ satisfies $`27J\gt3`$, so take $`m=27`$ as well, even for the terms with $`m^{5/2}`$. The five bounds including the factor $`0.8\sqrt m`$ are below $`0.114,0.060,0.047,0.036,0.070`$ respectively. Their total is below $`0.34`$.

The three losses sum to less than $`0.43+0.03+0.34=0.80`$, completing the case.

## The case y from two to half the log of m

Now $`m\ge e^{2y}`$ and $`U=m/y\ge e^{2y}/y\gt27`$. Use $`W=Q`$ as in (L4). By the sorted hook estimate in [the theorem](LONG-LINE.md) and $`ta_i\ge3y`$,

```math
 Q\ge\lfloor2U\rfloor g(2)\gt1.4U,\qquad
 \sum_i g(ta_i)\le U y g(3y)\lt0.18U.
```

The upper bound follows since $`y g(3y)`$ decreases from $`y=2`$ by logarithmic differentiation. Also

```math
 m/Q^{3/2}\le y^{3/2}e^{-y}/1.4^{3/2}\lt0.235,\qquad
 T=\sqrt Q/y\ge\sqrt{1.4 e^{2y}/y^3}\gt3 .
```

These bounds are weakest at two. This proves (L4) since $`t=1/U`$. In particular $`w=TY`$.

### Through Y equal to two

Here $`z\le1`$. Concavity of the log gives

```math
 \sum_{h\in\nu}R_h\ge Q\mathop{\mathrm{sinc}}^2(Y/2)K(z)
```

since $`h\le m`$. Use $`K(z)\ge K(1)z^2`$ and subtract at most $`0.18U z^2/2`$ from the numerator terms. Thus

```math
 \Gamma/w^2\ge\sin^2(1)K(1)-0.18/(2\cdot1.4)\gt0.175
```

away from zero. By $`T\gt3`$ this range contains the entire positive arc of the common calculation. The remaining loss through $`Y=2`$ costs below $`0.56`$ by (L6).

### From two to four

The same argument uses $`K(z)\ge K(2)z^2/4`$ and $`\sin(Y/2)\ge\sin 1`$. Subtract at most $`mB(3y)`$, where

```math
 \frac{m B(3y)}{T^2}\le\frac{y^3}{1.4}B(3y)\lt0.03 .
```

The maximum is at two since $`B(u)=2\sum_{\ell\ge1,\ \ell\ \mathrm{odd}}e^{-\ell u}/\ell`$. Hence $`\Gamma/T^2\ge K(2)\sin^2(1)-0.03\gt0.53`$. The absolute cost is below

```math
 0.8\sqrt5\cdot2T e^{-0.53 T^2}\lt0.08
```

by $`T\ge\sqrt{1.4\cdot27}/2`$.

### All remaining angles

Use (L7) with $`A=4`$ and $`r=0.27`$, and $`B(u)\ge2e^{-u}`$. Then

```math
 \Gamma\ge U(e^{-0.27 y}-e^{-y}-yB(3y))
 \ge0.74Ue^{-0.27y}.
```

For the latter inequality divide the parentheses by $`e^{-0.27y}`$. The two losses decrease from $`y=2`$, as is seen termwise for the odd exponential series.

The cost bound is thus

```math
 0.8\sqrt{Uy}\,(\pi U+4U^2)\exp(-0.74U e^{-0.27y})\lt0.16 .
```

Indeed $`0.74U e^{-0.27y}\ge0.74e^{1.73y}/y\gt11`$. For fixed $`y`$ the bound decreases with $`U`$. At $`U=e^{2y}/y`$ the prefactor has log derivative at most five, whereas the derivative of $`0.74e^{1.73y}/y`$ exceeds $`11(1.73-1/2)`$. So it suffices to take $`y=2`$.

The three losses are below $`0.56+0.08+0.16=0.80`$, completing the proof.

[Scalar checks](check_long_line.py) · [Long-line theorem](LONG-LINE.md) · [Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709)
