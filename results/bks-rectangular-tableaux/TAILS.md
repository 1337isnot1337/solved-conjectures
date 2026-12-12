# The remaining tilts

Use the notation of [the rectangle proof](RECTANGLES.md), with $`n\ge1024`$ and $`s=nt\gt8`$. This section deals with all $`L\lt k\le D/2`$ in that range. First we dispose of a bounded set of initial comparisons. The real estimates in the rest of the proof apply to unbounded sizes and degrees.

## An exact prefix calculation

Let

```math
 \tau_d=\min((d-1)/80,1/7),\qquad
 K_d=\begin{cases}
 \lceil 10560/(d-1)\rceil&d\le12,
 \\ 830&d\ge13.
 \end{cases}
```

If $`t\gt\tau_d`$, then $`k\le K_d`$. Indeed, by (R1) and the choice of tilt,

```math
 k-\tfrac12\le \sum_b\frac{b}{e^{tb}-1}
 \le\min\left(\frac{(d-1)\pi^2}{6t^2},\,\frac{2\zeta(3)}{t^3}\right).
```

The function $`x/(e^{tx}-1)`$ decreases. In the sum over $`b=i+j`$, bounding each row by the integral on $`[0,\infty)`$ gives the first estimate. Bounding the whole sum by the integral of $`(x+y)/(e^{t(x+y)}-1)`$ on the positive quadrant gives the second. Both integrals follow by expansion in exponentials. The constants above allow for the half unit, using $`\zeta(3)\lt1.203`$.

For $`L\lt k\le K_d`$ necessarily $`d\le L\lt K_d`$, so $`d\lt830`$. All these comparisons are within the first half since $`D/2\ge n(n/2-1)/4`$ for $`n=dL`$ with $`2\le d\le L`$. The [prefix checker](check_prefix.cpp) verified 168,061,622 comparisons on 363,349 rectangles of area at least 1,024. It uses the same column recurrence as the [finite-area check](RECTANGLES.md), now truncating at $`K_d`$ throughout, with no reflection. For height two start at width one. At each height save the coefficients for width $`d+1`$ as the starting values at the next height by transposition. This works since $`K_d`$ is nonincreasing. Each numerator exponent $`d(L-1)+i`$ is at least its companion denominator exponent $`L-1+i`$, justifying the early exit when the latter exceeds the cutoff.

```sh
g++ -std=c++17 -O3 -ftrapv check_prefix.cpp -lgmpxx -lgmp -o check_prefix
./check_prefix
```

## Common estimates for tilts up to the cutoff

Put $`W=Lt,\ Z=dt,\ U=W+Z`$, and $`m=(d-1)(L-1)`$. The remaining exponent multisets $`a,b`$ in (R1) each have size $`m`$. Define

```math
 f_j(u)=u^j\sum_{\ell\ge1}\ell^{j-1} e^{-u\ell},\quad
 D_j=\sum_b f_j(tb),\qquad A_j=\sum_a f_j(ta),
 \qquad E=t^2 V=D_2-A_2 .
```

Here the subscripts on $`f_j(u)`$ denote functions in this tail argument, distinct from the coefficient notation $`f_k`$. As in [the variance estimate](CENTRAL-ARCS.md), $`f_2(u)=(u/(2\sinh(u/2)))^2`$ and $`f_3(u)=f_2(u)u\coth(u/2)`$ decrease from 1 and 2 respectively. In particular $`A_3\le D_3`$.

Three useful bounds are

```math
 f_4(u)=f_2(u)(u^2+6f_2(u))\le6.2,
 \qquad A_4\le73/t,\qquad
 A_2\le\frac1t\min\left(\frac{\pi^2}{3},H(U-t)\right),
 \quad H(v)=\frac{(v^2+2v+2)e^{-v}}{(1-e^{-v})^2}.
 \tag{T1}
```

The identity follows by summing the series. Set $`y=u^2,\ g=1+y/12+y^2/360+y^3/20160`$. The series for $`1/f_2`$ gives $`f_2\le1/g`$. In $`6.2g^2-yg-6`$ the only negative coefficient is $`-7/1200`$ at degree two. The terms $`y/30+(107/151200)y^3`$ dominate that loss by the arithmetic-geometric mean inequality. Next $`u^2 f_2(u)\le8f_2(u/2)`$ since $`\cosh^2(u/4)\ge(1+u^2/32)^2\ge u^2/8`$. Thus summing $`8f_2(u/2)+6f_2(u)`$ by decreasing rectangle integration costs at most $`22\pi^2/(3t)\lt73/t`$, since $`\int_0^\infty f_2=\pi^2/3`$. Finally the integral of $`f_2`$ from $`v\gt0`$ is at most $`H(v)`$ by replacing $`(1-e^{-u})^{-2}`$ by its value at $`v`$. This proves (T1).

Using the nonnegative $`R_j`$ and $`G`$ from [the outer estimates](OUTER-ARCS.md), we also have

```math
 \sum_a R_a\le \frac{G(U-t)}t \le\frac{\left(2+0.468 e^{-2(U-t)}\right)e^{-(U-t)}}{t}
 \tag{T2}
```

by integration to infinity. In the series $`G(v)=2\sum_{\ell\ \mathrm{odd}} e^{-v\ell}/\ell^2`$ the sum of the multipliers after the first is $`\pi^2/4-2\lt0.468`$.

## The integral

The next two sections prove these estimates, including the bounds on the remaining angles used below.

| Condition | $`E`$ | $`P=D_4/(24E)`$ | $`P'=A_4/(24E)`$ | $`Q=D_3/(6E)`$ |
| --- | --- | --- | --- | --- |
| [short rows](SHORT-ROWS.md) $`W\le4`$ | $`\ge180`$ | $`\le1.3`$ | $`\le3`$ | $`\le1.6`$ |
| [long rows](LONG-ROWS.md) $`W\ge4`$ | $`\ge79`$ | $`\le1.3`$ | $`\le2`$ | $`\le0.98`$ |

Write $`y=|\theta|/t`$ and $`J=\Im\log\phi(\theta)`$, taking the logarithm continuously from zero. Then

```math
 -E y^2/2-P'E y^4\le\log|\phi|\le-Ey^2/2+P E y^4,\qquad
 |J|\le Q E y^3 .
 \tag{T3}
```

Indeed the log modulus is $`\sum_a R_a-\sum_b R_b`$. In the series for $`R_j`$ use $`x^2/2-x^4/24\le1-\cos x\le x^2/2`$. The centered imaginary part is a difference of two sums with the sine remainder. For positive angles use $`0\le x-\sin x\le x^3/6`$. The absolute difference is bounded by the larger bound for the two nonnegative sums, giving the stated $`Q`$ because $`A_3\le D_3`$. Negative angles follow by reflection.

On $`y\le0.35`$ put $`x=\sigma\theta`$. Then $`|\phi|\le e^{-C x^2/2}`$ with $`C=0.68`$. Exactly as in [the central integration](CENTRAL-ARCS.md),

```math
 \Re(M\phi)\ge e^{-x^2/2}(1-P'x^4/E)
 - e^{-Cx^2/2}
   \left(\frac{x^2}{8V}+\frac{Q^2 x^6}{2E}
                    +\frac{1.01 Q x^4}{E}\right).
```

Here $`(t/2)\coth(t/2)\le1.01`$. After integration in (R2), the loss from the terms with $`1/E`$ is bounded by

```math
 \frac{3P'+(15/2)Q^2 C^{-7/2}+3.03\,Q C^{-5/2}}{E}\lt0.57
```

in both rows of the table. The remaining quadratic term costs less than $`0.001`$ since $`V\ge49E`$. The omitted standard Gaussian mass outside $`0.35\sqrt E`$ is less than $`0.004`$ by the Gaussian tail estimate. Thus the small arc contributes more than $`0.42`$.

For $`0.35\le y\le0.5`$ we have $`y^2/2-1.3y^4\ge0.04`$ by concavity in $`y^2`$ and the endpoint values. Use (T3) and $`|M|\le1+1.01y`$. The absolute contribution is at most

```math
 0.8\sqrt E\cdot0.15\cdot1.51e^{-0.04 E}\lt0.07 ,
```

using $`\sqrt{2/\pi}\lt0.8`$ and monotonicity from $`E=79`$. The [short-row](SHORT-ROWS.md) and [long-row](LONG-ROWS.md) estimates each give an absolute contribution below $`0.1`$ for $`y\ge0.5`$ in the applicable case. This proves the required positive sign.
