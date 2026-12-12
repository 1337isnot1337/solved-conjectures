# A Fourier estimate for a second difference

For a real-valued random variable $`Y`$ and a target $`i`$, write

```math
 I(Y,i)=\int_0^{\pi/2}\sin^2\theta\,
 \Re\mathbb E \exp\big(\mathrm i\theta(Y-i)\big)\,d\theta.
```

We will apply the following estimate to a sum of independent variables, sometimes after fixing a part of the randomness. The distribution need not be symmetric about its mean.

## Estimate

Suppose $`Y=\sum_jY_j`$ with independent summands of variances $`v_j`$. Write $`V=\sum v_j`$ and $`R=3/1000`$. Require $`V\ge32`$, each $`v_j\le RV`$ and

```math
 \sum_j\mathbb E|Y_j-\mathbb EY_j|^3\le VH.
```

For $`0\le\theta\le\pi/2`$ and $`w=V\sin^2\theta`$, require one of the following two bounds for $`|\mathbb E e^{\mathrm i\theta Y}|`$ throughout the interval.

```math
 (1+Rw)^{-1/(2R)}
 \qquad\text{or}\qquad
 \exp\left(-\frac{w}{2(1+B\sin^2\theta)}\right)
 \quad\text{with }0\le B\le\min(RV,10^4).
```

For example, the first holds for independent digits of [the path model](PATH.md) by concavity of $`x\mapsto\log(1+x\sin^2\theta)`$ on $`[0,RV]`$. With $`D=|\mathbb EY-i|`$, we have

```math
 V^{3/2}I(Y,i)\ge C_0-\frac{C_2 D^2+C_1DH+C_3H^2}{V},
 \qquad V^{3/2}|I(Y,i)|\le 2.
```

Use either applicable row of the following table. All decimal constants in this calculation are exact rationals.

| Lower bound for $`V`$ | $`C_0`$ | $`C_2`$ | $`C_1`$ | $`C_3`$ |
| ---: | ---: | ---: | ---: | ---: |
| 32 | 1.15 | 2.26 | 4 | 2.30 |
| 500 | 1.21 | 1.95 | 3.16 | 1.70 |

## Proof

Put $`u=\sqrt V\theta`$. Both bounds on the absolute characteristic function imply the upper bound

```math
 U(w)=\exp(-w/(2+2Rw)).
```

For $`0\le u\le7/2`$ let $`f=1-Ru^2/2`$. Each centered characteristic function has real part at least $`1-v_j\theta^2/2\ge f`$, and imaginary part of absolute value at most $`\theta^3\mathbb E|Y_j-\mathbb EY_j|^3/6`$, by the elementary Taylor bounds for cosine and sine. Thus their product times the phase for the mean shift has an argument of absolute value at most

```math
 (Du+Hu^3/(6f))/\sqrt V.
```

The modulus of the product is at least

```math
 L(u)=\exp(-u^2/2-Ru^4/(8f)).
```

Indeed sum $`\log(1-x)\ge-x-x^2/(2(1-x))`$ for $`x=v_j\theta^2/2`$. The real part of the shifted product is therefore at least

```math
 L(u)-\frac{U(w)}{2V}\big(Du+Hu^3/(6f)\big)^2.
```

The measure in the scaled integral is $`w\,du`$. For $`7/2\lt u\le12`$ take just $`-U(w)`$ as the lower bound on the real part. Extend this negative allowance to the whole interval if the original integration stops before 12. The upper endpoint is always greater than $`7/2`$.

Here are details for the remaining tail $`u\ge12`$. Since $`w\ge4u^2/\pi^2\ge 2u^2/5`$, in the first case the envelope is bounded by $`(1+2Ru^2/5)^{-1/(2R)}`$. This is below $`10^{-10}`$ at 12 and thereafter decreases at least as fast as $`u^{-40}`$ by its logarithmic derivative. Integrating with weight at most $`u^2`$ costs less than $`10^{-6}`$. In the second case, where $`B\sin^2\theta\le1`$ the bound $`e^{-u^2/10}`$ suffices. Integration by parts bounds its weighted integral on $`[12,\infty)`$ by $`5(12+5/12)e^{-144/10}\lt 0.00004`$. Where $`B\sin^2\theta\gt 1`$ the bound is $`e^{-V/(4B)}`$. The entire scaled integral with this constant would cost at most

```math
 2V^{3/2} e^{-V/(4B)}
 \le 2(10^4/R)^{3/2}e^{-1/(4R)}\lt 10^{-10},
```

since $`V/B\ge1/R`$ and $`x^{3/2}e^{-x/4}`$ is decreasing there. We debit $`0.0001`$ in either case.

## Reproducing the constants

Use [check_inversion_bounds.py](check_inversion_bounds.py) with Python 3.12. Its function `check_integrals` uses the following finite rational sums. For a table row with lower variance bound $`v`$, split $`[0,12]`$ into intervals $`[u,t]`$ of width $`1/256`$. Throughout each put

```math
 g=\max(7/11,1-t^2/(6v)),\qquad w_0=g^2u^2.
```

Then $`w_0\le w\le t^2`$ by the sine inequalities. On the initial intervals through $`7/2`$ sum the lower contribution $`w_0L(t)`$ and the upper contributions to the three loss coefficients

```math
 U(w_0)\left(\frac{t^4}{2},
 \frac{t^6}{6f(t)},\frac{t^8}{72f(t)^2}\right).
```

On the remaining intervals subtract $`t^2U(w_0)`$ from the constant term. For the absolute bound one uses $`t^2U(w_0)`$ throughout. Multiply the sums by the interval width and allow for the tail. The script encloses $`e^{-x}`$ between $`(1-x/65536)^{65536}`$ and $`(1+x/65536)^{-65536}`$ by repeated squaring with downward or upward rounding on the $`10^{-16}`$ grid. The rational comparisons in the script establish both rows. Any floating-point conversions are only for printing.
