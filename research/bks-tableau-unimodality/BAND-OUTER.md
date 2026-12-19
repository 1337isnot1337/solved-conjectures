# The outer integral for tilts through five

We finish the [wider interval proof](BAND.md) on $`x=n\theta\ge6.28`$ for $`0.85\le s=nt\le5`$, $`n\ge79`$, $`m\ge27`$. Use the notation and inequalities of [the first outer calculation](FREQUENCIES.md) at the **actual** radius $`e^{-s/n}`$ unless an auxiliary radius is specified. Thus there is no cost to change radii in the main estimates. Write $`p=L/n`$ and $`\Gamma=-\log|\phi_t(\theta)|`$.

## Required exponents

We bound the absolute loss

```math
 \sqrt{2/\pi}\,\frac{\sigma}{n}\int_{6.28}^{\pi n}
 |M|e^{-\Gamma}\,dx\lt0.58.
 \tag{T1}
```

For $`p\ge0.80`$ see [the direct estimate](BAND-WIDTHS.md). Otherwise use the following values.

| Range of $`p`$ | $`X`$ |
| --- | --- |
| $`p\le0.02`$ | 1.25 |
| $`0.02\le p\le0.30`$ | 2.25 |
| $`0.30\le p\le0.80`$ | 3.60 |

The following table gives lower bounds on $`\Gamma`$ before adding a multiple of $`\log(n/79)`$. In columns one and two we assume $`\theta\le X/\sqrt n`$, using $`x\le10`$ and $`x\ge10`$ respectively. In columns three and four we assume $`\theta\ge X/\sqrt n`$, using $`\theta\le2.94`$ and $`\theta\ge2.94`$ respectively.

| Range of $`s`$ | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- |
| 0.85 to 2 | 5.50 | 8.50 | 12.50 | 10.50 |
| 2 to 3.5 | 5.00 | 7.60 | 11.80 | 10.00 |
| 3.5 to 5 | 4.30 | 7.00 | 11.30 | 9.60 |
| Multiple to add | 0.5 | 1.5 | 2.5 | 2.5 |

Use $`\sqrt{2/\pi}\le0.8`$ and $`\sigma/n\le\sqrt{n/36}`$ by (M2) and $`V\le V_0`$. For $`l\le s`$,

```math
 |M|\le 1+(2n/l)\sin(x/(2n))\le 1+x/l .
```

Thus in the first two columns integrate $`1+x/l`$ from $`6.28`$ to ten and from zero to $`3.6\sqrt n`$ respectively. In the third use the sine bound from zero to $`\pi n`$, giving $`\pi n+4n^2/l`$. In the fourth use $`1+2n/l`$ over length $`(\pi-2.94)n`$. All resulting bounds including the prefactor and the exponential are nonincreasing in $`n`$. The routine `totals` in [the checker](check_band.py) uses $`n=79`$ and the lower endpoint $`l`$ of each row. The three totals are below $`0.572,0.504,0.559`$ respectively.

## A bound for the integer product

Let $`R_j`$ be the factor from [(F1)](FREQUENCIES.md) and $`z=x/s`$. We have

```math
 \frac1n\sum_{j=1}^n R_j\le \frac{\pi^2}{6s}\frac{z^2}{1+z^2}.
 \tag{T2}
```

Indeed, in (F2) at each harmonic $`\ell`$, put $`y=\ell s/n`$. Its infinite geometric sum in units $`1/(\ell^2s)`$ is

```math
 D_y v=\frac{(y/2)\coth(y/2)}
 {1+\sinh^2(y/2)/\sin^2(yz/2)}
 \le\frac{z^2}{1+z^2}.
```

Use $`D_y\le1+y^2/12`$, $`(\sinh u/u)^2\ge1+u^2/3`$ and $`(\sin u/u)^2\le1/(1+u^2/3)`$. The last follows by the sine product for $`|u|\lt\pi`$ and by $`|\sin u|\le1`$ beyond. The denominator is at least $`(1+y^2/12)(1+z^{-2})`$. A vanishing sine gives zero directly.

## A quadratic estimate for the hook product

If $`z\ge z_0`$ and $`0\lt C\lt2\pi`$ satisfy

```math
 \log\frac{C/2}{\sin(C/2)}+\frac{C^2}{24z_0^2}
 \le(1+z_0^{-2})K(z_0),\qquad
 K(z)=\tfrac12\log(1+z^2),
 \tag{T3}
```

then for every $`j`$,

```math
 R_j\ge K(z)\left(1-(j\theta/C)^2\right).
 \tag{T4}
```

It suffices to consider $`u=j\theta/2\le C/2`$. We have

```math
 R_j=\tfrac12\log(1+z^2 A),\qquad
 A=\left(\frac{\sin u}u\frac{u/z}{\sinh(u/z)}\right)^2\in[0,1].
```

The ratio $`R_j/K(z)`$ increases weakly in $`z`$. In fact $`A`$ increases, and for fixed $`A`$ the quotient $`\log(1+vA)/\log(1+v)`$ is nondecreasing in $`v\gt0`$ by comparing the derivatives of numerator and denominator, whose ratio $`A(1+v)/(1+vA)`$ is nondecreasing. At $`z=z_0`$ the loss from $`K(z_0)`$ is at most

```math
 \frac{z_0^2}{1+z_0^2}
 \left(\log\frac{u}{\sin u}+\frac{u^2}{6z_0^2}\right)
```

by the tangent bound for $`\tfrac12\log(1+z_0^2e^{-2w})`$ at zero and the hyperbolic sine product. After division by $`u^2`$ the expression is increasing by the sine product, giving (T4). The checker validates (T3) for its finite table `QUADRATIC`. Both columns use hundredths.

## Moderately large angles

We handle the first two columns of the exponent table. For $`p\le0.02`$ use [the short-line argument](BAND-WIDTHS.md). For larger $`p`$ take boxes

```math
 a\le p\le b,\qquad x_0\le x\le x_1,\qquad l\le s\le S.
```

Use

```math
 N=\max(79,27/(1-a),(x_0/X)^2),\quad
 \Theta=\min(X/\sqrt N,x_1/N).
```

Then $`n\ge N`$ and $`\theta\le\Theta`$. At $`x_1=\infty`$ omit options requiring a finite upper endpoint. For every target $`c+d\log(n/79)`$ it suffices to bound $`\Gamma/n`$ from below by the target divided by $`n`$ at $`n=N`$ since this quotient decreases.

### Short hook alternative

For finite $`x_1`$, take (T4) with the last available pair in the table for $`z_0\le x_0/S`$. By (M2),

```math
 \frac1n\sum_h R_h\ge K(x_0/S)
 \left[1-\frac{x_1^2}{C^2}
  \left(\frac{b^2}3+\frac{4/3-5a/6}N+\frac1{3N^2}\right)\right]
```

whenever the bracket is nonnegative. A negative result is discarded. In `quad` subtract the smaller of (T2) with $`s=l,x=x_1`$ and the following upper bound on the integer sum. Start at $`\pi^2/(6l)`$ and subtract the two geometric tails of (F2) at $`\ell=1,2`$, using $`e^{-\ell S}`$, $`A`$ evaluated at $`y=\ell S/N`$, and the upper bound on $`\eta=\sqrt{1-v}`$ from (F8) with $`x_0,S,N,\Theta`$. Here the whole numerator of the bound, including the subtractions, is divided by $`l`$.

### Gaussian alternative

In `gbound` use the Gaussian binomial and the correction (F5)–(F7). Bound the correction divided by $`n`$ by (F7) at $`a,N,l`$, valid since the log coth decreases with increasing tilt. We may also use

```math
 \sqrt{(1-a)/N}\,K(x_1/l)
```

by $`d\le\sqrt m`$ and $`R_j\le K(x/s)`$. The latter follows from $`|\sin u|\le|u|`$ and $`\sinh u\ge u`$ for $`u\ge0`$.

Use the lower bounds on each harmonic $`Y`$ from the [Gaussian calculation](FREQUENCIES.md). Explicitly put

```math
 P=\min(a,1-b),\quad c=e^{-\ell l P},\quad d=e^{-\ell l(1-P)}.
```

For $`\eta`$ use the upper bound $`z_*`$ from (F8) with $`x_0,S,N,\Theta`$. Then

```math
 Y\ge(1-c)(1-d)-z_*^2-(c+d+cd)z_* .
 \tag{T5}
```

Indeed for the actual exponentials the sum and product are bounded above by $`c+d`$ and $`cd`$. The product of the two complements is bounded below by $`(1-c)(1-d)`$ by monotonicity in $`s`$ followed by symmetry and convexity of the sum at fixed $`l`$.

When $`\ell\le3`$, $`x_1`$ is finite and $`c+d\lt1`$, try also the last refinement of (F8). Use $`(1-c)(1-d)`$ in its positive term, $`(1+c)(1+d)`$ and $`w=\ell S/(2N)`$ in its square loss, and $`S/x_0`$ in the sine loss. Bound the three sine terms with the **actual** exponentials and angles enclosed over the box. We have $`\ell\Theta\lt\pi`$ for this refinement.

Keep $`K\ge12`$ harmonics with $`K\Theta\lt5`$. Subtract $`2(e^{-KlP}+e^{-Kl(1-P)})/K`$ from the sum of the lower bounds divided by $`\ell^2`$, as in the tail estimate after (F8). When positive divide this result by $`S`$, then subtract the correction.

The program may also use a common tilt $`s'\ge S`$ among $`1.5,1.8,2`$ and subtract $`((s')^2-l^2)/72`$ from the result. This version of (F1) follows by integrating the upper bound $`uV_0`$ for the derivative of the real log of the centered polynomial from $`t`$ to $`s'/n`$.

### Subdivision

The routine `moderate_case` begins at the three indicated tilt ranges, the two width ranges above $`0.02`$, and $`1/x`$ between $`0,1/10,1/6.28`$ with a split at $`1/10`$. Whenever no bound suffices it bisects one of $`p,1/x,s`$ and verifies both pieces. Hence the computation covers each entire box.

## Large angles

For the last two columns write $`[l,S]`$ for a tilt interval as before. The function `high_box` sums lower bounds for the harmonics divided by $`\ell^2`$, subtracts a tail and compares with $`S`$ times the required lower bound for $`\Gamma/n`$ plus any correction, also scaled by $`S`$. As in [the previous high-angle argument](FREQUENCIES.md), we may drop the entire subsum with indices divisible by a single integer $`d\ge2`$. For the Gaussian binomial too this follows from nonnegative coefficients. The checker tries no omission and each $`d=2,\ldots,9`$.

### Hook estimate through width 0.46

| Upper bound on $`p`$ for this range | Cap $`P`$ | Packed full rows $`r`$ | $`N`$ | $`X`$ |
| --- | --- | --- | --- | --- |
| 0.02 | 0.10 | 10 | 2500 | 1.25 |
| 0.30 | 0.30 | 3 | 79 | 2.25 |
| 0.46 | 0.46 | 2 | 79 | 3.60 |

Use the applicable row matching the value of $`X`$. The first uses $`n\le L^2`$. Use (F3) with the real cap $`nP`$, consisting of $`r`$ full rows and a remainder. Indeed $`rP\le1`$ and $`(r+1)(NP-1)-N\ge r`$. Thus from $`w=\lfloor nP\rfloor`$ to $`nP`$ the full length exceeds the remainder $`n-rw`$ by at least $`r`$, so the derivative argument before (F3) applies. Each of the $`r`$ terms $`e^{-y(w+i)}`$ for $`0\le i\lt r`$ is at most $`e^{-y(n-rw+r)}`$.

In the high-angle bound following (F3), use $`1/N`$ as the upper bound for $`\rho`$ throughout. In the packed lower bound for $`yH(r_{\mathrm{rad}}^{\ell})`$ with $`r_{\mathrm{rad}}=e^{-s/n}`$ use $`u=\ell l`$ in the factors $`1-e^{-u p_i}`$ for row fractions $`p_i`$. For all upper estimates on $`y,a,D_y`$ and lower estimates on $`A`$ use $`y=\ell S/N`$. Use $`u=\ell S`$ in $`G`$ and $`e^{-u}`$. As before, the lower bound on $`v`$ comes from bounding $`\rho/\sin^2(\ell\theta/2)`$ by $`W`$ and then $`a/\rho`$ by its value at $`1/N,S`$. Use 40 terms with tail deduction $`1/40`$, reduced by $`1/(d(40+d))`$ when dropping multiples of $`d`$.

### Gaussian estimate from width 0.46

Use successive intervals $`[a,b]`$ with endpoints $`0.46,0.53,0.60,0.64,0.67,0.70,0.74,0.78,0.80`$. Take $`N=\max(79,\lfloor27/(1-a)\rfloor)`$ and $`X=3.6`$. Use (F7) for the correction at $`a,N,l`$ and (T5) with $`z_*=\sqrt{1-v_0}`$ from the same high-angle bounds on $`v`$ as above. If no useful bound on $`W`$ is available take $`z_*=1`$. Use 16 terms with the same Gaussian tail deduction as at moderate angles, also when omitting multiples.

Both methods bisect the angle intervals in the last two columns to verify each bound. When a subdivision is inconclusive at the chosen depth they bisect the tilt interval and verify both halves afresh. This completes the table.

[Wider interval](BAND.md) · [Extreme widths](BAND-WIDTHS.md) · [Checker](check_band.py)
