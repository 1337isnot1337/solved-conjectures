# An explicit middle interval of strict increase

**Proposed computer-assisted theorem towards [Billey–Konvalinka–Swanson 8.1](https://arxiv.org/pdf/1905.00975#page=24).** Use [the shifted polynomial](PROOF.md) $`F(q)=\sum_{k=0}^D f_kq^k`$ of a straight shape $`\lambda\vdash n`$. Let $`L`$ be the larger of the length of the first row and the number of rows. Put $`m=n-L`$. The uniform distribution on tableaux gives the shifted major index variance

```math
 V_0=\frac1{12}\left(\sum_{j=1}^n j^2-\sum_{h\in\lambda}h^2\right).
```

Here and below the hooks include multiplicities. For $`n\ge79`$ and $`m\ge27`$ we have

```math
 f_k\gt f_{k-1}
 \quad\text{if}\quad
 1\le k\le\lfloor D/2\rfloor,\qquad
 \delta=(D+1)/2-k\le0.83 V_0/n .
 \tag{M1}
```

The proof also works whenever the positive tilt with mean $`k-1/2`$ has $`nt\le0.85`$. The theorem is uniform over the shapes, including rectangles. The interval in (M1) has order $`mn`$, since $`V_0`$ has order $`mn^2`$. A gap between this result and [the initial interval](EARLY.md) remains.

## Variance bounds

Write $`p=L/n`$ after transposing if needed. We use

```math
 1.4\le V_0/n^2\le\min(n/36,m/12),\qquad
 \frac{\sum h^2}{n^3}\le
 \frac{p^2}{3}+\frac{4/3-5p/6}{n}+\frac{1}{3n^2}.
 \tag{M2}
```

First, the hook and content identity used in [the comparisons](COMPARISON.md) gives $`\sum h^2=n^2+\sum_{(i,j)\in\lambda}(i-j)^2`$ on taking second derivatives on the circle at zero. This proves the first upper bound for the variance. First-row cancellation gives the second by retaining at most $`m`$ squares in the numerator.

For the upper bound on the hook sum, use $`(i-j)^2\le(i-1)^2+(j-1)^2`$. For a line of length $`a\le L`$ the sum of squared distances from the first position is at most $`a(a-1)(2L-1)/6`$. Also,

```math
 \sum_i\lambda_i^2+\sum_j(\lambda'_j)^2
 \le n(L+n/L).
```

Indeed in the $`L\times L`$ square with uniform measure, project the centered indicator of the diagram onto the centered functions of each coordinate. These spaces are orthogonal by independence, so the sum of the two squared norms is at most the variance of the indicator. The projections are the centered row and column averages. Thus

```math
 \frac1n\sum h^2
 \le n+\frac{2L-1}{6}(L+n/L-2),
```

giving (M2) after dropping a negative term.

For $`p\le1/2`$ substitution gives $`V_0/n^2\ge n/48-15/144\gt1.4`$. For $`p\ge1/2`$ the hooks of the diagram below the first row have sum of squares at most $`\sum_{j=1}^m j^2`$. Indeed in row order each hook is at most the number of cells still to be processed including the current one. The first row adds at most $`2Lm+m^2`$ to $`\sum_{j=1}^L j^2`$, by increasing the arguments by nonnegative integers summing to $`m`$. Hence

```math
 V_0/n^2\ge m(L-1)/(12n)\ge27(1-28/n)/12\gt1.4 .
```

For the second inequality minimize the concave quadratic in $`m`$ on $`[27,n/2]`$, using $`n\ge79`$. These lower bounds also give the stated order of magnitude.

## The Fourier bound used below

For $`t\ge0`$ put probability $`f_j e^{-jt}/F(e^{-t})`$ at $`j`$. Write $`\mu(t),V(t)`$ for its mean and variance and $`\phi_t(\theta)`$ for its characteristic function after subtracting the mean. Put $`\sigma_0=\sqrt{V_0}`$. We prove in [the outer integral argument](FREQUENCIES.md) and [the two width estimates](WIDTHS.md) that for $`0\le nt\le0.85`$,

```math
 0.8\left(\frac{\sigma_0}n\right)^3
 \int_{6.28}^{\pi n} 4n^2\sin^2(x/(2n))\,|\phi_t(x/n)|\,dx
 \lt0.39 .
 \tag{M3}
```

We give the deduction of the theorem first. All decimals in inequalities here are exact.

## Within a fraction of a standard deviation

Suppose $`\delta\le0.8\sigma_0`$. Let $`\mathop{\mathrm{sinc}} u=\sin u/u`$ with its continuous value at zero. By symmetry $`\phi_0`$ is real. Fourier inversion and the difference of two cosines show that the sign we need is the sign of

```math
 \frac{\sigma_0^3}{\sqrt{2\pi}}\int_{-\pi}^{\pi}
  \theta^2\,\mathop{\mathrm{sinc}}(\theta/2)\,
  \mathop{\mathrm{sinc}}(\delta\theta)\,\phi_0(\theta)\,d\theta .
 \tag{M4}
```

In fact the difference of the cosines is $`2\sin(\delta\theta)\sin(\theta/2)`$. Since $`2\delta`$ is a positive integer, the absolute weight including $`\theta^2`$ is at most $`4\sin^2(\theta/2)\le\min(\theta^2,4)`$ by the multiple-angle inequality. Thus (M3) bounds the absolute contribution from $`n|\theta|\ge6.28`$.

For $`n|\theta|\lt2\pi`$ the hook formula expresses $`\phi_0`$ as a quotient of sinc products, with arguments $`j\theta/2`$ in the numerator and $`h\theta/2`$ in the denominator. Pair each hook with a dominating integer as above. By the sine product, $`0\lt\phi_0\le e^{-V_0\theta^2/2}`$ and for $`n|\theta|\le4`$,

```math
 0\le-\log\phi_0-V_0\theta^2/2
 \le\frac{\theta^4\sum(j^4-h^4)}{2880(1-16/(4\pi^2))}.
```

For clarity, with $`0\le b\le a\le16/(4\pi^2)`$ the terms of degree at least two in $`-\log(1-a)+\log(1-b)`$ sum to at most $`(a^2-b^2)/(2(1-16/(4\pi^2)))`$ by integration of $`u/(1-u)`$. Apply this to each pair of squared sine-product arguments and use $`\sum_{\ell\ge1}\ell^{-4}=\pi^4/90`$. We have $`\sum(j^4-h^4)\le24n^2 V_0`$.

Replace $`\phi_0`$ by the Gaussian in (M4), replace the first sinc by one and extend the Gaussian integral to the real line. The resulting value is $`\exp(-\delta^2/(2V_0))\gt0.726`$ by the differentiated Gaussian Fourier transform. Up to $`n|\theta|=4`$ the log remainder costs at most

```math
 \frac{15}{120\cdot1.4(1-16/(4\pi^2))}\lt0.151
```

by the sixth Gaussian moment and $`1-e^{-u}\le u`$ for $`u\ge0`$. The first sinc costs at most $`3/(24V_0)\lt0.0001`$ by the fourth moment. Beyond four, up to $`6.28`$, the difference of the two characteristic functions is bounded by the Gaussian. Including the Gaussian extension beyond $`6.28`$ costs at most $`0.8(a+1/a)e^{-a^2/2}\lt0.001`$ for $`a=4\sqrt{1.4}`$. Together with (M3) this proves strict positivity.

## Tilted comparison

Now take $`\delta\gt0.8\sigma_0`$. The mean decreases continuously from $`D/2`$ to zero with derivative $`-V(t)`$, so take $`t`$ with $`\mu(t)=k-1/2`$. Use [the partial fractions from the rectangle proof](CENTRAL-ARCS.md). They apply to every straight diagram since the hook formula still gives roots only on the unit circle, none at one. Write $`\mathrm i\alpha`$ for all zeros of $`F(e^{-z})`$ including translates. We have $`|\alpha|\ge2\pi/n`$ and

```math
 U(t)=\sum_\alpha\frac1{\alpha^2+t^2},\qquad
 D/2-\mu(t)=tU(t),\qquad
 U(0)=V_0,\qquad
 V(t)=\sum_\alpha\frac{\alpha^2-t^2}{(\alpha^2+t^2)^2}.
```

In particular $`V(t)\le V_0`$. At $`t=0.85/n`$ the displacement is at least $`(0.85/n)V_0/(1+(0.85/(2\pi))^2)\gt0.83V_0/n`$, proving that (M1) requires only $`nt\le0.85`$. Then $`V=V(t)\ge0.94V_0`$. We also have $`t\ge\delta/V_0\gt0.8/\sigma_0`$.

Use [the half-step integral (R2)](RECTANGLES.md), with $`\sigma=\sqrt V`$ and $`\phi=\phi_t`$. On $`0\le\theta\le\pi`$ its multiplier satisfies

```math
 |M|\le1+1.01\theta/t\le1+1.27\sigma_0\theta .
```

This uses $`(t/2)\coth(t/2)\le1+t^2/12`$. For $`n\theta\ge6.28`$ the last bound is at most $`4V_0\sin^2(\theta/2)`$ since $`\sin(\theta/2)\ge\theta/\pi`$ and $`\sigma_0\theta\ge6.28\sqrt{1.4}`$ by (M2), so (M3) applies directly.

For the other angles, pairing opposite zeros gives

```math
 \log|\phi_t|=\tfrac12\sum_{\alpha\gt0}
 \log(1-2a_\alpha y_\alpha+y_\alpha^2),
 \quad a_\alpha=\frac{\alpha^2-t^2}{\alpha^2+t^2}\gt0.96,\quad
 y_\alpha=\frac{\theta^2}{\alpha^2+t^2}.
```

This follows by integrating the partial fractions or using the paired factors $`1+z^2/\alpha^2`$ for the symmetrically centered polynomial. For $`n|\theta|\le6.28`$ we have $`y_\alpha\le1`$, and $`\log(1+u)\le u`$ gives $`|\phi_t|\le e^{-0.22V_0\theta^2}`$. Thus the part with $`4\le n|\theta|\le6.28`$ costs less than

```math
 \frac{0.8}{0.44}(1/a+1.27)e^{-0.22a^2}\lt0.021,
 \qquad a=4\sqrt{1.4}.
```

For $`n|\theta|\le4`$ the stronger $`|\phi_t|\le e^{-V\theta^2/2}`$ holds. Indeed $`1-2a_\alpha y+y^2\le e^{-2a_\alpha y}`$ by the cubic Taylor lower bound, since $`2(0.96)^2-4(4/(2\pi))^2/3\gt1`$.

Finally put $`w=\sigma\theta`$ and take $`J=\Im\log\phi_t`$ continuously from zero. As in [(C2)](CENTRAL-ARCS.md), summing the even Taylor terms from four and the odd terms from three gives

```math
 \log|\phi_t|\ge-w^2/2-Bw^4/4,\quad
 |J|\le t\sigma B|w|^3,\quad
 B=\frac{V_0 n^2}{V^2(4\pi^2-16)}\lt0.035,\quad t^2VB\lt0.033 .
```

Here the individual even coefficients at order $`j`$ cost at most $`V_0(n/(2\pi))^{j-2}/j`$, and the odd ones at most $`t V_0(n/(2\pi))^{j-1}`$ by opposite-root pairing. This justifies the same bounds also for diagrams with repeated zeros.

As in the rectangle integral, use

```math
 \Re(M\phi_t)\ge|\phi_t|
 (1-\theta^2/8-J^2/2-1.01|\theta J|/t).
```

For the positive term use the log lower bound and $`e^{-u}\ge1-u`$. For all losses use the Gaussian upper bound. Integrating on this arc gives at least

```math
 1-0.001-3B/4-1/(8V)-15t^2VB^2/2-3.03B\gt0.85,
```

since $`4\sigma/n\ge4\sqrt{0.94\cdot1.4}`$ and the discarded Gaussian tail has mass below $`0.001`$. This exceeds the two outer losses, completing the deduction.

## Verification

Run the following with Python 3.12, $`80`$-bit real balls as set in the script, `python-flint==0.9.0` and assertions enabled.

```sh
python3 check_middle.py
```

[The program](check_middle.py) checks scalar inequalities, the integral totals and all the interval partitions described in [FREQUENCIES.md](FREQUENCIES.md) and [WIDTHS.md](WIDTHS.md). The 80-bit run used 225 angle intervals and 124 boxes in two variables, with the separate small-complement bounds in seven ranges. The sum of the four bounds for the main range was below 0.388579. As an additional author check I repeated the calculation at 160 bits forcing at least seven bisections on the angle and six in the two-variable recursion along each path. It passed on 2,304 intervals and 427 boxes. These are author computations only. No independent review or Lean verification.

[Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709) · [Overview](README.md)
