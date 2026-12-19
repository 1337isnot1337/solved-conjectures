# The middle range of tilts

Let $`n\ge4096`$ and choose $`s`$ so the mean of $`L`$ in [the tilted path model](PATH.md) equals the index $`i`$. Such a tilt exists uniquely for $`0\lt i\lt \binom n2`$ because the mean increases from zero to the degree, with derivative equal to the strictly positive variance. In this section we prove the strict step-two determinant inequality whenever

```math
 -1/80\le s\le\log 2.
```

All bounds here concern the entire range of $`n`$. The two tails outside this interval need separate arguments.

## Averaging the conditional estimates

Let $`f=n-2|T|`$ be the number of uncovered vertices, $`A_T=\sum_{k\in T}a_k`$ the conditional mean and $`V_T=\sum_{k\in T}v_k`$ the conditional variance. Set

```math
 S=\frac12\sum_{j=1}^n v_j,\qquad H=\sqrt{4+9v_n},\qquad h=n|s|.
```

The last digit variance $`v_n`$ is a convenient upper bound even though the last possible edge starts at $`n-1`$. For every matching,

```math
 S-\tfrac12(f+1)v_n\le V_T\le S.
```

Indeed on a covered pair $`j,j+1`$ the error is half the variance increment. The increments telescope when summed over all positions. Also $`S\ge nv_n/6`$ by summing $`v_j\ge v_n(j^2-1)/(n^2-1)`$.

The table below gives upper bounds $`\mu,K,\eta`$ for $`\mathbb Ef/n`$, $`\mathop{\mathrm{Var}}A_T/S`$, $`H/\sqrt S`$ respectively, a lower bound $`p`$ on the probability of either parity of $`|T|`$, and a lower bound $`J`$ for $`2S/(n v_n)`$. The column $`r`$ gives a chosen cutoff on $`f/n`$. We justify all inputs below. Overlapping endpoints may use either row.

| Tilt | $`\mu`$ | $`r`$ | $`J`$ | $`p`$ | $`K`$ | $`\eta`$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $`s\le0,\ h\le3`$ | .033 | .066 | $`1/3`$ | .47 | .105 | .116 |
| $`s\lt 0,\ 3\le h\le10`$ | .047 | .090 | .44 | .47 | .110 | .101 |
| $`s\lt 0,\ h\ge10`$ | .097 | .160 | .83 | .47 | .120 | .074 |
| $`s\ge0,\ h\le8`$ | .017 | .050 | $`1/3`$ | .47 | .110 | .116 |
| $`0\lt s\le.02,\ h\ge8`$ | .017 | .050 | .79 | .47 | .122 | .076 |
| $`.02\le s\le.1`$ | .017 | .050 | .97 | .21 | .034 | .076 |
| $`.1\le s\le\log2`$ | .017 | .050 | .99 | $`1/13`$ | .033 | .076 |

Put $`\alpha=1-(r+1/4096)/J`$. If $`f\le rn`$ then $`V_T\ge\alpha S`$ where $`\alpha\gt .79`$. In all rows $`v_n\ge1`$ as verified below. Thus $`V_T\ge500`$ and $`v_n/V_T\le6/(.79n)\lt .003`$. Apply the second row of [the Fourier estimate](FOURIER.md) to the independent digits, using [their moment and characteristic function bounds](PATH.md). Multiply by $`S^{3/2}`$ and average over the event $`E`$ of the required parity, retaining just these good matchings for now. We use unnormalized expectations. For $`P=\Pr(E)`$ and $`D=|A_T-i|`$ we have

```math
 \mathbb E(D^2\mathbf1_E)\le KS,\qquad
 \mathbb E(D\mathbf1_E)\le\sqrt{PKS}.
```

This uses the variance about the **unconditional** mean $`i`$. It makes no assertion about negative correlations after conditioning on parity. Consequently the contribution to the scaled integral is at least

```math
 P\left(1.21-\alpha^{-5/2}
 (1.95 K/p+3.16\eta\sqrt{K/p}+1.70\eta^2)\right)
 -1.21\Pr(f\gt rn).
```

Here the positive term used $`V_T\le S`$ and the three losses used $`V_T\ge\alpha S`$. Direct rational comparison in each row gives

```math
 1.21\alpha^{5/2}-1.95 K/p-3.16\eta\sqrt{K/p}-1.70\eta^2\gt .05.
```

To bound the discarded matchings, recall that $`f`$ is twice a Bernoulli sum plus zero or one. For $`x\gt \mu`$ the generating function bound $`\mathbb E e^{tf/2}\le \exp((e^t-1)\mathbb Ef/2)`$ at $`t=\log(x/\mu)`$ gives

```math
 \Pr(f\gt xn)\le \exp\big(-n(x\log(x/\mu)-x+\mu)/2\big).
```

At $`x=r`$ the bound is at most $`e^{-26n/4096}`$, and at $`x=.24`$ it is at most $`e^{-150n/4096}`$. For the arithmetic see `check_rows` in [check_inversion_bounds.py](check_inversion_bounds.py). It bounds square roots upward and uses the first seven positive terms of $`\log((1+t)/(1-t))`$, $`t=(x-\mu)/(x+\mu)`$.

For $`rn\lt f\le.24n`$, $`V_T\gt .27 S`$ and $`v_n/V_T\lt .01`$. The digit modulus bound and concavity of the logarithm as in the Fourier estimate show that the absolute integral scaled by $`V_T^{3/2}`$ is at most

```math
 \int_0^\infty u^2(1+.004 u^2)^{-50}\,du
 \le\int_0^\infty u^2(1+.1u^2)^{-2}\,du
 =\frac{\pi}{4(.1)^{3/2}}\lt 25.
```

We used $`\sin\theta\ge2\theta/\pi`$ and Bernoulli's inequality. For $`f\gt .24n`$ use the trivial unscaled bound $`\pi/4\lt 1`$ and $`S\le n^3`$. Even including the lost constant term, the total cost is at most

```math
 (1.21+25/.27^{3/2})e^{-26n/4096}+n^{9/2}e^{-150n/4096}\lt .0001.
```

Both terms decrease from $`n=4096`$. The margin $`.05P\ge .05/13`$ is larger, proving positivity. By [Fourier inversion and the arithmetic and geometric means inequality](PATH.md) this proves the desired strict determinant inequality once the table is established.

## Variance scale and parity

For $`s\ne0`$ put $`a=|s|`$ and $`B=\sinh(a)/a`$. Besides the elementary $`J=1/3`$ bound we have

```math
 2S\ge n b\left(1-\frac{1.65B^2}{h}\right),\qquad b=1/\sinh^2a.
```

Indeed $`(x/\sinh x)^2`$ decreases, and its integral on the positive half-line is $`\sum_{m\ge1}m^{-2}\lt 1.65`$ by expanding $`4x^2e^{-2x}/(1-e^{-2x})^2`$ and integrating. Summing the subtracted terms $`j^2/\sinh^2(ja)`$ in $`v_j`$ thus costs at most $`1.65/a^3`$. This gives the stated values of $`J`$ by $`v_n\le b`$. One can use $`B\le1.0001`$ up to $`a=.02`$, $`B\le1.002`$ up to $`.1`$ and $`B\le1.083`$ up to $`\log2`$. For the final row use $`h\ge.1n`$.

We also need lower bounds on $`v_n`$. When $`h\le8`$ the inequalities

```math
 \frac{1}{a^2}-\frac13\le b,\qquad
 \sinh^2 h\ge h^2+h^4/3
 \quad\Longrightarrow\quad
 v_n\ge\frac{n^2}{3+h^2}-\frac13
```

follow from the convexity calculation in [the digit estimates](PATH.md) and the Taylor expansion, taking limits at zero. When the bound $`2S\ge Jnb`$ applies we have $`v_n\ge Jb`$. Together these give $`v_n\ge5200`$ throughout the negative range (for $`3\le h\le10`$ also use $`a\le10/n`$) and $`v_n\ge1`$ in every row. In the rows with $`J=1/3`$ use $`\eta^2\ge 2(9+4/v_n)/(nJ)`$ with the small-$`h`$ estimate. Elsewhere use $`H^2/S\le2(9+4/b)/(nJ)`$ to obtain the indicated $`\eta`$.

For parity, stop the right-to-left exposure when the remainder has either 24 or 25 vertices. Its matching law is that of a fresh path on that many vertices. On $`-1/80\le s\le.02`$ both such paths give probability at least $`.47`$ to either parity. This small polynomial check is included in `parity` in [the script](check_inversion_bounds.py). Indeed the signed sum is $`F_j(-z)`$, so it suffices to check

```math
 3 F_j(z)\pm50 F_j(-z)\gt 0\qquad (j=24,25).
```

For $`1\le z\le41/40`$ substitute $`z=1+x`$. For $`40/41\le z\le1`$ use the reversed polynomial at $`1/z=1+x`$, with a possible sign absorbed by $`\pm`$. Each step of Horner evaluation with constant term $`c`$ and lower bound $`m`$ on the remaining polynomial gives the new lower bound $`c+\min(0,m)/40`$. This covers the required tilts. At larger positive tilts stop at two or three vertices. From $`F_2=1+z`$ and $`F_3=1+2z+z^3`$ we may take $`p=1/(1+2z+z^3)`$ or any smaller bound.

## Expected number of uncovered vertices

Let $`g_j=\sqrt{1/j+c}`$ where $`c=0`$ for $`s\ge0`$ and $`c=2\sinh a`$ for $`s\lt 0`$. The right-to-left probabilities in [the path model](PATH.md) satisfy $`q_j\le g_j`$. This follows from $`q_j\le1/\sqrt{1+w_{j-1}}`$. For $`s\ge0`$ we have $`w_{j-1}\ge j-1`$, and otherwise

```math
 w_{j-1}=\frac{1-e^{-2a(j-1)}}{c}
 \ge\frac{j-1}{1+(j-1)c},
```

using $`e^{2a}\ge1+c`$. We record a useful averaging inequality. For nonnegative nondecreasing $`d_j`$,

```math
 2\sum_j d_jP_j\le\sum_j d_j(g_j+g_j^2)+g_1 d_n.
```

Indeed $`P_j=r_j q_j`$ with $`r_j`$ the probability of reaching $`j`$. For a fixed matching, twice the sum of $`d_jg_j`$ over reached vertices exceeds the sum over all vertices by at most the sum over uncovered vertices plus $`g_1(d_n-d_1)`$. On a pair $`j-1,j`$ the excess is bounded by $`g_1(d_j-d_{j-1})`$ since $`g`$ decreases. Take expectations and use $`P_j\le g_j`$ for the extra sum. When $`d_j=1`$ the last error vanishes.

Put $`G=(1+\log n)/n+c`$. With $`d_j=1`$ this gives $`\mathbb Ef/n\le(\sqrt G+G)/2`$ by Cauchy–Schwarz. When $`s\ge0`$ use $`\sum j^{-1/2}\le2\sqrt n`$ instead to get $`\mathbb Ef/n\le1/\sqrt n+(1+\log n)/(2n)`$. In the three negative rows use respectively $`c\le6.001/n,\ 20.001/n,\ .02501`$. These bounds prove the column $`\mu`$.

## Movement of the means at nonpositive tilt

By the variance estimate for uncovered vertices,

```math
 \mathop{\mathrm{Var}}A_T\le\tfrac12\sum_j(a_j+1)^2 P_j.
```

In the first row use $`a_j^2\le3v_j+1`$. In fact the digit probabilities on consecutive odd integers are nonincreasing, hence are a mixture of uniform laws on initial segments by taking successive differences. The uniform law of length $`l`$ has second moment $`(4l^2-1)/3`$ and mean $`l`$. Taking the mixture and using Jensen proves the inequality. Thus $`(a_j+1)^2\le3.1v_j+36`$, by $`2a_j\le .03a_j^2+1/.03`$. Apply the averaging inequality with $`d_j=v_j`$. Since $`g_j+g_j^2`$ is decreasing, its average weighted by the increasing $`v_j`$ is at most its ordinary average. This yields

```math
 \frac{\mathop{\mathrm{Var}} A_T}{S}
 \le 3.1\left(\mu+\frac{g_1}{2nJ}\right)
 +\frac{36\mu}{Jv_n}\lt .105.
```

Here $`g_1\le1.001`$ for this row. For the other two negative rows, $`a_j\le\coth a`$ gives immediately

```math
 \frac{\mathop{\mathrm{Var}} A_T}{S}
 \le \frac{(1+\coth a)^2\mu}{Jb}
 =\frac{e^{2a}\mu}{J},
```

as required.

## Movement of the means at nonnegative tilt

By [the path variance bound](PATH.md),

```math
 \mathop{\mathrm{Var}}A_T\le\tfrac12\sum_j a_j^2 q_j,\qquad
 q_j\le\frac{e^s}{\sqrt{w_j}}=
 e^s\sqrt B\,j^{-1/2}\sqrt{\frac{2sj}{e^{2sj}-1}}.
```

Indeed $`w_j=z+z^2w_{j-1}\le z^2(1+w_{j-1})`$. Take continuous limits at zero.

First suppose $`h\ge8`$. Use $`a_j\le2j`$ and $`(1-e^{-2x})^{-1/2}\le 1+(2x)^{-1/2}`$. We have

```math
 \sum_{j\ge1}j e^{-sj}\le1/s^2,\qquad
 \sum_{j\ge1}j^2 e^{-sj}\le2/s^3.
```

Indeed with $`x=s/2`$ the sums are $`1/(4\sinh^2 x)`$ and $`\cosh x/(4\sinh^3 x)`$. The latter bound follows from $`\sinh^3 x\ge x^3\cosh x`$. To check this, the logarithmic derivative of the ratio on the left to the right has the sign of $`x(2+\cosh(2x))-3\sinh(2x)/2`$, which has nonnegative Taylor coefficients. Using Cauchy–Schwarz for the sum weighted by $`j^{3/2}`$ now gives

```math
 \sum_{j\ge1}\frac{j^2 e^{-sj}}{\sqrt{1-e^{-2sj}}}\le3/s^3,
 \qquad
 \frac{\mathop{\mathrm{Var}} A_T}{S}
 \le\frac{12\sqrt2 e^s B^{5/2}}{J\sqrt{hn}}.
```

Insert the respective upper endpoints of the last three rows in the numerator, and $`h\ge8,\ .02n,\ .1n`$ respectively in the denominator. The results are below $`.122,\ .034,\ .033`$.

Here are the details for $`0\le h\le8`$. We bound the two sums by elementary functions on a fixed grid. Write

```math
 E(t)=\sum_{m=0}^{18}\frac{(2t)^m}{(m+1)!},\qquad
 T(t)=\frac{1/3+2t^2/45}{1+t^2/3+2t^4/45}.
```

The estimates we need are

```math
 q_j\le\frac{1.003}{\sqrt{jE(sj)}},\qquad
 a_j\le j(1+\min(sj/3,1)),\qquad
 v_j\ge j^2 T(sj)-1/3.
```

The first follows by truncating the exponential from below and using $`s\le8/4096`$. The second follows by integrating the variance bound $`v_j\le(j^2-1)/3`$ from zero. For the last use $`b\ge1/s^2-1/3`$ and $`\sinh^2 t\ge t^2(1+t^2/3+2t^4/45)`$. The function $`T`$ is decreasing by differentiation.

Partition $`[0,8]`$ in steps of $`1/8`$, say $`l\le h\le r'`$. Write each normalized sum as an integral on $`[0,1]`$ of the corresponding step function with $`j=\lceil n y'\rceil`$ at $`y'`$. On $`y\le y'\le y+1/160`$ put $`x=y+1/160+1/4096`$. Then $`y\le j/n\le x`$ except possibly at the irrelevant point zero. Summing over $`y=0,1/160,\ldots,159/160`$ gives

```math
 \frac{2\mathop{\mathrm{Var}}A_T}{n^{5/2}}
 \le\frac{1.003}{160}\sum_y
 \sqrt{\frac{x^3}{E(ly)}}(1+\min(r'x/3,1))^2,
```

```math
 \frac{2S}{n^3}\ge
 \frac1{160}\sum_y y^2 T(r'x)-\frac{1}{3\cdot4096^2}.
```

The first bound divided by 64 times the second is below $`.110`$ on each of the 64 intervals. The function `central_quadrature` of [the rational checker](check_inversion_bounds.py) verifies this with integer square roots and outward rounding. This proves the last outstanding entry of the table.
