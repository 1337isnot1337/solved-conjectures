# Major-index polynomials of rectangular tableaux

**Proposed computer-assisted proof of [Billey–Konvalinka–Swanson 8.3(1)](https://arxiv.org/pdf/1905.00975#page=25).** Let $`\lambda`$ be any rectangle with both dimensions at least two and more than 30 cells. On standard Young tableaux of this shape, the major index sums the labels $`i`$ for which $`i+1`$ lies in a lower row. Subtract its minimum $`\sum_i(i-1)\lambda_i`$ and let $`f_k`$ count tableaux at the shifted value $`k`$.

**Theorem.** If $`D`$ is the maximum shifted value then

```math
 f_k=f_{D-k},\qquad
 f_0=1,\quad f_1=0,\quad f_2=1,\qquad
 f_{k-1}\le f_k\quad(2\le k\le\lfloor D/2\rfloor).
```

This is near unimodality with the one-unit dip at the first step. It rules out ordinary unimodality. The proof also covers the two-row MacMahon $`q`$-Catalan polynomials of index at least 16. See [sources, scope and verification](RECTANGLE-AUDIT.md).

We test consecutive differences by extracting coefficients on a circle of radius chosen separately for each difference. Centering the tilted distribution at the **half-integer** between the two degrees keeps the integrand useful even for the comparison at the exact middle. When the tilt grows, the effective number of factors can be much smaller than the area. Two estimates using the grid of remaining hooks handle this change of scale.

## The polynomial

Write $`d\le L`$ for the dimensions, $`n=dL`$, and $`D=n(d-1)(L-1)/2`$. By [Stanley’s hook formula](https://arxiv.org/pdf/1905.00975#page=3) the shifted polynomial is

```math
 F(q)=\sum_{k=0}^D f_k q^k
 =\frac{\prod_{j=1}^n(1-q^j)}
        {\prod_{i=1}^d\prod_{j=1}^L(1-q^{i+j-1})}
 =\frac{\prod_{a=L+d}^{n}(1-q^a)}
        {\prod_{i=1}^{d-1}\prod_{j=1}^{L-1}(1-q^{i+j})}.
 \tag{R1}
```

This also gives symmetry and the degree. Use $`h`$ for the full hook multiset $`i+j-1`$, and $`b`$ for the remaining multiset $`i+j`$ after canceling one of each exponent from 1 through $`L+d-1`$. Thus $`b\lt a`$ for all remaining denominators and numerators.

Through degree $`L`$ the series equals $`\prod_{j=2}^L(1-q^j)^{1-\min(j,d)}`$. It starts with $`1,0,1`$. At each weight at least two we can increase one largest part of a colored partition by one, keeping its color and choosing the lowest color among tied largest parts. The target has a unique largest part and allows that color, so this injects into the next weight through $`L`$. This proves the initial comparisons.

## Finite range

For $`31\le n\le1023`$, [the exact checker](check_rectangles.cpp) verifies all 200,505,153 comparisons $`f_k\ge f_{k-1}`$ for $`2\le k\le\lfloor D/2\rfloor`$ on 2,590 rectangles up to transposition. Compile and run with GCC and the GMP development package.

```sh
g++ -std=c++17 -O3 -ftrapv check_rectangles.cpp -lgmpxx -lgmp -o check_rectangles
./check_rectangles
```

For each fixed $`d`$ the code starts at width one with the polynomial one. Appending a column multiplies the previous polynomial by

```math
 \prod_{i=1}^d\frac{1-q^{n-d+i}}{1-q^{L-1+i}}
```

by (R1). Restore the previous coefficients from symmetry, padding with zeros as needed, and truncate through the new midpoint. For a numerator factor update coefficients downwards by subtraction. For the reciprocal of a denominator factor update upwards by addition. Every intermediate polynomial calculation uses arbitrary precision integers. As a consistency check the code recovers the sum of coefficients by symmetry at every width and compares it with the product formula at one.

## Positive tilt

Now let $`n\ge1024`$ and $`2\le k\le\lfloor D/2\rfloor`$. We shall test the **first** difference. With $`t\gt0`$ and $`r=e^{-t}`$ put probability $`f_jr^j/F(r)`$ at each $`j`$. Choose $`t`$ uniquely so that the mean is $`k-1/2`$. This is possible since the mean starts at $`D/2`$ at zero and decreases to zero, with derivative minus the positive variance $`V=\sigma^2`$. Define

```math
 s=nt,\quad
 \phi(\theta)=e^{-\mathrm i(k-1/2)\theta}\frac{F(re^{\mathrm i\theta})}{F(r)},\quad
 M(\theta)=\cos(\theta/2)-\mathrm i\coth(t/2)\sin(\theta/2).
```

The half-integral centering makes $`M\phi`$ entire and $`2\pi`$-periodic, with

```math
 M(\theta)\phi(\theta)=
 \frac{e^{-\mathrm i k\theta}(1-re^{\mathrm i\theta})F(re^{\mathrm i\theta})}
      {(1-r)F(r)}.
```

Consequently the sign of $`f_k-f_{k-1}`$ is the sign of

```math
 \mathcal I=\frac{\sigma}{\sqrt{2\pi}}\int_{-\pi}^{\pi}
       M(\theta)\phi(\theta)\,d\theta.
 \tag{R2}
```

* [Central range](CENTRAL-ARCS.md), with [outer arc estimates](OUTER-ARCS.md). If $`s\le8`$ we obtain $`\mathcal I\gt0`$. This step uses [interval arithmetic](check_center.py).
* [Remaining tilts](TAILS.md). For $`s\gt8`$ only $`k\gt L`$ needs attention. For the largest tilts an [exact prefix calculation](check_prefix.cpp) suffices. In the remaining range $`\mathcal I\gt0`$ follows by combining a small-angle estimate with bounds for [short rows](SHORT-ROWS.md) when $`Lt\le4`$ or [long rows](LONG-ROWS.md) when $`Lt\ge4`$. The former uses [a second interval calculation](check_tail.py).

This covers every comparison in the theorem. The only computation required is in the four linked programs. [The audit](RECTANGLE-AUDIT.md) gives the reproduction commands and the counts checked.

[Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709) · [Overview](README.md)
