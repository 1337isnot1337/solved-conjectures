# A wider interval of strict increase

**Proposed computer-assisted theorem towards [Billey–Konvalinka–Swanson 8.1](https://arxiv.org/pdf/1905.00975#page=24).** In [the notation for the middle interval](MIDDLE.md), put $`s=nt`$ for the positive tilt with mean $`k-1/2`$. For every straight diagram, rectangular or otherwise, we have

```math
 n\ge79,\qquad m\ge27,\qquad 1\le k\le\lfloor D/2\rfloor,\qquad
 s\le5
 \quad\Longrightarrow\quad f_{k-1}\lt f_k .
 \tag{B5}
```

In particular the conclusion holds whenever

```math
 \delta=(D+1)/2-k\le \frac{60}{17}\frac{V_0}{n}.
```

This increases the factor $`0.83`$ by more than four. For $`s\le0.85`$ use [the earlier proof](MIDDLE.md). The [initial interval](EARLY.md) and this theorem still leave comparisons open.

## Paired zeros and a moment bound

Use the zeros $`\mathrm i\alpha`$, including translates, from [the partial fractions](CENTRAL-ARCS.md). Give $`r=1/(n\alpha)^2`$ probability proportional to $`r`$ over the positive $`\alpha`$ with multiplicities. We write $`\mathbb E`$ for this expectation. We have

```math
 0\lt r\le1/(4\pi^2),\quad
 \sum_{\alpha\gt0} r=V_0/(2n^2),\quad
 \mathbb E r=\frac{\sum j^4-\sum h^4}
 {60n^2(\sum j^2-\sum h^2)}\le\frac1{60}.
 \tag{B6}
```

The sums are over $`1\le j\le n`$ and the hooks respectively. Indeed the fourth coefficient of $`-\log\phi_0(\theta)`$ is $`\sum_{\alpha\gt0}\alpha^{-4}/2`$ by paired zeros, and $`(\sum j^4-\sum h^4)/2880`$ by the sine product for the hook formula. The sums converge absolutely near zero.

To check the inequality, let $`p=L/n`$. For $`p\le1/2`$ the second-moment difference is at least $`n^3(1/4-5/(4n))`$ by the proof of [(M2)](MIDDLE.md), and $`\sum j^4\le n^5(1/5+1/n)`$ by integral comparison. For $`p\ge1/2`$ the same proof gives a lower bound $`mn^2(p-1/n)`$ for the second-moment difference. First-row hooks dominate $`1,\ldots,L`$, so the fourth-moment difference divided by $`mn^4`$ is at most

```math
 \frac{1+p+p^2+p^3+p^4}{5}+\frac2n
 \le 1-\frac{49}{40}(1-p)+\frac2n
 \le p-1/n.
```

For the first bound compare right-endpoint values of $`u^4`$ to their averages on the mesh of step $`1/n`$ from $`p`$ to one, using derivative at most four. Then use the chord from $`1/2`$ to one and $`n(1-p)=m\ge27`$.

The partial fractions give

```math
 \delta=tV_0\mathbb E(1+s^2r)^{-1},\qquad
 V=V(t)=V_0\mathbb E f(s^2r),\qquad
 f(u)=\frac{1-u}{(1+u)^2}.
```

At $`s=5`$ Jensen's inequality gives displacement at least $`5V_0/(n(1+25/60))`$, proving the stated sufficient condition by strict monotonicity in $`t`$. For $`s\le5`$ we have $`0\le s^2r\lt0.64`$ and $`f`$ is decreasing and convex on this interval, so

```math
 V/V_0\ge f(s^2/60),\qquad
 \sigma/n\ge\sqrt{1.4 f(s^2/60)},\qquad \sigma=\sqrt V .
 \tag{B7}
```

Here we used (M2).

## The part of the integral up to the first possible zero angle

We use [the half-step integral (R2)](RECTANGLES.md). With $`x=n\theta`$, $`w=\sigma\theta`$, $`J=\Im\log\phi_t(\theta)`$ and $`\Gamma=-\log|\phi_t(\theta)|`$, the quantity whose positivity suffices is

```math
 \sqrt{2/\pi}\int_0^{\pi\sigma}\Re(M\phi_t)\,dw,\qquad
 M=\cos(\theta/2)-\mathrm i\coth(t/2)\sin(\theta/2).
```

We give the estimates for $`0\le x\le6.28`$ and $`0.85\le s\le5`$. For each positive zero angle put

```math
 y=\frac{x^2r}{1+s^2r}\le Y=\frac{x^2}{4\pi^2+s^2}\lt1,\quad
 b=\frac{2sxr}{1+s^2r},\quad
 a=\frac{1-s^2r}{1+s^2r},\quad
 c=\frac{4s^2r}{1+s^2r}\lt1.6 .
```

The contributions of the two opposite zeros to $`\Gamma`$ and $`-J`$ are

```math
 -\tfrac12\log(1-2ay+y^2),\qquad
 \arctan\frac{b}{1-y}-b.
```

Indeed the paired factor has ratio $`1-y-\mathrm i b`$ and $`b^2=cy`$. Subtract the linear term of its phase for centering. These formulas use the continuous log from zero.

We claim

```math
 \frac{w^2}2\left(1-\frac{x^2}{2(60-s^2)}\right)
 \le \Gamma\le\frac{w^2}{2(1-Y)} .
 \tag{B8}
```

The upper bound follows by convexity of the individual expression in $`a\in[0,1]`$. At zero it is nonpositive, and at one it is $`-\log(1-y)\le y/(1-Y)`$. Sum using $`\sum ay=w^2/2`$. For the lower bound use $`ay-y^2/2`$ for each term. By increasing concavity of $`r/(1+s^2r)^2`$ on the available range and (B6)–(B7),

```math
 \frac{\sum y^2}{w^2}=\frac{x^2 V_0}{2V}
 \mathbb E\frac{r}{(1+s^2r)^2}\le\frac{x^2}{2(60-s^2)}
```

for $`w\gt0`$. All bounds extend to zero by continuity.

## The phase

Each contribution to $`-J`$ is nonnegative. Differentiate in $`y`$ holding $`c`$ fixed with $`b=\sqrt{cy}`$. The derivative has the sign of $`3-c-y`$. For an upper bound use

```math
 z-\arctan z=\int_0^z\frac{u^2}{1+u^2}\,du
 \ge\frac{z^3}{3(1+3z^2/5)}\qquad(z\ge0)
```

by Jensen's inequality with density proportional to $`u^2`$. Set $`z=b/(1-y)`$. Since $`(1-y)^2+3cy/5\le1`$, the individual phase loss is at most

```math
 \frac{by}{1-y}\left(1-\frac{c}{3((1-y)^2+3cy/5)}\right)
 \le\frac{by}{1-Y}(1-c/3).
```

Define $`h_s(r)=r(1-s^2r/3)/(1+s^2r)^3`$. Summing yields

```math
 |J|\le\frac{w^2sx}{1-Y}\frac{V_0}{V}\mathbb E h_s(r).
 \tag{B9}
```

If $`l\le s`$ then $`h_s(r)\le h_l(r)`$. To take the expectation, $`u(1-u/3)/(1+u)^3`$ is concave for $`0\le u\le0.64`$ and attains its maximum there at $`4-\sqrt{13}`$. Its first derivative has numerator $`1-8u/3+u^2/3`$ over $`(1+u)^4`$. Thus (B6) gives

```math
 \mathbb E h_s(r)\le h_l\left(\min(1/60,(4-\sqrt{13})/l^2)\right).
```

## Integrating the estimates

In [the checker](check_band.py) the routines `central` and `core` use $`l\le s\le S`$ in steps of $`1/4`$ beginning at $`0.85`$ and ending at five, shortening the last step. Put $`g=\sqrt{1.4 f(S^2/60)}`$. For $`w\in[A,B]`$ within the arc the upper bounds are

```math
 x\le x_*=\min(6.28,B/g),\qquad
 Y\le Y_*=\frac{x_*^2}{4\pi^2+l^2}.
```

Take $`P`$ to be the bound (B9) using these upper bounds, $`B,S`$, the last estimate for the expectation and $`1/f(S^2/60)`$ in place of $`V_0/V`$. Then

```math
 e^\Gamma\Re(M\phi_t)\ge
 \max\left(-\sqrt{1+(x_*/l)^2},
 1-\frac{x_*^2}{8\cdot79^2}-\frac{P^2}2-1.001(x_*/l)P\right).
```

This uses $`|M|^2=1+\sin^2(\theta/2)/\sinh^2(t/2)`$, $`1-\cos u\le u^2/2`$ and $`(t/2)\coth(t/2)\le1+t^2/12`$.

Divide $`[0,8]`$ into 400 equal pieces. Use the positive lower bound only if $`B\le6.28g`$, which ensures the whole piece lies in the arc. In that case bound $`\Gamma`$ from above by $`B^2/(2(1-Y_*))`$. Otherwise take the minimum with zero and use the lower bound in (B8) with $`A,x_*,S`$. This works also on pieces only partially included or entirely outside. For $`w\ge8`$ still in the arc we use the absolute loss at most

```math
 \sqrt{1+(6.28/l)^2}\frac{e^{-64d}}{16d},\qquad
 d=\frac12\left(1-\frac{6.28^2}{2(60-S^2)}\right)
```

before the factor $`\sqrt{2/\pi}`$, by Gaussian tail integration. The program verifies a contribution **above 0.60** after that factor in every case.

The [outer estimates](BAND-OUTER.md) and [two extreme cases](BAND-WIDTHS.md) give total remaining absolute loss below $`0.58`$. This proves (B5).

## Verification

With Python 3.12, `python-flint==0.9.0` and assertions enabled, run

```sh
python3 check_band.py
```

At 80-bit precision the checker passed on 1,839 boxes for moderate angles, 131 for the large-angle hook bounds and 527 for the large-angle Gaussian bounds. The count refers to accepted pieces in the final subdivisions. The inner calculation used 400 pieces in each tilt interval. For an additional author check I used 160 bits, 1,200 inner pieces, at least five bisections in the moderate-angle recursion and at least four on the angle at large frequencies. It passed with counts 1,902, 580 and 2,784 respectively. These are author computations. No independent mathematical review or Lean verification.

[Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709) · [Overview](README.md)
