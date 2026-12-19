# The two width estimates for the middle interval

Use [the outer integral notation](FREQUENCIES.md). Here we prove the direct bound for $`p=L/n\ge0.78`$ at all outer angles, and the moderate-angle bound for $`p\le0.04`$. The common tool is the coefficient formula for a Gaussian binomial.

## Coefficient estimate

Take a Gaussian binomial of size $`M`$, choosing $`a`$ objects. Write $`v=a/M`$, $`H(v)=-v\log v-(1-v)\log(1-v)`$. Let $`G(q)={M\brack a}_q`$ and $`w=\tau-\mathrm i\theta`$. For $`A\gt0`$ we have

```math
 \frac{|e^{a(M-a)w/2}G(e^{-w})|}{\binom Ma}
 \le
 \frac{(1+2AC+A^2 E)^{M/2}}{\binom Ma A^a},
 \tag{W1}
```

where

```math
 C=\frac{|\sinh(Mw/2)|}{M|\sinh(w/2)|},\qquad
 E=\frac{\sinh(M\tau)}{M\tau}.
```

By multiplying the factors or using the finite binomial theorem for Gaussian coefficients, the centered polynomial in the numerator is

```math
 [u^a]\prod_{j=1}^{M}(1+u e^{(j-(M+1)/2)w}).
```

Use Cauchy's coefficient formula with $`|u|=A`$. The arithmetic mean of the squared moduli of the factors is at most $`1+2AC+A^2 E`$ by geometric summation and $`\sinh\tau\ge\tau`$. This proves (W1). The left side also bounds $`|G(e^{-w})|/G(e^{-\tau})`$ by symmetry and positivity of the coefficients. We use the elementary Stirling bounds

```math
 \log\binom Ma\ge M H(v)-\tfrac12\log(2\pi a(1-v))
 -\frac1{12a}-\frac1{12(M-a)} .
 \tag{W2}
```

## A long first row

Let $`p\ge0.78`$ and write $`q=1-p=m/n`$ in this section only. Use $`\tau=1/n`$, $`M=n`$ and $`a=m`$ in (W1). By the comparison before normalization in (F1), for any $`0\le nt\le0.85`$,

```math
 |\phi_t(\theta)|\le
 \frac{|e^{Dw/2}F(e^{-w})|}{F(1)} .
```

Apply (F5), taking centered ratios throughout. The lower diagram contributes at most $`\exp(m q^2/72)`$ by nonnegative coefficients and the variance bound at its own size. For one exchanged pair $`b\le L\lt a'`$ the factor is at most

```math
 \frac{a'|\sinh(bw/2)|}{b|\sinh(a'w/2)|}
 \le\frac{2\cosh(p/2)}{b/n}.
```

The first inequality here uses $`|\sinh(a'w/2)|\ge\sinh(a'\tau/2)\ge a'\tau/2`$. For $`b=L+i-\nu_i`$ we have $`b/n\ge1-2q`$. Thus the total log cost of the pairs is at most

```math
 \sqrt m\,R(q)+\sum_{i\le d}\log(L/b)
 \le\sqrt m\,R(q)+0.4,\qquad
 R(q)=\log\frac{2\cosh((1-q)/2)}{1-q}.
 \tag{W3}
```

Indeed $`d\le\sqrt m`$, and $`\sum\log(L/b)\le m/((1-2q)n)\le0.22/0.56\lt0.4`$. We leave the common factor $`e^{0.4}\lt1.5`$ outside the numerical integration.

Set $`A=\gamma q`$. After this common factor is removed, (W1)–(W3) bound the modulus by $`e^{-m J}`$, where

```math
 \begin{aligned}
 J={}&-\frac{1-q}{q}\log(1-q)+\log\gamma
 -\frac{\log(1+2\gamma C q+1.176\gamma^2q^2)}{2q}
 \\ &-\frac{\log(2\pi m)/2+0.12/m}{m}
 -\frac{R(q)}{\sqrt m}-\frac{q^2}{72}.
 \end{aligned}
 \tag{W4}
```

Here $`E=\sinh(1)\lt1.176`$, and $`(1+m/(n-m))/12\lt0.12`$.

### Interval computation

In `thin_angles` use $`\gamma=2`$. For $`x=n\theta\ge6.28`$ we have $`C\le0.27`$. For $`x\le8.5`$ use

```math
 C\le\frac{\sqrt{\sinh^2(1/2)+\sin^2(x/2)}}{\sqrt{1/4+0.999^2 x^2/4}},
```

since $`n\ge27/0.22`$ and $`\sin(x/(2n))/(x/(2n))\gt0.999`$. The program checks intervals of length $`0.01`$. For any $`x\ge x_0`$ use also

```math
 C\le\frac{\cosh(1/2)}{N\sin(x_0/(2N))},\qquad N=27/q_+,
```

where $`q_+`$ is the upper endpoint of the range and $`x_0\le120`$. This follows by monotonicity in the angle of the denominator up to $`\pi`$ and by the sinc bound at $`x_0/(2N)`$. In particular $`x_0=8.5`$ gives the claim for the rest.

Use the smaller of these applicable bounds for $`C`$. Evaluate (W4) at $`q=q_+`$ and $`m=27`$ for a lower bound on $`J`$. In fact $`-(1-q)\log(1-q)/q`$ decreases, $`R(q)`$ increases and the losses depending on $`m`$ decrease. For $`u=2\gamma C`$ and $`v=1.176\gamma^2`$ the function $`\log(1+uq+vq^2)`$ is convex up to $`q_+`$, since the program checks $`2v\gt u^2+2uvq_++2v^2 q_+^2`$. Its ratio to $`q`$ thus increases.

The $`q`$ intervals have endpoints $`0,0.02,0.05,0.10,0.15,0.185,0.205,0.22`$. Partition the $`x`$ axis at $`6.28,10,14,20,30,45,60,90,120`$ and end at $`\pi m/q_-`$ for positive lower endpoint $`q_-`$. Use the weight $`x^2`$, (M2) and $`0.8(m/12)^{3/2}`$ for the prefactor in (M3). The program verifies $`27J\gt5`$, so the bounds decrease from $`m=27`$. For the last interval put $`Y=\pi m/q_-`$. The logarithmic derivative with respect to $`m`$ of $`m^{3/2}(Y^3-120^3)`$, multiplied by $`m`$, is $`1.5+3/(1-(120/Y)^3)\lt5`$ since $`120/Y\lt0.30`$. This verifies monotonicity with the fixed lower endpoint as well.

For $`0\lt q\le0.02`$ and $`x\ge120`$ take instead

```math
 T=\min(x/120,\sqrt{0.02/q}),\qquad \gamma=2T .
```

We have $`C\le3.55/x`$ using $`\sin(\theta/2)\ge\theta/\pi`$. Thus $`\gamma C\le2(3.55)/120`$ and $`\gamma^2q\le4(0.02)`$. Use $`\log(1+z)\le z`$ in (W4), and $`-(1-q)\log(1-q)/q\ge1-q`$. The resulting bound is $`J\ge1.25+\log T`$. Now

```math
 \int_{120}^{\pi m/q}x^2 T^{-m}\,dx
 \le\frac{120^3}{m-3}+\frac{(\pi m/0.02)^3}{3}
```

by bounding the maximum by the sum and using $`m/2\ge3`$. Again the full bound decreases from $`m=27`$.

The checker verifies that the sum in every $`q`$ range is below $`0.06`$. Multiplying by the common factor in (W3) gives (M3) with bound $`0.09`$.

## Short rows and columns

Let $`p\le0.04`$ and $`6.28\le x\le1.74\sqrt n`$. In particular $`n\ge625`$. Use $`s=0.85`$, $`\tau=s/n`$. The required bounds in [the table](FREQUENCIES.md), divided by $`n`$, are below $`0.05`$. When $`x\le20`$, (M2) gives

```math
 \frac{\theta^2}{n}\sum h^2\le
 20^2\left(\frac{0.04^2}3+\frac4{3\cdot625}+\frac1{3\cdot625^2}\right)\lt5.4^2/20 .
```

Hence (F4) gives the claim since $`K_x\gt2`$.

Suppose $`x\gt20`$. Use the following deletion process. Denote the current size by $`M`$, the longest line by $`a`$, and set $`P=a/n`$ with the **original** $`n`$ in the denominator. Stop once $`M\le0.9n`$. Before then, also stop if either $`a\le3\sqrt n`$ or $`a\theta\le4.5`$. In this latter stopping case, applying (M2) to the current diagram as a sum-of-squares estimate gives

```math
 \frac{\theta^2}M\sum_{h\ \mathrm{current}}h^2
 \le \frac{(a\theta)^2}3+\theta^2(4M/3+1/3)
 \le 1.74^2(13/3+1/1875)\lt5.4^2/2 .
```

Thus its hook sum of $`R_h`$ is at least $`M K_x/2`$. Subtract at most $`1.48n`$ for the sum over integers by (F4), which holds also for the shorter sum through $`M`$ at the original angle and tilt. If no deletion occurred we have $`M=n`$ and $`K_x\ge K_{20}`$. Otherwise even the first deletion required $`x\gt4.5/0.04\gt112`$, so $`M K_x/2\ge0.45 n K_{112}`$. Either gives more than $`0.05n`$ after the cost $`s^2n/72`$, and the deletions only help by the claim below.

If no stopping condition holds, transpose as necessary and delete the first row. We claim that each deletion reduces the negative log modulus at the **same** tilt and angle by at least $`0.2a`$. For this claim $`a\gt3\sqrt n`$, $`P\le0.04`$ and $`n\gt5625`$. In (W1) we have $`v=a/M\le2/45`$, $`E\lt1.126`$ and

```math
 C\le\frac{2\cosh(s/2)v}{0.999\cdot4.5}\lt0.49v
```

by $`a\theta\gt4.5`$ and $`\sin(\theta/2)/(\theta/2)\gt0.999`$. Take $`A=0.8\sqrt v`$. The negative log modulus of the Gaussian term in (F6), divided by $`a`$, is at least

```math
 \tfrac12\log(1/v)+1-v+\log(0.8)-0.8\cdot0.49\sqrt v
 -1.126\cdot0.8^2/2
 -\frac{\log(2\pi a)/2+0.12/a}a
 \ge\tfrac12\log(1/P)+0.2
```

by (W1), (W2), $`a\gt225`$ and $`v\le P/0.9`$.

For the subtractions in (F6) repeat the endpoint interpolation of (F7), now scaling the argument of the log coth to the original size, so write $`M_0=\log\coth(sP/3)`$ to avoid confusion with the current size. At the lower endpoint $`\nu_i=d`$ the remaining length is at least $`a-d\ge2a/3`$. At the upper endpoint $`\nu_i=a`$ the cost is at most $`\log(1+2n/s)`$. Put $`w=d/\sqrt n`$. The loss divided by $`a`$ is at most

```math
 \frac{wM_0}3 + \frac{1-w^2}6
      \left(\log(1+18/(sP^2))-M_0\right).
```

Indeed the second coefficient before bounding is at most $`n(1-w^2)/((a-\sqrt n)a)`$. Use $`n\ge9/P^2`$ and the decrease of $`(\log(1+2n/s)-M_0)/n`$ in this range. The parenthesis at the lower endpoint is greater than one, using $`M_0\le\log(3.58/P)`$.

By $`1\le u\coth u\le1+u^2/3`$,

```math
 \log(3/(sP))\le M_0\le\log(3.58/P),
 \qquad
 \log(1+18/(sP^2))-2M_0\lt0.54 .
```

Since $`2w+1-w^2\le2`$, the loss divided by $`a`$ is at most $`M_0/3+0.09`$. The difference from the Gaussian bound exceeds $`0.2`$, proving the deletion claim.

Finally, if $`M\le0.9n`$, at least $`0.1n`$ cells were deleted and the remaining negative log modulus is nonnegative by coefficient positivity. Thus $`B/n\ge0.02-s^2/72\gt0.009`$ by (F1), and this suffices at $`n\gt5625`$ by `constants`. The other stopping case was handled above.

[Outer estimates](FREQUENCIES.md) · [Middle interval](MIDDLE.md) · [Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709)
