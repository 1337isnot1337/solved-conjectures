# A uniform Fourier tail for signed involution classes

We prove (3) of the [main proof](PROOF.md). Let $`n\ge110`$,
$`p=m+\min(a,b)\ge14`$. Use reversal to take $`a\ge b`$. Write

```math
 s=a+b,\quad x=n\theta,\quad v=\frac{V}{n^2},\quad
 T=\frac{29}{10},\qquad
 J=\frac{v^{3/2}}{\pi}\int_{4/\sqrt v}^{n\pi}x^2|\psi(x/n)|\,dx .
```

The target is $`J\lt .078`$. Here $`\psi`$ is the centered characteristic
function. We use two sources of decay. Each domino in the
[tiling formula (2)](CLASS.md) supplies a uniform interval, and
conditional on the tiling the negative fixed points form a uniform
subset of the singleton positions.

First, the [variance formula](CLASS.md) implies

```math
 \frac p{24}\le v\le\frac p4.
\tag{F1}
```

For the upper bound the two brackets in $`180V`$ are at most
$`40n^2+8n`$ and $`15n+15`$, respectively. For the lower bound use
$`d=a-b`$ and the cubic $`W_3`$ in [the moment argument](MOMENTS.md).
Every coefficient of $`W_3-(75/2)(m+b)(2m+2b+d)^2`$ is nonnegative
and its $`m^3`$ coefficient is 250. The only negative lower-order
term in $`900V`$ is $`-175m`$, covered by $`250m^3`$ for integer $`m`$.
This proves (F1).

## 1. The domino factor

Give each tiling its probability at $`q=1`$, proportional to the product
of its domino widths. For a domino with larger position $`j`$, write

```math
 H_{2j}(\theta)=\frac{\sin(j\theta)}{2j\sin(\theta/2)},
 \qquad B=\mathbb E_{\rm tiling}\prod_{j\in D}|H_{2j}(\theta)|.
```

Any uniform bound $`C`$ on the modulus of the conditional singleton
characteristic function then gives $`|\psi|\le BC`$ by the triangle
inequality. From the counting argument for (3) of [the class
calculation](CLASS.md),

```math
 B\le\frac{(n-m)!}{n!\sin^m(\theta/2)}
 \le \left(\frac{D(\theta)}{x\sqrt{1-(m-1)/n}}\right)^m
 \le (4.45/x)^m ,
 \qquad D(\theta)=\frac{\theta}{\sin(\theta/2)} .
\tag{F2}
```

Indeed pair the factors of $`n!/(n-m)!`$ from opposite ends.
Their geometric mean is at least $`\sqrt{n(n-m+1)}`$. Use
$`D(\theta)\le\pi`$ for $`0\lt \theta\le\pi`$ and, when convenient,
$`D(\theta)\le2/(1-\theta^2/24)`$ by the sine series.

We also need

```math
 B\le \exp\left(-\frac{m(1-2/n)(6-2m/n)}{90}\min(x,T)^2\right).
\tag{F3}
```

### An interval estimate

Fix $`0\le t\le\theta\le\pi`$ and suppose $`(j+1)t\le T`$.
Then

```math
 |H_{2j}(\theta)|\le e^{-(j^2-1/4)t^2/6}.
```

For $`u=j\theta\lt \pi`$ this follows from [Euler's product](https://dlmf.nist.gov/4.22.E1) for
$`\mathop{\mathrm{sinc}}(u)=\sin(u)/u`$, extended at zero. Namely

```math
 \log\mathop{\mathrm{sinc}}(u)=
 -\sum_{k\ge1}\frac{\zeta(2k)}{k\pi^{2k}}u^{2k}.
```

Subtract the expansion at $`\theta/2`$ and retain only the first
term. The first zero causes no problem.

For $`u\gt \pi`$ we have $`j\ge2`$. Up to $`u=\pi+1`$ use
$`|\sin u|\le u-\pi`$. The ratio
$`(u-\pi)/\sin(u/(2j))`$ is increasing there by concavity of
sine on $`[0,\pi/2]`$. Thereafter use $`|\sin u|\le1`$ and
monotonicity of the denominator. Thus

```math
 |H_{2j}(\theta)|
 \le\frac{1}{2j\sin((\pi+1)/(2j))}
 \le\frac{1}{(\pi+1)(1-.72/j^2)}
 \le\exp(-T^2/6+.88/j^2).
```

For the last step $`e^{T^2/6}\lt \pi+1`$ and
$`-\log(1-z)\le z/(1-z)`$. Finally
$`.88/j^2\le T^2/(6(j+1))`$, so the asserted interval estimate
holds also here.

### Averaging the intervals

Let $`Y`$ be the sum of $`(j^2-1/4)/6`$ over the dominoes in the
tiling and put

```math
 F(m,n)=\frac{m(n-2)(6n-2m)}{90}.
```

For any fixed $`t`$ with $`nt\le T`$ we claim
$`\mathbb E e^{-t^2Y}\le e^{-t^2 F(m,n)}`$. Induct on $`n`$.
There is equality when $`m=0`$. Otherwise the first tile is a singleton
with probability $`1-r`$ and a domino with probability $`r=2m/n`$,
and the residual tiling has the corresponding smaller law. Let
$`h=1/n,\ y=(nt)^2`$. The exponent differences after applying induction
and dividing by the proposed bound are $`y`$ times the following numbers.

```math
\begin{aligned}
 \frac{F(m,n)-F(m,n-1)}{n^2}
 &= \frac{r(12-r-18h)}{180}\le\frac{r(12-r)}{180},
 \\ \frac{F(m,n)-F(m-1,n-2)-((n-1)^2-1/4)/6}{n^2}
 &=\frac{115h^2-64hr-16h-4r^2+40r-36}{360}
 \\ &\le-\frac{(1-r)(9-r)}{90}.
\end{aligned}
```

We used $`r\ge2h`$. An absent singleton term has weight zero.
By convexity in $`y`$, it suffices to check

```math
 (1-r)e^{y r(12-r)/180}+r e^{-y(1-r)(9-r)/90}\le1
```

at $`y=0,T^2`$. At zero this is equality. At $`T^2`$ bound the
first exponential by its series through order five plus twice the term
of order six, since the argument lies in $`[0,1]`$. Bound the second by
its Taylor polynomial through order eight using the sign of the
remainder. Subtract the resulting upper bound from one and divide by
$`r(1-r)`$. The division is exact. After replacing $`r`$ by $`z/(1+z)`$
and multiplying by $`(1+z)^{15}`$, all 16 coefficients are positive.
This is `contraction` in [check_constants.py](check_constants.py).
Continuity includes both endpoints. This proves the claim.
Apply the interval estimate with $`t=\min(\theta,T/n)`$ to get (F3).

## 2. The singleton factor

If $`b=0`$ take $`C=1`$. Otherwise $`s\ge2`$. Write
$`\alpha=b/s,\ \gamma=1-\alpha`$. Suppose $`c\in[0,1]`$ bounds
the magnitude of the average of the singleton phases
$`e^{ij\theta}`$ for all tilings.

### Bounding the mean phase

For $`x\le2\pi`$ use

```math
 c=\frac{\mathop{\mathrm{sinc}}(s\theta/2)}{\mathop{\mathrm{sinc}}(\theta/2)}.
\tag{F4}
```

In fact all consecutive circular gaps among the $`s`$ phases are at
least $`\theta`$. Among such configurations the maximum possible
modulus of the sum is attained by one chain with consecutive gaps
$`\theta`$. To see this, if $`s\theta=2\pi`$ the conclusion is
immediate. Otherwise rotate a maximizing configuration so its sum
is positive real. It maximizes the real part as well. Break the
configuration at each gap strictly larger than $`\theta`$. Each chain
can rotate slightly in either direction while preserving the constraints.
A chain of length $`k`$ contributes
$`\sin(k\theta/2)/\sin(\theta/2)`$ times the cosine of its midpoint
angle to the real part. The factor is positive, so every chain's
midpoint must be at angle zero. Disjoint chains cannot have a common
midpoint. This proves (F4).

For arbitrary $`x`$ one may instead complete the geometric progression
and allow for the $`2m`$ omitted positions, giving

```math
 c=\min\left(1,\frac{2m/n+D(\theta)/x}{1-2m/n}\right).
\tag{F5}
```

### Integrating the coefficient bound

For a radius $`r\gt 0`$ put $`A=1+r^2+2rc`$. In (2) of the class
calculation the singleton coefficient is an elementary symmetric
polynomial divided by $`\binom sb`$, up to a phase. Integrate Cauchy's
formula around the circle of radius $`r`$. The arithmetic-geometric
mean applied to the squared moduli of the factors gives

```math
 C\le\frac{1}{r^b\binom sb}\frac1{2\pi}
      \int_{-\pi}^{\pi}(1+r^2+2rc\cos u)^{s/2}\,du .
```

Here and below $`C`$ can be taken to be the supremum of the conditional
moduli. The calculation first gives the actual magnitude of the mean
phase in place of $`c`$. Increasing to $`c`$ is allowed since the integral
is even and convex as a function of that magnitude, using $`s/2\ge1`$.

Divide the integrand by $`A^{s/2}`$. It is bounded by
$`\exp(-s r c(1-\cos u)/A)`$. Since $`1-\cos u\ge2u^2/\pi^2`$
on this interval, the normalized average is at most
$`\min(1,\sqrt{\pi A/(8s r c)})`$. Omit the square-root bound when
$`c=0`$. [Stirling's inequalities](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2024/02/Stirling-Robbins.pdf#page=2)
$`\sqrt{2\pi k}(k/e)^k\le k!\le\sqrt{2\pi k}(k/e)^k e^{1/(12k)}`$
therefore give

```math
 C\le K\sqrt{b\gamma}\,
 \min\left(1,.627\sqrt{\frac{A}{s r c}}\right)
 \frac{A^{s/2}\alpha^b\gamma^a}{r^b},
\quad K=\begin{cases}2.56&b\ge10,\\3&1\le b\lt 10.\end{cases}
\tag{F6}
```

Indeed $`\sqrt{\pi/8}\lt .627`$ and
$`\sqrt{2\pi}\exp(1/(12a)+1/(12b))\le K`$ since $`a\ge b`$.

Two choices of radius will be useful.

At $`r=\alpha/\gamma`$, $`A=(1-2\alpha\gamma(1-c))/\gamma^2`$.
For $`c\gt 0`$ this gives

```math
 C\le \frac{1.881}{\sqrt c}\exp(-b\gamma(1-c)).
 \tag{F7}
```

Let $`w`$ be the positive root of
$`\gamma w^2-(1-2\alpha)cw-\alpha=0`$, and put
$`r=\alpha/(\gamma w),\ L=1-c/w`$. Then
$`c\le w\le1`$, $`A=(1-\alpha L)/\gamma^2`$ and
$`s r c/A\ge b\gamma c/w`$. The last fraction in (F6)
equals $`[w(1-\alpha L)^{1/(2\alpha)}]^b`$. Hence with

```math
 E_\alpha(L)=\frac L2+\frac{\alpha L^2}{4}
                 +\frac{\alpha^2 L^3}{6}+\frac{\alpha^3L^4}{8}
```

the logarithm series gives

```math
 C\le K\min\left(\sqrt{b\gamma},.627\sqrt{w/c}\right)
          \left(w e^{-E_\alpha(L)}\right)^b .
 \tag{F8}
```

Take the minimum with one throughout. For later use, the quadratic
formula gives $`w\le c+\sqrt{\alpha/\gamma}`$. For fixed $`c`$ the
root increases weakly in $`\alpha`$ since the derivative of the
quadratic in that parameter at the root is
$`-w^2+2cw-1\le0`$. For fixed $`\alpha,c`$ the expression
$`w e^{-E_\alpha(1-c/w)}`$ increases in $`w\ge c`$. Its logarithmic
derivative with respect to $`\log w`$ is
$`1-(1-L)E'_\alpha(L)\ge1/2`$ by the geometric sum. Thus in (F8)
we may use an upper bound for $`w`$ throughout and then decrease
$`\alpha`$ in the polynomial $`E_\alpha`$.

## 3. Integrable bounds on three ranges

### Up to $`T`$

For $`0\le x\le T`$ the log-sinc calculation for (F4) gives
a bound $`e^{-(s^2-1)\theta^2/24}`$ on the mean phase when $`b\gt 0`$.
We can therefore take

```math
 c=1-\frac{(s^2-1)x^2}{29n^2}\ge .71 ,
```

since $`(1-e^{-z})/z`$ decreases on $`0\lt z\le T^2/24`$ and is
at least $`24/29`$ there. By (F3) and (F7),

```math
 |\psi(x/n)|\le2.25\exp\left(
 -\left[\frac{m(n-2)(6n-2m)}{90}
              +\frac{ab(s^2-1)}{29s}\right]\frac{x^2}{n^2}\right).
```

Omit the singleton term when $`b=0`$. We verify that the bracket
is at least $`.3V`$. Replacing $`(s^2-1)/s`$ by $`s-1`$ for $`s\ge1`$
and subtracting $`.3V`$ gives $`m U+ab W`$, with

```math
 U=\frac{4m^2}{45}+\frac{13ms}{225}-\frac{2m}{9}
       -\frac{11s}{75}+\frac7{120},
 \qquad W=-\frac m{30}+\frac{11s-69}{1160}.
```

This expression also holds at $`s=0`$ with the omission above.
If $`m\le2`$ then $`s\ge106,\ b\ge12`$, so
$`mU\ge-.31s,\ W\ge.87,\ ab\ge6s`$. For $`m\ge3`$ we have $`U\ge0`$.
If also $`W\lt 0`$, then $`s\lt (116/33)m+69/11`$, forcing $`m\ge19`$
since $`2m+s\ge110`$. Thus $`s\lt 3.85m`$,
$`U\ge.05ms,\ W\ge-.037m`$. The result follows from $`ab\le s^2/4`$.

Consequently on this range

```math
 |\psi(x/n)|\le 2.25e^{-.3vx^2}.
\tag{F9}
```

Its contribution to $`J`$ is zero for $`T\sqrt v\le4`$ and otherwise
is bounded by the smaller of

```math
 .044,\qquad \frac{2.25e^{-4.8}}{3\pi}(T^3 v^{3/2}-64).
\tag{F10}
```

Indeed put $`u=x\sqrt v`$. Integrating $`u^2e^{-.3u^2}`$ from four
to infinity by parts gives an upper bound
$`e^{-4.8}(4+1/(8\cdot.3))/.6`$. Alternatively bound only the
exponential by its value at four and integrate up to $`T\sqrt v`$.

The bound $`2.25 e^{-.3vT^2}`$ remains valid up to $`x=6.25`$.
The domino exponent in (F3) already stops at $`T`$. In (F4) the
log-sinc series still applies and the upper bound on the mean phase
at $`T`$ can still be used.

### Beyond $`2048p`$

Write $`X_*=2048p`$. For $`x\ge X_*`$ we have $`n\ge x/\pi`$.
If $`b\gt 0`$, (F5) permits $`c\le 6.7p/x`$, since

```math
 \frac{2m/n+D(\theta)/x}{1-2m/n}
 \le \frac{(2m+1)\pi/x}{1-2m\pi/x}
 \le \frac{(2+1/14)\pi}{1-2\pi/2048}\frac p x.
```

Moreover $`\alpha/\gamma=b/a\le p/(n-3p)\le1.8^2p/x`$.
Thus $`w\le2.1\sqrt{p/x}`$. Combine (F8), dropping its exponential,
with (F2), using $`4.45/x\le2.1\sqrt{p/x}`$. Including $`b=0`$ we obtain

```math
 |\psi(x/n)|\le3\sqrt p\,\big(2.1\sqrt{p/x}\big)^p .
```

Using (F1), the contribution from this range is at most

```math
 \frac{3p^2 X_*^3}{8\pi(p/2-3)}
       \left(\frac{2.1}{\sqrt{2048}}\right)^p\lt .00004.
\tag{F11}
```

The inequality is checked at $`p=14`$. The upper bound decreases
thereafter since $`(15/14)^5\cdot2.1/\sqrt{2048}\lt 1`$.

### The middle range when $`p\ge300`$

On $`T\le x\le6.25`$ use the bound following (F10). The contribution
is at most

```math
 \frac{2.25\cdot6.25^3}{3\pi}v^{3/2}e^{-.3vT^2}\lt .0001
```

since $`v\ge300/24`$ and the bound is decreasing there.

For $`m\ge p/6`$ integrate (F2) on $`[6.25,\infty)`$ as an upper
bound for the remaining contribution. It is at most

```math
 \frac{(p/4)^{3/2}6.25^3}{\pi(p/6-3)}
          (4.45/6.25)^{p/6}\lt .001 .
```

For $`m\lt p/6`$ use $`2m/n\le1/6`$ and $`D(\theta)/x\le.321`$
for $`x\ge6.25`$. For this last estimate split at ten and use
$`\theta\le10/110`$ below the split and $`D\le\pi`$ above it.
Then (F5) allows $`c=.6`$, so (F7) gives $`C\le3e^{-.2b}`$.
Up to $`X_*`$ this costs at most

```math
 \frac{(p/4)^{3/2}X_*^3}{\pi} e^{-p/6}\lt .01
```

since $`b\gt 5p/6`$. Both bounds are decreasing from $`p=300`$ by
logarithmic differentiation. Add (F11) for any remaining range.
This proves $`J\lt .078`$ for all $`p\ge300`$.
The scalar margins in Sections 1–3 are checked in
[check_constants.py](check_constants.py), with bounds on positive
exponentials obtained by Taylor sums and geometric tails.

## 4. The middle range when $`14\le p\lt 300`$

The function `check` of [fourier.cpp](fourier.cpp) proves $`J\lt .078`$
for every $`p`$ in this range and $`m=0,\ldots,p`$, with $`b=p-m`$.
For clarity the following is the entire interval test. It treats
arbitrarily large rank, including the limiting endpoint in the
reciprocal rank variable.

1. Start with $`h=1/n\in[0,1/\max(110,2p)]`$. Bound $`v`$ by
   interval evaluation of the variance polynomial after division by
   $`n^2`$, intersected with (F1). In these units $`a/n=1-(2m+b)h`$
   and $`s/n=1-2mh`$. Use (F10) for the first part.
2. Start the middle integral at the larger of $`T`$ and the lower
   endpoint of $`4/\sqrt v`$, rounding down. Use cutoff $`Q=512`$ if
   $`m\ge6`$, and $`Q=2048p`$ otherwise. End at the smaller of $`Q`$
   and an upper bound for $`\pi/h`$, using $`Q`$ if the interval for
   $`h`$ contains zero. A larger integration domain is harmless with
   the integrand taken as zero outside the required range.
3. Use consecutive bins $`[l,u]`$ in $`x`$, splitting at 6.25.
   At bisection depth $`k`$ multiply each left endpoint by
   $`1+2^{-3-\min(k,7)}`$ to obtain the next endpoint, doubling
   the increment above 6.25. Cut the last bin off at the end of
   the range. Each actual endpoint is shared with the next bin.
   Intersect the interval for $`h`$ with $`h\le\pi/l`$.
4. In each bin use the smaller of (F2), (F3) and one. Multiply by
   the smaller of (F8) and one, allowing $`C=1`$ for $`b=0`$ or
   $`c=1`$. The function `c_bound` uses (F4) below the split,
   by the decrease of sinc on $`[0,\pi]`$. For the numerator take the
   lower endpoint of $`(1-2mh)x/2`$ and upper bound sinc there by
   its Taylor polynomial through power 12, by the alternating tail.
   For the denominator use $`1-(xh)^2/24`$. Above the split use (F5).
   In (F2) and (F5) take $`D\le\pi`$ and also
   $`D\le2/(1-(xh)^2/24)`$ when the upper endpoint of $`xh`$
   is below four. In `sign_bound` use this upper value of $`c`$
   for the entire bin. Compute the upper root $`w`$ at the upper
   endpoint of $`\alpha=bh/(1-2mh)`$, intersecting $`\alpha`$ with
   $`[0,1/2]`$. Apply the monotonicities after (F8). In particular
   the factor $`w/c`$ may use the same chosen value of $`c`$ as the
   quadratic. This follows from substituting the chosen $`c`$ at the
   integrated arithmetic-geometric mean step, before optimization.
5. Multiply the bound by $`(u^3-l^3)/3`$ and add. Beyond $`Q`$
   when $`m\ge6`$ integrate (F2), adding
   $`Q^3(4.45/Q)^m/(m-3)`$. Multiply the sum by the upper bound
   for $`v^{3/2}/\pi`$. When $`m\lt 6`$ add the already scaled (F11).
   Include the contribution from step 1.
6. Accept if the upper bound is strictly below .078. Otherwise split
   the interval of $`h`$ at its midpoint and check both pieces. Early
   exit from a bin sum with a value of one requests such a split.
   Failure to certify by depth nine would stop the verifier.

This gives 45,045 pairs, 45,069 accepted cells and 1,267,371 bins
visited, with maximum depth three. The largest accepted upper bound
is below .077911.

### Arithmetic conventions

The interval primitives are adapted from [the Kurşungöz verifier](https://github.com/1337isnot1337/solved-conjectures/blob/cf249ff037cedc786a45d7a0e90f3eb0ade44dc9/research/kursungoz-generalized-q-bessel/fourier.cpp).
Use IEEE 754 binary64, round to nearest, gradual underflow, no excess
precision, no reassociation or fused contractions, and correctly rounded
square root. The compiler commands in [the guide](VERIFICATION.md)
specify the tested configuration. The code checks the format and rounding
mode. Each rounded endpoint operation is enlarged outwards by one adjacent
floating-point value. Nonexact decimal inputs are bracketed the same way,
except that $`3.14159,\ 3.14160`$ already enclose $`\pi`$ with slack.
Bisectors, bin endpoints and split choices only determine the subdivision.

Integer powers of nonnegative upper bounds use upward squaring and
multiplication. The exponential upper bound used here is
$`e^{-z}\le(1+z/4096)^{-4096}`$ for $`z\ge0`$. The slope calculation
of [the main proof](PROOF.md) uses a lower bound in the opposite
direction. Neither test needs floating-point trigonometric or
exponential functions.
