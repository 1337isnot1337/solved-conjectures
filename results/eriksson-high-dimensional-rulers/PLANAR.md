# Why the planar sparse-ruler constant is strictly larger after normalization

## Theorem

Let $`U`$ be **probability** measure uniform on $`[-1,1]^2`$. If a finite positive measure $`\mu`$ on $`[0,1]^2`$ satisfies $`\mu*\widetilde\mu\ge U`$, where the tilde denotes reflection through zero, then

```math
\|\mu\|^2>\frac{61}{50}.
```

In particular, with the notation of the [high-dimensional proof](PROOF.md), we obtain

```math
\alpha_2^2=\frac{c_2^2}{4}>\frac{61}{50}>\frac{39}{32}\ge \frac{c_1^2}{2}=\alpha_1^2 .
```

This answers the [question at the start of Section 5 of Eriksson's paper](https://github.com/lluiseriksson/higher-dim-sparse-rulers/blob/36c40d791bb5459c846644cf39cbe5bd7d59f664/paper/paper.tex#L396-L399). Only the last inequality uses a prior upper bound, namely [Eriksson's one-dimensional Theorem 1.5](https://airr.science/papers/ARR-2026-10K61V251K9NX9NG/), which gives arbitrarily large spans with $`16|A|^2\le39N`$. We do not use a continuous-to-discrete transfer for the lower bound.

To see the discrete consequence, put mass $`1/(2N+1)`$ at each rescaled mark $`a/N`$ of an optimal planar ruler. Each difference has weight at least $`1/(2N+1)^2`$ on the rescaled difference grid. Passing to a weakly convergent subsequence gives a measure of mass $`c_2/2`$ meeting the hypothesis, since product measures converge weakly on compact spaces and the grid probabilities converge to $`U`$. Existence and boundedness of the normalized sizes follow from Sections 4 and 5 of the [discrete proof](PROOF.md).

The same argument gives a strict lower bound $`61/50`$ on the liminf of $`|A|^2/\prod_j(2N_j+1)`$ for complete restricted rectangular rulers when at least two side lengths tend to infinity. Indeed, project onto those two coordinates after assigning each mark mass $`1/\sqrt{\prod_j(2N_j+1)}`$. Use a subsequence attaining the liminf if it is finite. In particular this bound holds for every $`\alpha_d^2`$ with $`d\ge2`$.

## 1. Detecting a factor by one complex zero

We adapt the idea of isolating a simple zero in [Section 7.4 of *A transfer theorem and an effective series for the restricted sparse-ruler constant*](https://airr.science/papers/ARR-2026-3Y19VD63TP8SHBP5/). In one dimension a simple zero of the autocorrelation transform rules out a reflection-symmetric factor. In two dimensions we can **turn the direction of the transform through a half-circle**. If a contour tracks exactly one zero throughout this turn, it must keep that zero in the same factor. Reversing the direction interchanges the factors.

Suppose to the contrary that $`\|\mu\|^2\le1.22`$. For a real direction $`v`$ put

```math
F_v(z)=\int e^{iz v\cdot p}\,d\mu(p),\qquad
H_v(z)=F_v(z)F_{-v}(z).
```

These functions are entire. Let $`\rho=\mu*\widetilde\mu-U`$, a symmetric positive measure of mass $`m\le0.22`$ supported on $`[-1,1]^2`$. Write $`s(z)=\sin(z)/z`$, with $`s(0)=1`$. Take the directions with $`\max(|v_1|,|v_2|)=1`$, and set $`t=\min(|v_1|,|v_2|)`$. By permuting and reflecting the coordinates of $`\rho`$ as needed, the formula for the transform is

```math
H_v(z)=P_t(z)+\int \cos(z(u+tw))\,d\rho_v(u,w),\qquad
P_t(z)=s(z)s(tz),
```

where $`\rho_v`$ denotes the reoriented residual. Put

```math
k=0.2172,\qquad \delta=0.0028,\qquad D(u)=1-\cos(4.5u).
```

Since $`s(4.5)\lt-k`$, testing the original transform on each axis at $`4.5`$ yields

```math
0\le m-k\le\delta,\qquad
\int D(u)\,d\rho_v\le\delta,\qquad
\int D(w)\,d\rho_v\le\delta . \tag{1}
```

Indeed the transform on a real axis is a squared modulus, and the integral of $`D`$ there is at most $`m+s(4.5)`$. Our comparison function will be $`P_t+k`$.

## 2. A moving contour

For $`z=x+iy`$, $`x\ge0`$, $`y>0`$, write $`A(z)`$ for minus the continuous argument of $`s(z)`$ that is zero on the positive imaginary axis. There are no zeros in the upper half-plane. In principal arguments,

```math
A(z)=x-\pi/2+\arg z-\arg(1-e^{2iz}). \tag{2}
```

This follows by writing $`\sin z=i e^{-iz}(1-e^{2iz})/2`$. In particular $`A(z)>x-\pi`$. We set $`A(0)=0`$, in agreement with continuity. Moreover,

```math
A_x(z)=\frac{\sinh(2y)}{\cosh(2y)-\cos(2x)}
-\frac{y}{x^2+y^2}>0 .
```

For the strict inequality use $`1-\cos(2x)\le2x^2`$, $`\sinh(2y)>2y`$ and $`y\cosh y>\sinh y`$, the last by differentiation.

Set $`B_t(z)=A(z)+A(tz)`$, so $`P_t(z)=|P_t(z)|e^{-i B_t(z)}`$. Use scaled coordinates $`X=(1+t)x`$, $`Y=(1+t)y`$. For a small fixed $`\eta>0`$ take the boundary of

```math
\eta\lt Y\lt4.8,\qquad 5\pi/2\lt B_t(z)\lt7\pi/2,\qquad x>0 . \tag{3}
```

At fixed height the phase increases strictly from zero to infinity, so the two sides are single smooth graphs of $`x`$ as a function of $`y`$. They vary continuously with $`t`$, including at zero. The top and bottom are horizontal. Throughout the closed region,

```math
X\lt 11\pi/2\lt18.
```

On the top $`y\ge2.4`$, so $`|e^{2iz}|\lt1/100`$ and $`|\arg(1-e^{2iz})|\lt0.02`$. Applying (2) to the first factor and $`A(tz)>tx-\pi`$ to the second gives $`X\lt5\pi+0.02\lt16`$ there.

## 3. Comparison on the boundary

We give all margins, with terminating decimals denoting rationals. Write $`E=H_v-(P_t+k)`$. On $`[-1,1]`$ we use

```math
D(u)\ge\min\{7.5u^2,1.2\},\qquad
D(u)\ge\min\{9u^2,9/16\}. \tag{4}
```

Indeed $`D(u)/u^2`$ decreases on $`(0,1]`$ by the monotonicity of $`\sin r/r`$ on $`(0,\pi)`$. Beyond either breakpoint $`0.4`$ or $`0.25`$, the minimum of $`D`$ occurs at an endpoint. Use $`D(0.4),D(1)>1.2`$ and $`D(0.25)>9/16`$.

**Everywhere on the contour** we have

```math
|1-\cos(z(u+tw))|\le52 D(u)+14 D(w). \tag{5}
```

For $`|u|\ge0.4`$, the left side is bounded by $`1+\cosh(4.8)\lt62`$. For $`|u|\lt0.4`$ and $`|w|\ge0.4`$, use $`(0.4+t)/(1+t)\le0.7`$ to bound it by $`1+\cosh(3.36)\lt16`$. Apply the first bound in (4).

When both absolute values are below $`0.4`$, set $`q=u+tw`$. Then $`|yq|/2\le0.96`$. From $`|\sinh r|\le2|r|`$ for $`|r|\le1`$ we get

```math
\begin{aligned}
|1-\cos(zq)|
&=2\big(\sin^2(xq/2)+\sinh^2(yq/2)\big)
\\ &\le (x^2+4y^2)q^2/2
\\ &\le \frac{X^2+4Y^2}{15(1+t)}\big(D(u)+tD(w)\big).
\end{aligned}
```

Here $`q^2\le(1+t)(u^2+tw^2)`$. The last bound implies (5) since $`(18^2+4\cdot4.8^2)/15\lt28`$ and $`t/(1+t)\le1/2`$. Consequently (1) gives

```math
|E(z)|\le(1+52+14)\delta=0.1876. \tag{6}
```

**Sides.** On both sides $`P_t`$ is purely imaginary. Hence $`|P_t+k|\ge k>0.1876`$.

**Top.** Since $`|\sin z|\ge\sinh y`$,

```math
|P_t(z)|\ge
\frac{Y^2}{X^2+Y^2}\frac{\sinh y}{y}\frac{\sinh(ty)}{ty}
\ge \frac{2(\cosh Y-1)}{X^2+Y^2}>\frac{118}{280}.
```

Use the value one at zero. The middle inequality follows from log-convexity of $`\sinh r/r`$, the moment generating function of a uniform random variable on $`[-1,1]`$, at the midpoint of $`y,ty`$. For the last bound use $`\cosh(4.8)>60`$ and $`X\lt16`$. Thus $`|P_t+k|>118/280-k>0.1876`$ on top.

**Bottom.** For all sufficiently small $`\eta`$ the whole bottom has $`x>6.25`$. Indeed $`\pi\lt6.25\lt2\pi`$ and $`A(6.25+iy)\to\pi`$ as $`y\downarrow0`$ by (2). If $`x\le6.25`$, monotonicity bounds both $`A(z)`$ and $`A(tz)`$ by $`\pi+o(1)`$ uniformly as $`\eta\to0`$, contradicting (3) even on its closure.

We first estimate at the real points $`x`$ below that edge. For $`6.25\le x\le18`$ with $`X\le18`$,

```math
|1-\cos(x(u+tw))|
\le C\big(D(u)+D(w)\big),\qquad
C=\begin{cases}
9 & x\le9,
\\ 18 & x>9 .
\end{cases}
```

If either absolute coordinate is at least $`1/4`$, this follows from (4) and the bound two. Otherwise use $`1-\cos r\le r^2/2`$ and Cauchy–Schwarz. The required coefficient is at most $`x^2(1+t^2)/18`$, bounded by $`2\cdot9^2/18`$ when $`x\le9`$ and by $`X^2/18`$ in general.

Since $`|P_t(x)|\le1/x`$ we conclude

```math
|P_t(x)|+|E(x)|
\le\max\{1/6.25+19\delta,\ 1/9+37\delta\}\lt k . \tag{7}
```

The positive margin is uniform. All transforms in this estimate are uniformly continuous on the indicated compact set of directions and complex arguments up to height one, by compact support. Thus (7) remains strict with right hand side $`k`$ on the bottom for sufficiently small fixed $`\eta>0`$.

## 4. Counting the zeros

Along the curve $`B_t=3\pi`$, the function $`L=\log|P_t|`$ strictly increases with height. Indeed $`L-iB_t`$ is holomorphic and the Cauchy–Riemann equations give, along this curve,

```math
\frac{dL}{dy}=\frac{(B_t)_x^2+(B_t)_y^2}{(B_t)_x}>0 .
```

The curve goes from the bottom to the top. It is the only phase line in (3) where $`P_t`$ is negative real. The bottom and top estimates put $`|P_t|`$ below and above $`k`$, respectively. Hence $`P_t+k`$ has exactly one zero in the region, simple since $`(B_t)_x>0`$.

We showed $`|H_v-(P_t+k)|\lt |P_t+k|`$ on the whole boundary. Rouché's theorem gives exactly one zero of $`H_v`$ inside, counted with multiplicity, and none on the boundary.

Now move $`v`$ from $`(1,0)`$ to $`(0,1)`$ to $`(-1,0)`$ along the edges of the unit square in the maximum norm. The contour varies continuously with $`t`$, which is continuous along this path. Neither factor has a boundary zero, so the winding number of $`F_v`$ on the positively oriented contour about zero is constant. By the argument principle this is its number of zeros inside. The endpoint contours are identical but $`F_v`$ at the endpoint equals the other factor at the start. Thus the total count at the start must be even. This contradiction proves the theorem. $`\square`$

## Checking the elementary estimates

The trigonometric and hyperbolic inequalities used above follow by Taylor expansion. Through degree 30 at zero, for arguments of absolute value at most 5, the tail in absolute value is at most $`(5^{31}/31!)/(1-5/32)`$, by comparison with the exponential series. The [exact rational checks](verify.py) implement this bound. The proof uses no numerical search over directions or measures.
