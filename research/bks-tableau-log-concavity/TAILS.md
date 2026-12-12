# Moving away from the center

Use the notation of the [shape test](PROOF.md). We first give two estimates used both here and in the [center argument](CENTER.md).

## Two elementary bounds

For $`s\gt0`$ put

```math
 R_j(s,\theta)=\log\frac{|1-e^{-sj+\mathrm i j\theta}|}{1-e^{-sj}}
 =\tfrac12\log\left(1+\frac{\sin^2(j\theta/2)}{\sinh^2(sj/2)}\right).
```

**Numerator bound.** All $`R_j`$ are nonnegative, and

```math
 \sum_{j=1}^n R_j(s,\theta)
 \le\sum_{j\ge1}\log\coth(sj/2)
 \le \frac1s\int_0^\infty\log\coth(x/2)\,dx=O(1/s).
```

The integrand decreases, grows only logarithmically at zero and decays exponentially at infinity.

**Sine estimate.** There is an absolute $`c\gt0`$ such that if $`L`$ is a sufficiently large integer and $`1/L\le|\theta|\le\pi`$ then at least $`cL`$ integers $`1\le h\le L`$ have $`|\sin(h\theta/2)|\ge c`$. For $`|\theta|\le8/L`$ take $`L/16\le h\le L/8`$. For $`|\theta|\ge8/L`$ geometric summation gives

```math
 \sum_{h=1}^L\sin^2(h\theta/2)
 \ge L/2-1/(2|\sin(\theta/2)|)
 \ge L/2-\pi L/16.
```

This proves the assertion since each summand is at most one.

## Derivatives for a positive tilt

Assume now $`nt\to\infty`$ and $`k\to\infty`$. Pass to a subsequence with either $`t\to0`$ or $`t\ge\epsilon\gt0`$. We have $`t\gt0`$ eventually. For $`d=1,2,3`$ write

```math
 B_d(h,t)=h^d\sum_{\ell\ge1}\ell^{d-1}e^{-\ell ht}.
```

This bounds the absolute value of derivative $`d`$ in real $`\theta`$ of $`\log(1-e^{-ht+\mathrm i h\theta})`$ by the logarithm series. At zero the first and second derivatives are $`-\mathrm i B_1`$ and $`B_2`$. Hence

```math
 k=\sum_h m_h B_1(h,t)-\sum_{j=1}^n B_1(j,t),
 \qquad
 V=\sum_h m_h B_2(h,t)-\sum_{j=1}^n B_2(j,t).
```

The signs reflect the fact that the hook factors are in the denominator. The third derivative of $`\log\phi`$ is bounded in modulus by the **sum** of the corresponding two positive sums with $`d=3`$.

For all three values of $`d`$, writing $`z=e^{-ht}`$, we have

```math
 h^d\frac{z}{(1-z)^d}
 \le B_d(h,t)\le 2h^d\frac{z}{(1-z)^d}.
```

These follow from geometric summation, the only extra factor being $`1+z`$ for $`d=3`$.

## Small positive tilt with $`nt\to\infty`$

Suppose $`t\to0`$. Take

```math
 L=\min(M,\lfloor1/t\rfloor),\qquad K=ML,\qquad u=t.
```

Then $`L\to\infty`$. The bounds just proved show $`B_d(h,t)\asymp t^{-d}`$ for $`h\le L`$. Also $`B_d(h,t)\le C_dt^{-d}e^{-ht/2}`$ for every $`h`$, since $`x^d e^{-x/2}/(1-e^{-x})^d`$ is bounded on the positive axis. Using both the total number of cells and $`\max m_h=O(M)`$ gives

```math
 \sum_h m_h B_d(h,t)\asymp_a Kt^{-d},
 \qquad
 \sum_{j=1}^n B_d(j,t)\le C_dt^{-d-1}=o(Kt^{-d}).
```

Indeed the first upper bound uses $`\min(n,CM/t)=O(K)`$, and the lower bound uses the first $`L`$ multiplicities. For the last equality $`Kt\to\infty`$, since $`Kt\asymp\min(nt,M)`$. Thus $`V\asymp K/t^2`$ and the third derivative bound gives (2) of the [main proof](PROOF.md).

For $`\delta t\le|\theta|\le\pi`$ we have

```math
 \log|\phi(\theta)|
 =\sum_{j=1}^n R_j(t,\theta)-\sum_h m_hR_h(t,\theta)
 \le O(1/t)-c_{a,\delta}K.
```

In fact, for $`|\theta|\le 1/L`$ and $`h\le L`$ the sine in $`R_h`$ has modulus at least $`h|\theta|/\pi`$ while $`\sinh(ht/2)\le Cht`$. For $`|\theta|\ge 1/L`$ use the sine estimate on the first $`L`$ lengths and $`ht\le1`$ there. Either way, at least a constant times $`L`$ terms are bounded below by a positive constant and each has multiplicity at least $`aM`$. This proves the bound. Since $`1/t=o(K)`$, $`K\ge M`$ and $`\sigma=O(n^{3/2})`$, the integral over these frequencies is $`o(\sigma^{-3})`$.

## Tilt bounded away from zero

Suppose $`t\ge\epsilon\gt0`$. Take $`K=Me^{-t}`$ and $`u=1`$. For $`d=1,2,3`$ the length-one term supplies a lower bound of $`aK`$ for the hook sum. Its upper bound is $`O_\epsilon(K)`$, by $`m_h=O(M)`$ and

```math
 B_d(h,t)\le C_\epsilon h^d e^{-t}e^{-(h-1)\epsilon}.
```

The numerator sum is $`O_\epsilon(e^{-t})`$. In particular $`k\le C_\epsilon K`$ forces $`K\to\infty`$ even if $`t`$ is unbounded. We obtain $`V\asymp_{a,\epsilon}K`$ and (2) by the third derivative bound.

For $`\delta\le|\theta|\le\pi`$, the identity

```math
 R_1(t,\theta)=\tfrac12\log\left(1+
 \frac{4e^{-t}\sin^2(\theta/2)}{(1-e^{-t})^2}\right)
```

gives $`R_1\ge c_\delta e^{-t}`$, for example by replacing the denominator inside the logarithm by one. The numerator bound and $`m_1\ge aM`$ now give $`\log|\phi(\theta)|\le O(1/\epsilon)-c_{a,\delta}K`$. This is enough even if $`K`$ tends to infinity arbitrarily slowly, since $`\sigma^3=O_{a,\epsilon}(K^{3/2})`$. This completes the estimates.
