# G1 · Statement of the exact root limit

Use $`\mathbb N=\{0,1,2,\ldots\}`$. For **every** real $`\rho>0`$ there exists a real $`u`$ satisfying all three requirements below. The same $`u`$ must work for all the subsequent choices of $`\tau,a,f`$.

**1.** We have $`0<u<1`$. The function
```math
      w_\rho(t)=\frac{t^{\rho-1}}{\sqrt{1-t}}
```
is Lebesgue integrable on $`(0,1)`$, and
```math
      2\int_{(0,u)} w_\rho(t)\,dt=\int_{(0,1)} w_\rho(t)\,dt.
```
These are integrals over open sets with respect to Lebesgue measure on $`\mathbb R`$. The formula uses the unnormalized weight and omits both endpoints of each interval.

**2.** With
```math
     q(u)=\frac{1-\sqrt{1-u}}{1+\sqrt{1-u}},
```
we have $`0<q(u)<1`$.

**3.** For every real $`\tau`$, every sequence $`a\colon\mathbb N\to\mathbb R`$, and every function $`f\colon\mathbb C\to\mathbb C`$, put $`R_f(x)=\mathop{\mathrm{Re}} f(x+0i)`$ for $`x\in\mathbb R`$. Assume in order that

$`\tau>0`$,

$`a(0)>0`$,

$`a(k)\ge0`$ for every $`k\in\mathbb N`$,

for every $`z\in\mathbb C`$, the complex sum $`\sum_{k\in\mathbb N} a(k)z^k`$ exists and equals $`f(z)`$. Precisely, sums over finite subsets of $`\mathbb N`$, directed by inclusion, converge to $`f(z)`$. The real coefficients are embedded in $`\mathbb C`$ and $`z^0=1`$, including at $`z=0`$.

Along real $`x\to+\infty`$,
```math
        \lim_{x\to+\infty}\frac{\log R_f(x)}{x^\rho}=\tau.
```

Under these hypotheses the asserted conclusion is
```math
      \lim_{\substack{n\to+\infty\\n\in\mathbb N}}
         \bigl(B_{n+1}(f)\bigr)^{1/(n+1)}=q(u).
```
Here for each $`m\in\mathbb N`$, $`B_m(f)`$ is the real infimum of the set of all $`E\in\mathbb R`$ such that
```math
     E\ge0\quad\land\quad
     \exists p\in\mathbb R[X],\quad
       \mathop{\mathrm{natDegree}}(p)\le m\quad\land\quad
       \forall x\in\mathbb R,\quad x\ge0\ \Longrightarrow
       \ \left(p(x)\ne0\ \land
         \ \left|\frac1{R_f(x)}-\frac1{p(x)}\right|\le E\right).
```
For each $`E`$ a single polynomial must satisfy both conditions at every point of the closed nonnegative ray. Its sign is unrestricted. The natural degree of the zero polynomial is $`0`$, but its zeros exclude it. At $`m=0`$ only nonzero constants qualify as denominators. The sequence in the conclusion starts at $`n=0`$ with degree bound $`1`$ and exponent $`1`$. Both limits use ordinary real neighborhoods of the displayed finite limits.

## Conventions and scope

The infimum need not be attained. An empty set of bounds has real infimum $`0`$. Real division by zero gives $`0`$, including for a reciprocal at zero. The real logarithm is natural, equals $`\log |y|`$ for $`y\ne0`$, and has value $`0`$ at zero. Real square roots are nonnegative and default to zero on negative inputs.

The growth and root expressions use real exponents, with $`n`$ cast to $`\mathbb R`$ before adding $`1`$ in the exponent's denominator. For positive base $`b`$, $`b^s=\exp(s\log b)`$. For zero base, $`0^0=1`$ and $`0^s=0`$ for $`s\ne0`$. For negative $`b`$ the real power is $`\exp(s\log|b|)\cos(\pi s)`$. The growth limit only concerns sufficiently large positive real inputs. The index $`n`$ never gives a zero denominator in the exponent.

The assertion requires existence of a witness $`u`$ for each positive $`\rho`$. It makes no uniqueness assertion and imposes no conclusion for $`\rho\le0`$.
