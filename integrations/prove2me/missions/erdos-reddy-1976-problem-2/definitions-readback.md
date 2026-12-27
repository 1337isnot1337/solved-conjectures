# D1 · Mathematical definitions

Write $`\mathbb N=\{0,1,2,\ldots\}`$. Real division is total, with $`a/0=0`$ for every real $`a`$. The real square root is the nonnegative square root on nonnegative arguments and is zero on negative arguments.

## Values and approximation

For any function $`f\colon\mathbb C\to\mathbb C`$ and any $`x\in\mathbb R`$, define
```math
  \mathop{\mathrm{rayValue}}(f,x)=\mathop{\mathrm{Re}} f(x+0i).
```
No hypothesis on $`f`$ is required. Only the real part enters, even when the value has nonzero imaginary part.

For such an $`f`$ and $`n\in\mathbb N`$, define the real number
```math
  \mathop{\mathrm{bestError}}(f,n)=\inf S_{f,n},
```
where $`S_{f,n}`$ consists of the real numbers $`E`$ satisfying
```math
  E\ge 0\ \land
  \ \exists p\in\mathbb R[X],\quad
    \mathop{\mathrm{natDegree}}(p)\le n\ \land
    \ \forall x\in\mathbb R,\quad x\ge 0\ \Longrightarrow
    \ \left(
       p(x)\ne 0\ \land
       \ \left|\frac{1}{\mathop{\mathrm{rayValue}}(f,x)}
                 -\frac{1}{p(x)}\right|\le E
    \right).
```
For each candidate bound a single polynomial must work on the whole ray, including $`0`$. Its sign is unrestricted. The natural degree of the zero polynomial is $`0`$, but the nonvanishing clause excludes it. At $`n=0`$ the allowed polynomials are nonzero constants. There is no corresponding nonvanishing clause for the real part of $`f`$, whose reciprocal is zero wherever that real part is zero. The real infimum of the empty set defaults to $`0`$. Attainment of the infimum is not required.

## Weight and median

For $`\rho,t\in\mathbb R`$ set
```math
  \mathop{\mathrm{betaWeight}}(\rho,t)=w_\rho(t)
     =\frac{t^{\rho-1}}{\sqrt{1-t}}.
```
The power is real exponentiation. For exponent $`a\in\mathbb R`$ it gives $`\exp(a\log t)`$ at $`t>0`$, gives $`1`$ for $`0^0`$ and $`0`$ for $`0^a`$ with $`a\ne0`$, and gives $`\exp(a\log|t|)\cos(\pi a)`$ at $`t<0`$. The weight has no normalizing factor. At $`t=0`$ it is $`1`$ if $`\rho=1`$ and $`0`$ otherwise. It is $`0`$ for $`t\ge1`$.

For arbitrary real $`\rho,u`$, $`\mathop{\mathrm{IsBetaMedian}}(\rho,u)`$ is the conjunction of
1. $`0<u<1`$,
2. $`w_\rho`$ is Lebesgue integrable on $`(0,1)`$,
3. $`\displaystyle 2\int_{(0,u)}w_\rho(t)\,dt=\int_{(0,1)}w_\rho(t)\,dt.`$

These are set integrals against real Lebesgue measure, with both endpoints of each interval excluded. The integral convention assigns zero to a nonintegrable integrand, and integrability on the full interval is an explicit requirement here. There is no separate restriction on $`\rho`$ or uniqueness clause for $`u`$.

## Rate

For every real $`u`$, independently of the median predicate, define
```math
  \mathop{\mathrm{rootRate}}(u)
   =\frac{1-\sqrt{1-u}}{1+\sqrt{1-u}}.
```
The denominator is positive. The value at $`u=0`$ is $`0`$, and the value for $`u\ge1`$ is $`1`$.
