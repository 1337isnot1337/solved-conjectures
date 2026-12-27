# Definitions and conventions

The natural numbers include zero. The functions $`f,h`$ map $`\mathbb R`$ to $`\mathbb R`$, $`F`$ maps $`\mathbb C`$ to $`\mathbb C`$, and $`\eta`$ maps $`\mathbb N`$ to $`\mathbb R`$. Real numbers in complex expressions are embedded in $`\mathbb C`$. Complex norms are moduli. Powers with real exponents are real powers, with a natural base first converted to a real number. “Eventually” means for every argument at or above some threshold in the indicated domain, tending toward $`+\infty`$. Each eventual statement can have its own threshold.

## Entire extension and growth

**EntireExtension** holds for $`f,F`$ if $`F`$ is complex differentiable everywhere and $`F(x)=f(x)`$ for every real $`x`$.

**GrowthBound** holds for $`F,\rho,c`$ if there exists a real $`R`$ such that every complex $`z`$ with $`|z|\ge R`$ satisfies
```math
  |F(z)|\le \exp(c|z|^\rho).
```

**HasOrderAndType** holds for $`F,\rho,\tau`$ if the real numbers $`\rho,\tau`$ are both positive, the growth bound holds for every real $`c>\tau`$, and it fails for every real $`c<\tau`$. Thus for each $`c<\tau`$ and each real $`R`$ some $`z`$ with $`|z|\ge R`$ violates the bound. No condition is imposed at $`c=\tau`$.

## Uniform approximation

For $`n\in\mathbb N`$, **bestError** $`E_n(h)`$ is the real infimum of all nonnegative real numbers $`E`$ for which there exist two complex polynomials $`P,Q`$, each of natural degree at most $`n`$, such that for every real $`x\ge 0`$,
```math
Q(x)\ne 0
\quad\text{and}\quad
\left|h(x)-\frac{P(x)}{Q(x)}\right|\le E.
```
One pair must work on the whole closed ray, including zero. The zero polynomial has natural degree zero. The denominator must itself be nonzero at each point of the ray, even if a common factor could cancel. The definition requires neither coprimality nor attainment of the infimum. It takes no boundedness hypothesis on $`h`$. The real infimum of the empty set is defined here to be zero.

**SlowConvergence** holds for $`\eta,h`$ if $`E_n(h)\to 0`$ as $`n\to\infty`$ and $`\eta(n)\le E_n(h)`$ eventually. This definition adds no separate restrictions on $`\eta`$.

## Tail and derivatives

**TailBound** holds for $`f,L,\alpha`$ if there exists a real $`C>0`$ such that $`|f(x)-L|\le Cx^{-\alpha}`$ eventually for real $`x`$. The parameters $`L,\alpha`$ are real.

**DerivativeCondition** holds automatically for $`k=0`$. For a positive integer $`k`$, either the $`k`$-fold iterated real derivative of $`f`$ is nonnegative everywhere on some terminal ray, or it is nonpositive everywhere on some terminal ray. The choice of sign is fixed on that ray. Zeros are allowed.

## Rates

For a real exponent $`p`$,

**UpperRate** means that there exists a real $`C>0`$ such that $`E_n(h)\le Cn^{-p}`$ eventually.

**SharpRate** means that the upper rate holds and there exists a real $`c>0`$ such that $`cn^{-p}\le E_n(h)`$ eventually.

**SharpRateForBoth** means that the sharp rate with exponent $`p`$ holds separately for $`h`$ and for $`x\mapsto 1/h(x)`$. The constants and thresholds may differ between targets. Real division assigns $`1/0=0`$.
