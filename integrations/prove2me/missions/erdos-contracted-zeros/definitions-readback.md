# Weights, polynomials and contracted zeros

Let $`\mathbb N=\{0,1,2,\ldots\}`$. Take any function $`w:\mathbb R\to\mathbb R`$, sequence $`P:\mathbb N\to\mathbb R[t]`$ with $`P_n=P(n)`$, and polynomial $`p\in\mathbb R[t]`$. Integrals and integrability refer to Lebesgue measure on the whole real line. Each definition below stands on its own.

## Weights and orthogonality

**IsWeight** holds for $`w`$ exactly when there exists a real $`C`$ such that $`0<w(x)<C`$ for every real $`x`$, and for every $`m\in\mathbb N`$ the function $`x\mapsto |x|^m w(x)`$ is integrable.

**IsMonicOrthogonal** holds for $`w,P`$ exactly when for every $`n\in\mathbb N`$, $`P_n`$ is monic, its natural degree equals $`n`$, and for every $`m\in\mathbb N`$ with $`m<n`$,
```math
  \int_{\mathbb R}P_n(x)x^m w(x)\,dx=0.
```
The integral has value zero by convention if the integrand is not integrable. This predicate imposes no separate integrability condition.

**HasErdosDecay** holds for $`w`$ exactly when for every real $`k>0`$,
```math
  \lim_{|x|\to\infty}\frac{w(x)}{\exp(-|x|^k)}=0.
```
For each such $`k`$ and every $`\varepsilon>0`$, some real $`R`$ makes the absolute value of the ratio less than $`\varepsilon`$ for every real $`x`$ with $`|x|\ge R`$.

## Zeros and angles

Let $`M_p`$ be the multiset of real roots of $`p`$, counted with multiplicity, and let $`Z_p`$ be its underlying set. For the zero polynomial the multiset is empty and the natural degree is zero. Write $`d_p`$ for the natural degree, equal to the usual degree for nonzero $`p`$. Throughout, division by zero gives zero. A real supremum of an empty set or a set unbounded above is zero, and a real infimum of an empty set or a set unbounded below is zero.

**leastZero** is $`L(p)=\inf Z_p`$.

**zeroSpan** is $`S(p)=\sup Z_p-L(p)`$.

**contractedAngle** at any $`x\in\mathbb R`$ is
```math
  \theta_p(x)=\arccos\!\left(\frac{2(x-L(p))}{S(p)}-1\right).
```
The inverse cosine takes values in $`[0,\pi]`$, giving $`\pi`$ for arguments at or below $`-1`$ and zero for arguments at or above $`1`$.

**arcFrequency** for any real $`a,b`$ is
```math
  F_p(a,b)=\frac{1}{d_p}\sum_{x\in M_p}\mathbf 1_{\{a<\theta_p(x)\lt b\}}.
```
Each occurrence contributes separately. The denominator is the full natural degree.

## Limits for polynomial sequences

**AngularLaw** holds for $`P`$ exactly when for every pair of reals $`0\le a<b\le\pi`$,
```math
  \lim_{n\to\infty} F_{P_n}(a,b)=\frac{b-a}{\pi}.
```

**SlowlyVaryingSpans** holds for $`P`$ exactly when for every real $`c>0`$,
```math
  \lim_{n\to\infty}\frac{S(P_{\lfloor cn\rfloor})}{S(P_n)}=1.
```
Both limits take $`n`$ through the natural numbers. The index $`\lfloor cn\rfloor`$ is the greatest natural number at most $`cn`$.

## Level widths

**levelWidth** for arbitrary real $`X,s`$ is
```math
  W_w(X,s)=
  \sup\{x\in\mathbb R:x\ge X,\ w(-x)\ge e^{-s}\}
  +\sup\{x\in\mathbb R:x\ge X,\ w(x)\ge e^{-s}\}.
```
The two suprema are taken separately.

**SlowlyVaryingWidths** holds for $`w`$ and a given real $`X`$ exactly when for every real $`c>0`$,
```math
  \lim_{s\to+\infty}\frac{W_w(X,cs)}{W_w(X,s)}=1,
```
where $`s`$ ranges over the reals and $`X`$ stays fixed.
