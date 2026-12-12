# The first complete binary window at the reductions of a small Salem number

Let $`1\lt\lambda\lt 2^{1/4}`$ be a fixed Salem number of degree $`d`$, and put $`u=d-2`$. For a prime $`p`$ at which its minimal polynomial has a root $`x\in\mathbb F_p`$, let $`N_p(x)`$ be the least $`n`$ for which the binary sums $`S_n(x)=\{\sum_{i=0}^{n-1}b_i x^i:b_i\in\{0,1\}\}`$ fill the field. Then

```math
 N_p(x)=\frac{\ln p-u\ln\ln p}{\ln\lambda}+O_\lambda(1).               \tag{1}
```

The error is uniform over the primes and all the roots at those primes. In particular, for Lehmer's degree-ten Salem number $`\tau`$ the correction is $`-8\ln\ln p/\ln\tau`$. Its minimal polynomial is $`P(T)=T^{10}+T^9-T^7-T^6-T^5-T^4-T^3+T+1`$. The signs $`P(1)\lt0\lt P(19/16)`$ and the unique root above one give $`\tau\lt19/16\lt2^{1/4}`$. This gives ordinary binary coverage in the reciprocal example previously covered using four digit values. [Earlier result for Lehmer's polynomial](how-a-periodic-rounding-background-fills-the-prime-field-with-binary-words.md#the-reciprocal-case-at-lehmers-number).

## Amplifying a fixed set of corrections

Suppose $`\beta`$ is an algebraic integer of degree $`d`$, $`t\ne0`$ is a prime-field reduction, and $`S_m(t)+E(t)=\mathbb F_p`$ for a fixed finite $`E\subset\mathbb Z[\beta]`$. Expand each $`\beta^d e=\sum_{i=0}^{d-1} a_{e,i}\beta^i`$ with integer coefficients and put $`K=\max(2,\sum_{e,i}|a_{e,i}|)`$. For every $`r\ge m`$,

```math
 p-|S_{r+d}(t)|\le(1-1/K)(p-|S_r(t)|).                                \tag{2}
```

Indeed, put $`B=t^d S_r(t)`$ and $`\Delta=|S_{r+d}(t)|-|S_r(t)|`$. Both $`B`$ and $`B+t^i`$ lie in $`S_{r+d}(t)`$ for $`0\le i\lt d`$. Therefore $`|(B+t^i)\setminus B|\le\Delta`$. A negative generator has the same difference size by translation, and successive translations give a subadditive bound by the triangle inequality for symmetric differences. Thus $`|(B+t^d e(t))\setminus B|\le\Delta\sum_i |a_{e,i}|`$. Since $`B+t^d E(t)=\mathbb F_p`$, taking the union gives $`p-|S_r(t)|\le K\Delta`$ and proves (2).

For a fixed Salem number $`1\lt\beta\lt\sqrt2`$ the finite-correction theorem gives a single $`E`$ and $`C_\beta`$ that work whenever $`\beta^m m^u\ge C_\beta p`$. Iterating (2), for any fixed $`0\lt\xi\lt1`$ the first width with $`|S_m(t)|\ge(1-\xi)p`$ is

```math
 m=\frac{\ln p-u\ln\ln p}{\ln\beta}+O_{\beta,\xi}(1).                  \tag{3}
```

For the upper bound, the least integer satisfying the volume threshold differs from the displayed main term by a bounded amount, since substituting that main term into $`m\ln\beta+u\ln m`$ gives $`\ln p+O_\beta(1)`$ as $`p`$ grows. Each of a bounded number of further groups of $`d`$ digits reduces the deficit by (2). The lower bound follows from $`|S_m(t)|\le C'_\beta\beta^m m^u`$. Enlarging the constants covers the finitely many small primes. [Native cardinality and finite-correction theorem](many-distinct-binary-sums-at-every-prime-reduction-of-a-salem-number-below-the-square-root-of-two.md).

## Two disjoint sets of binary positions

Take $`\beta=\lambda^2`$. Its degree is $`d`$. If two distinct conjugates had the same square, an automorphism sending the first to $`\lambda`$ would send the other to $`-\lambda`$, contradicting the unique expanding conjugate. Squaring the conjugates thus gives a Salem number with the same number $`u`$ of unit-circle conjugates. At the chosen prime its reduction is $`t=x^2\ne0`$, including when the prime ramifies.

Choose $`m`$ by (3) with $`\xi=1/4`$. Each of $`S_m(t)`$ and $`x S_m(t)`$ has more than half the residues. For any $`y\in\mathbb F_p`$, the sets $`S_m(t)`$ and $`y-x S_m(t)`$ must intersect. Even and odd positions therefore give

```math
 S_{2m}(x)=S_m(x^2)+xS_m(x^2)=\mathbb F_p.                             \tag{4}
```

Since $`\ln\beta=2\ln\lambda`$, this proves the upper bound in (1). For the lower bound, the embedding-box estimate $`|S_n(x)|\le |S_n(\lambda)|\le C_\lambda\lambda^n n^u`$ forces $`n`$ at a complete window to be at least the main term in (1) minus a constant.

The same main term, with bounded error, gives the first width at which two distinct elements of $`S_n(\lambda)`$ agree at $`x`$. Below this window all nonzero native differences have absolute norm at most $`C_\lambda\lambda^n n^u\lt p`$, so reduction is injective on the native elements. Above it the native lower bound gives more than $`p`$ elements and forces a collision. All constants here depend on the fixed Salem number. A uniform lower bound on $`\ln\lambda`$ as its degree varies remains open.
