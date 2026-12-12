# Trimming the measure at excessive denominators

[Vector theorem](README.md) · [Orbit estimates and initial measure](orbit.md)

**Draft deduction from the orbit estimates.** Fix the measure $`\nu`$ in (1) of the orbit argument. We will remove one set of mass less than half. Group steps by $`X\le q<2X`$, with $`X`$ a large power of two. For powers of two $`T\ge1`$ use the event

```math
 E(q,T)=\{x\in F:\|qx\|_{\mathbb T}\le T/X\}.
```

For $`T>X^{1/50}`$, the interval estimate for $`\nu`$ and the $`O(X)`$ possible nearest numerators already give

```math
 \nu(E(q,T))\ll X^{1-2\delta}T^\delta
 \ll T^{3/2}/X .
 \tag{1}
```

The last inequality follows from $`2(1-\delta)<2\cdot10^{-7}`$. We only remove mass for $`T\le X^{1/50}`$.

## The terminal vector

Stop each infinite expansion at the first pair prefix $`g`$ with $`N(g)\ge c X/\sqrt T`$, where $`c>0`$ is a sufficiently small constant depending on the alphabet. For $`x\in[g]\cap E(q,T)`$, choose the corresponding integer $`p`$. Then

```math
 |x-p/q|\le T/X^2,\qquad
 c X/\sqrt T\le N(g)\le D_A c X/\sqrt T .
```

The slope of the remaining tail belongs to the fixed interior interval $`I_0`$. The derivative of $`g`$ on $`[0,1]`$ is at least $`1/(4N(g)^2)`$. Thus $`x`$ has distance at least $`\mathrm{dist}(I_0,\{0,1\})/(4N(g)^2)`$ from each endpoint of $`g[0,1]`$. Choose $`c`$ so this exceeds $`T/X^2`$. Consequently

```math
 (s,t)^T=g^{-1}(p,q)^T\in\mathbb Z^2,\quad
 0\le s\le t,\quad t\asymp \sqrt T .
```

Indeed $`p/q`$ lies in $`g[0,1]`$, and the positive denominator equals $`g_{21}s+g_{22}t`$. Let $`h=\gcd(s,t)`$. Then $`h\mid q`$ and the vector divided by $`h`$ is in $`\mathcal V(V)`$ for a dyadic $`V\asymp\sqrt T/h`$. For each integer $`1\le h\ll\sqrt T`$ only boundedly many $`V\ge1`$ are needed. Write $`Z=X/h`$. We have $`V\le Z^{1/20}`$ and $`T\le Z^{1/20}`$ for sufficiently large $`X`$, since $`Z\gg X^{99/100}`$.

## Discarding cylinders

Apply the two [orbit estimates](orbit.md) at $`Z,V`$ and write $`M'=V^2(Z/V)^{2\delta}`$. For $`T\le(\log X)^{1000}`$ take $`L=1`$ and $`E=(\log Z)^{-1010}`$. For larger $`T\le X^{1/50}`$ take $`L=T^{99/100}`$ and $`E=T^{-1-1/25}`$. The sum of the counts $`r(n)`$ over those integers $`Z\le n\le2Z`$ for which

```math
 r(n)>2CL M'/Z
```

is at most $`O(M'E)`$ by (3) or (4), since each such count is at most twice its excess over half the threshold. For every representation of these integers by a stopped prefix and a primitive terminal vector in the specified range remove the entire prefix cylinder. The event only needs the representation with $`n=q/h`$, and allowing other representations only enlarges the removal. At each fixed $`X,T,h,V`$ the mass removed is at most

```math
 O\left((X/\sqrt T)^{-2\delta} M'E\right)
 \ll (T/h^2)E .
```

Summing over $`V,h`$ costs a bounded factor after extracting $`T E`$, since $`\log Z\asymp\log X`$. For the small thresholds the dyadic sum is $`O((\log X)^{-10})`$. The second range contributes $`O((\log X)^{-40})`$ by the geometric sum of $`T^{-1/25}`$. These are summable over **dyadic** $`X`$. Begin at a sufficiently large fixed $`X_0`$ so the total removed mass is less than half, and normalize the restriction to the surviving set to obtain $`\mu`$.

## The resulting moment

At fixed $`q,T`$ the contribution of any one possible $`h,V`$ is at most

```math
 O\left((X/\sqrt T)^{-2\delta} L M'/Z\right)
 \ll LT/(h X),
```

since an excessive count has no surviving relevant representation. Summing now uses the harmonic series, so

```math
 \mu(E(q,T))\ll X^{-1}T^{1+99/100}\log(2T).
```

This holds at larger thresholds too by (1) and normalization. On $`E(q,1)`$ we use $`\|qx\|_{\mathbb T}\gg_A1/q`$, the elementary bad-approximation bound for bounded digits. It follows, for instance, from the best-approximation property of convergents and the bound on successive denominator ratios. On $`E(q,T)\setminus E(q,T/2)`$ for dyadic $`T\ge2`$ the integrand is at most $`4 X^2/T^2`$. Thus

```math
 \int \frac{d\mu(x)}{\|qx\|_{\mathbb T}^2}
 \ll X\left(1+\sum_{j\ge1}(j+1)2^{-j/100}\right)\ll q.
```

The finitely many smaller steps are covered by the same bad-approximation bound after increasing the constant. No dependence of the surviving set on the final choice of $`q`$ is allowed or needed.
