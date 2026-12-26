# From smooth consecutive integers to two central binomial divisibilities

**Conditional theorem, December 2026.** Both [Erdős #727](https://www.erdosproblems.com/727) and [Erdős #396](https://www.erdosproblems.com/396) would follow from a fixed-order joint smoothness law with **no assumptions on carries**. The hypothesis concerns large prime factors alone. The [original audit](transfer-audit.md) records the hypothesis. [Pouly’s later product law](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/ElliottSolution.lean#L98-L108), together with Dickman’s estimate, supplies that joint law.

The [two-site proof](pair-density.md) replaces the full smoothness hypothesis in this special case. The subsequent [relative estimate](relative-carries.md) reduces the logarithmic version for all lengths to positive mass of the particular smooth block.

## Statement

Write $`P^+(m)`$ for the largest prime factor of $`m`$, with $`P^+(1)=1`$. Fix integers $`k\ge2`$ and $`L\ge2`$. Use the indicator

```math
S(m)=\mathbf{1}_{P^+(m)\le m^{1/L}},
\qquad
\sigma=\rho(L),
```

where $`\rho`$ is Dickman's function. Put $`S(m)=0`$ for $`m\le0`$. Write $`\mathbb E_X`$ for either of the averages

```math
\frac1{\lfloor X\rfloor}\sum_{m\le X} f(m)
\quad\text{or}\quad
\frac1{H_X}\sum_{m\le X}\frac{f(m)}m,\qquad
H_X=\sum_{1\le m\le X}\frac1m,
```

over positive integers. Choose the same convention throughout.

**Smoothness hypothesis $`H(k,L)`$.** For each $`1\le r\le 4(k-1)`$ and fixed integer affine forms $`a_i t+b_i`$ with $`a_i>0`$ and distinct $`b_i/a_i`$, assume

```math
\lim_{X\to\infty}\mathbb E_X
  \prod_{i=1}^r S(a_i t+b_i)=\sigma^r.
```

Only one threshold is required. A version using just integer shifts is given below.

**Theorem.** Put $`B(m)=\binom{2m}m`$ and $`A_k(n)=\prod_{i=1}^k(n+i)`$. Assuming $`H(k,L)`$, the set of $`n`$ satisfying **both**

```math
((n+k)!)^2\mid(2n)!
\qquad\text{and}\qquad
A_k(n)\mid B(n+k)
```

has lower density, in the chosen convention, at least

```math
\sigma^k\left(1-k(L+1)2^{1-L}\right).
```

For either original question we can choose $`L`$ so large that this is positive. The second divisibility is the backward product of length $`k`$ at $`n+k`$. Thus even the logarithmic version of the hypothesis, at one sufficiently large $`L`$ for each of an unbounded sequence of $`k`$, suffices for the original existence questions. Shorter products follow by deleting factors.

The proof uses the [governor reduction](https://github.com/1337isnot1337/solved-conjectures/blob/2e7961c50b53cdcb08708fe0f57ff91a2da00ca5/research/erdos-727-factorial-divisibility/consecutive-runs.md) and its [backward analogue](https://github.com/1337isnot1337/solved-conjectures/blob/2e7961c50b53cdcb08708fe0f57ff91a2da00ca5/research/erdos-727-factorial-divisibility/backward-products.md). The point requiring work is that the residue digits at a prime dividing one integer of a smooth block could be biased by the smoothness of the other integers. We show how to remove that bias for **one prime at a time**. We do not assert independence between different carry tests.

## Some elementary estimates

For fixed $`c\ge1`$ integral and $`0\lt u<1`$, the conditions $`q\le m^u`$ and $`q\le(cm)^u`$ differ for some prime divisor $`q`$ of $`m`$ on a set of density zero. Indeed, on $`T\lt m\le 2T`$ the sum of the proportions in question is bounded by

```math
2\sum_{T^u\lt q\le(2cT)^u}\frac1q=o(1)
```

by Mertens' prime reciprocal theorem. Here and below $`q`$ ranges over primes. Thus $`S(cm)=S(m)`$ outside a set of density zero, since the primes dividing $`c`$ eventually lie below the cutoff. Also, for fixed $`0\lt a\lt b<1`$, define

```math
Q(m)=\{q:q\mid m,\ m^a\lt q\le m^b\}.
```

Its cardinality is bounded by $`1/a`$, and $`Q(cm)=Q(m)`$ outside a set of density zero. For future use,

```math
\lim_{X\to\infty}\mathbb E_X |Q(m)|=\log(b/a).
```

For ordinary averages one may restrict to $`\eta X\lt m\le X`$ first. Replacing the cutoffs by $`X^a,X^b`$ costs $`o_\eta(1)`$ by the same estimate. The mean with these constant cutoffs on the restricted interval, normalized by $`X`$, is $`(1-\eta)\log(b/a)+o_\eta(1)`$ by counting multiples. Then let $`\eta`$ tend to zero. Partial summation gives the logarithmic assertions.

Fix $`d\ge2`$, $`b<1/d`$ and a nonzero integer vector $`(\ell_2,\dots,\ell_d)`$. Set

```math
\theta_q(m)=\sum_{h=2}^d \ell_h m/q^h,\qquad e(x)=\exp(2\pi i x).
```

For every fixed nonzero integer $`s`$,

```math
\lim_{X\to\infty}\mathbb E_X\sum_{q\in Q(m)}e(s\theta_q(m))=0. \tag{1}
```

In fact for each $`q`$ the range in $`m`$ is an interval restricted to multiples of $`q`$. On writing $`m=qv`$, the sum over each complete period of length $`q^{h_0-1}`$ vanishes for $`q\nmid s\ell_{h_0}`$, where $`h_0`$ is the last nonzero index. The remaining sums together cost $`O(X^{bd})`$ before dividing by $`X`$. The finitely many excluded primes contribute only finitely many terms by $`q>m^a`$. Again use partial summation.

## Transfer through a small prime divisor

Let $`J`$ be a set of at most $`k-1`$ distinct nonzero integers with $`|j|\le k`$. Let $`W`$ be any function bounded in modulus by one such that $`W(pm)-W(m)`$ tends to zero in mean absolute value for every fixed prime $`p>k`$. Under $`H(k,L)`$ we claim

```math
\lim_{X\to\infty}\mathbb E_X W(m)
 \prod_{j\in J}S(m+j)\sum_{q\in Q(m)} e(\theta_q(m))=0. \tag{2}
```

In particular $`W=S`$ is allowed. This point is essential because $`Q(m)`$ itself depends on the factorization of the integer tested by $`W`$.

Fix a cutoff $`B_0>k`$. Use primes $`k\lt p\le B_0`$ and put

```math
R=\sum_p1/p,\qquad D(m)=\sum_p\mathbf{1}_{p\mid m}.
```

The limiting mean of $`D`$ is $`R`$ and its limiting variance is at most $`R`$ by counting multiples of two distinct primes. Inserting $`D/R`$ into (2) costs at most $`1/(a\sqrt R)`$ in the limit superior. For each $`p`$ put $`m=pt`$. The normalization contributes $`1/p`$ up to a factor tending to one. We may replace $`W(pt),Q(pt)`$ by $`W(t),Q(t)`$ with error tending to zero. Crucially the new phase is $`p\theta_q(t)`$.

For the **logarithmic** average we can now extend each range from $`X/p`$ to $`X`$ with vanishing error for fixed $`B_0`$. For the **ordinary** average this would be incorrect. We give the argument for both by keeping the range. Define

```math
Y_p(t)=\prod_{j\in J}S(pt+j),\qquad \nu=\sigma^{|J|}.
```

Under the hypothesis, any at most four distinct $`Y_p`$ are independent Bernoulli variables of mean $`\nu`$ in the limiting distribution. Indeed $`j/p=j'/p'`$ with distinct primes would force $`p\mid j`$. The product moments therefore have the required values, including for every subfamily.

We need a bound for fixed finite intervals $`I`$ of primes inside $`[P,2P)`$,

```math
\limsup_{X\to\infty}
\mathbb E_X\sup_{z\in\mathbb R}
\left|\sum_{p\in I} c_p(Y_p(t)-\nu)e(pz)\right|
\ll C P^{3/4},
\qquad |c_p|\le C. \tag{3}
```

Write $`Z(z)`$ for the polynomial in the absolute value. For every fixed $`z`$, the limiting mean of $`|Z(z)|^4`$ is $`O(C^4P^2)`$, since any prime appearing just once gives a zero term. By Cauchy–Schwarz on the Fourier coefficients of $`Z^2`$ and Parseval,

```math
\sup_z|Z(z)|^4\le (4P+1)\int_0^1|Z(z)|^4\,dz.
```

Taking fourth roots after averaging proves (3). The number of coefficients is fixed as $`X`$ tends to infinity.

For logarithmic averages use $`c_p=1/p`$ and sum (3) over dyadic blocks. The centered terms cost $`O_a(\sum_P P^{-1/4})=O_a(1)`$ before division by $`R`$, since there are at most $`1/a`$ frequencies per $`t`$. For the constant terms Cauchy–Schwarz on the pairs $`(t,q)`$ gives the bound

```math
\left(\mathbb E_X |Q(t)|\right)^{1/2}
\left(\mathbb E_X\sum_{q\in Q(t)}
   \left|\sum_p p^{-1}e(p\theta_q(t))\right|^2\right)^{1/2}
```

before division by $`R`$. By (1) the second factor tends to $`(\log(b/a)\sum_p p^{-2})^{1/2}`$. The total bound is uniform in $`B_0`$.

For ordinary averages take a dyadic block $`P\le p<2P`$. Before division by $`R`$ its sum, normalized by $`X`$, is

```math
\frac1X\sum_{t\le X/P} W(t)
 \sum_{q\in Q(t)}
 \sum_{\substack{p\text{ in block}\\pt\le X}}Y_p(t)e(p\theta_q(t)).
```

Split the range of $`t`$ at the finitely many endpoints $`X/p`$. On each resulting interval of positive relative length the limiting moments and (1) hold by subtracting two initial segments. The active primes are fixed on that interval. Apply (3) with $`C=1`$ and the same Cauchy–Schwarz estimate with coefficients one, obtaining bounds $`O_a(P^{3/4})`$ and $`O_a(\sqrt P)`$ for the interval **means**. The interval lengths divided by $`X`$ sum to at most $`1/P`$. Consequently the bounds after summing over blocks are again uniform in $`B_0`$. Normalizing by $`\lfloor X\rfloor`$ makes no difference.

Now let $`B_0\to\infty`$. The terms just estimated are $`O_a(1/R)`$, and the insertion error also tends to zero. This proves (2).

## Carry failures on a smooth block

Legendre's formula gives

```math
c_q(m)=v_q(B(m))
=\sum_{h\ge1}\mathbf{1}_{\{m/q^h\}\ge 1/2},
```

where inner braces denote fractional part. We first bound failures at very small primes without any smoothness constraints.

For each fixed prime $`q`$, $`c_q(m)`$ tends to infinity in probability in ordinary density. For a uniform residue modulo $`q^r`$, the digits in positions zero through $`r-1`$ are independent. Each digit at least $`q/2`$ forces a contribution at the corresponding level. Take $`r`$ large after taking the limit in $`X`$. On the other hand $`v_q(m)`$ is bounded in probability by counting multiples of powers. In particular $`c_q(m)\lt v_q(m)`$ holds on a set of density zero. The same proof handles any fixed sum of valuations of finitely many translates, with any fixed positive multiplier, in place of $`v_q(m)`$.

For $`q>M`$, the proportion of $`m`$ divisible by any such $`q^2`$ is at most $`\sum_{h>M}h^{-2}`$. It remains to bound $`q\mid m`$ with $`c_q(m)=0`$. Put $`r=\lfloor\log X/\log q\rfloor`$. For $`q\le X`$, the bottom digit must vanish and the next $`r-1`$ digits must all be less than $`q/2`$. Counting classes modulo $`q^r\le X`$ bounds the number up to $`X`$ by

```math
\frac{2X}{q}\left(\frac23\right)^{r-1}.
```

For each $`r\ge1`$ the prime reciprocal sum on $`(X^{1/(r+1)},X^{1/r}]`$ is bounded by an absolute constant, by Mertens' theorem if the lower limit is at least two, and trivially otherwise. Thus the upper density of failures with $`q\le m^{1/(D+1)}`$ is $`O((2/3)^D)`$ after letting $`M\to\infty`$. These bounds pass to upper logarithmic density by partial summation. Prime squares at primes tending to infinity have zero density by the same tail bound.

Now fix $`D\ge L`$, an index $`i\in\{1,\dots,k\}`$, and put

```math
m=n+i,\qquad Z(n)=\prod_{s=1}^k S(n+s).
```

For $`L\le d\le D`$ look at prime divisors of $`m`$ in the band

```math
m^{1/(d+1)}\lt q\le m^{1/d}.
```

A failure with $`q^2\nmid m`$ requires all fractional parts $`\{m/q^h\}`$ for $`2\le h\le d`$ to be in $`[0,1/2)`$. Denote the indicator of this box by $`U_d(m,q)`$. We have

```math
\lim_{X\to\infty}\mathbb E_X Z(n)
 \sum_{\substack{q\mid m\\m^{1/(d+1)}\lt q\le m^{1/d}}}
 \big(U_d(m,q)-2^{1-d}\big)=0. \tag{4}
```

To prove it, first truncate the upper exponent to $`b<1/d`$. Use (2) with $`W=S`$ and $`J=\{s-i:1\le s\le k,\ s\ne i\}`$. Fixed translations of a bounded summand do not affect the limiting estimates for either average. Every nonconstant Fourier mode of the vector of fractional parts has vanishing weighted average. Consequently this average for any continuous periodic test differs by $`o(1)`$ from its torus integral times the weighted total mass, by uniform trigonometric approximation. The masses are bounded, so sandwiching the box between continuous tests with integrals arbitrarily close gives the same conclusion for its indicator. Finally the mean number of omitted prime divisors tends to $`\log((1/d)/b)`$. Let $`b`$ increase to $`1/d`$.

For each fixed $`m`$, the sum of the replacement weights in (4) over all the bands is at most $`(L+1)2^{1-L}`$. Indeed in band $`d`$,

```math
2^{1-d}\le (d+1)2^{1-d}\frac{\log q}{\log m}
\le (L+1)2^{1-L}\frac{\log q}{\log m},
```

and the logarithms of the distinct prime factors sum to at most $`\log m`$. There are no larger prime factors on $`Z(n)=1`$. Summing (4), bounding the small primes as above and letting $`D\to\infty`$, we get

```math
\limsup_{X\to\infty}
\mathbb E_X Z(n)\mathbf{1}_{m\nmid B(m)}
\le (L+1)2^{1-L}\sigma^k.
```

Here we used $`\mathbb E_X Z(n)\to\sigma^k`$. A union bound over $`i`$ gives the claimed lower bound for $`k`$ consecutive governors, meaning $`m\mid B(m)`$ at each site.

For completeness, let $`q>2k`$ divide $`m=n+i`$. This is the only multiple in the block. For $`h\le v_q(m)`$ there is a carry at $`n`$ and none at $`n+k`$. At any higher level the residue of $`m`$ is a nonzero multiple of $`q`$ at distance at least $`q/2`$ from the midpoint of the period and at least $`q`$ from either end. Thus

```math
c_q(n)=c_q(m)+v_q(m),\qquad c_q(n+k)=c_q(m).
```

So a run supplies both $`A_k(n)^2\mid B(n)`$ and $`A_k(n)\mid B(n+k)`$ at all such primes. At $`q\le2k`$ both tests hold outside a set of density zero by the fixed-prime argument. The first divisibility is equivalent to the stated factorial one. This completes the proof.

## A sufficient hypothesis using only shifts

Suppose instead we have the product law with all slopes equal to one and any distinct integer shifts, to order $`8(k-1)`$. This implies $`H(k,L)`$. Given $`r`$ forms as there, let $`A`$ be a common multiple of their slopes. Multiplying each form by $`A/a_i`$ preserves its indicator in density by the elementary estimate above, since restriction to a fixed progression preserves null sets. We are left with

```math
F(At),\qquad F(m)=\prod_{i=1}^r S(m+Ab_i/a_i).
```

Choose a fixed multiple $`T`$ of $`A`$ exceeding the diameter of the shifts. For fixed $`N`$ the mean square over all $`m`$ of

```math
\frac1N\sum_{s=1}^N F(m+sT)-\sigma^r
```

has limit at most $`1/N`$. Different translates have disjoint sets of shifts, so their mixed moments factor by the hypothesis of order $`2r`$. Restriction to multiples of $`A`$ raises the limiting upper bound by at most $`A`$, with either averaging convention. The mean on that progression is unchanged up to $`o(1)`$ by any of these fixed translations. Cauchy–Schwarz and then $`N\to\infty`$ prove the assertion.

The conditional theorem leaves a precise obstacle. A simultaneous smoothness construction giving only isolated blocks does not establish a limiting law for the affine forms in the fourth moment. A two-integer law alone also does not provide these moments.
