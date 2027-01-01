# A comparison product for long lines

This proves [the uniform bound](QUADRATIC.md) through $`\lfloor mn/1000\rfloor`$ in the remaining range $`n\ge40m`$ and $`m\ge500`$. We give the argument for [the Lean proof](HookUniform.lean). Its use of restricted partition growth builds on the [long-line method](LONG-LINE.md) in Cinna Davis's project.

[`long_gap`](HookLongGap.lean) uses the length $`L=n-m`$ of the longest line. Transpose the hook count if necessary. The last $`n-2m`$ hooks of the first row give exactly the lengths $`1,\ldots,n-2m`$. Apply the one-copy gap bound to the remaining rows of size $`m`$. Thus the [regular-sequence argument](HookListTransfer.lean) applies to the two lists of degrees $`1,\ldots,n-2m`$ and $`1,\ldots,m`$ taken together. It remains to prove nonnegativity through $`mn/1000`$ of the coefficients $`a_k`$ in

```math
 A(z)=\frac{\prod_{n-2m\lt s\le n}(1-z^s)}
            {\prod_{2\le h\le m}(1-z^h)}.
```

This product keeps all $`2m`$ consecutive numerator factors. It uses no information about the tail shape beyond its size.

For $`i\ge1`$ define $`b_i=\sum_{2\le h\le m,\ h\mid i}h`$ and $`e_i=\sum_{n-2m\lt s\le n,\ s\mid i}s`$. Set $`b_0=e_0=0`$. By [logarithmic differentiation](HookLogarithm.lean),

```math
 k a_k=(b*a)_k-(e*a)_k.
```

The induction in [`strong_recurrence`](HookLongStep.lean) proves $`a_k\ge0`$ and $`ka_k\le (b*a)_k\le2ka_k`$. The base case is $`a_0=1`$. Assume the claims through $`k-1`$ with $`1\le k\le mn/1000`$.

## A lower bound from nine factors

For $`i\ge m`$, [`divisor_pair`](HookLongDouble.lean) proves

```math
 (b*b)_i\ge m^2 i/2^{18}.
```

Take $`t=\lfloor i/m\rfloor`$ if $`64i\le m^2`$, and $`t=\lfloor m/64\rfloor`$ otherwise. In both cases $`64t^2\le i`$. In $`(t,4t]^2`$ at least $`t^2`$ ordered pairs $`(r,s)`$ are coprime. Indeed, in the whole square $`[1,4t]^2`$ the fraction lost to common divisors is at most

```math
 \frac14+\sum_{j\ge1}\frac1{4j(j+1)}=\frac12
```

by taking two and all odd integers greater than one. [`odds_le`](HookLongCoprime.lean) proves the finite telescoping bound over natural numbers.

For each coprime pair, the [Chinese remainder theorem](HookLongResidue.lean) gives at least $`i/(4rs)\ge i/(64t^2)`$ choices of $`x`$ with $`r\mid x`$, $`s\mid i-x`$ and both $`x,i-x\ge\lfloor i/4\rfloor`$. In the first case use divisors $`x/r,(i-x)/s`$ of the complementary summands. In the second case use $`r,s`$. These choices are [injective](HookLongChoice.lean) at fixed $`x`$ and each divisor is in $`[m/64,m]`$. This proves the bound.

Put $`W=b^{*9}`$. Iterating the induction hypothesis inside $`(b*a)_k`$ gives $`(W*a)_k\le(2k)^8(b*a)_k`$. For $`i\ge2n/5`$, each of seven factors restricted to indices through $`i/14`$ has [mass](HookLongMass.lean) at least $`mi/30`$. Indeed, $`\sum_{h=2}^m h\lfloor i/(14h)\rfloor\ge(m-1)i/28`$. At least $`i/2`$ remains for the last two factors. The [iteration](HookLongPower.lean) and [scalar bounds](HookLongScale.lean) give

```math
 W_i\ge\frac{m^2i}{2^{19}}\left(\frac{mi}{30}\right)^7,
 \qquad
 n^2 W_i\ge 6(2k)^7m^2 i^3.
```

For $`i\ge19n/20`$ replace six by 500 in the second inequality. Indeed the ratio of the first lower bound times $`n^2`$ to $`(2k)^7m^2i^3`$ is at least $`(1000/60)^7(i/n)^5/2^{19}`$ for $`k\ge1`$.

## Bounding the subtracted terms

Split $`(e*a)_k`$ into $`R+H`$ according as $`j=k-t`$ in $`e_t a_j`$ is below $`n/4`$ or at least $`n/4`$.

For $`R`$, assume $`k\ge9n/10`$, since otherwise it vanishes. For $`\lfloor n/3\rfloor\le u\le \lfloor n/2\rfloor`$ we have $`a_j\le a_u`$ by [adding twos and threes](HookLongInitial.lean) before any numerator term acts. The sum of $`e_t`$ over the short interval is at most $`2mn`$ since each numerator degree contributes at most once. There are at least $`n/8`$ possible values of $`u`$, so

```math
 R\le16m\sum_{\lfloor n/3\rfloor\le u\le \lfloor n/2\rfloor}a_u .
```

Here $`i=k-u\ge2n/5`$ and $`32kn^2\le mi^3`$. The lower bound implies $`W_i\ge64m(2k)^8`$. Consequently [`low_test`](HookLongSmall.lean) gives $`4(2k)^8R\le(W*a)_k`$.

For $`H`$, use $`ja_j\le(b*a)_j`$ and $`nk\le(n+4t)j`$. With $`c_t=(n+4t)e_t`$ we have $`nkH\le(c*b*a)_k`$. For fixed $`l\ge1`$ the different nonnegative indices $`i-ls`$ lie in an interval of length at most $`2ml`$. The sum of $`b`$ over it is at most $`m(2ml+m)\le3m^2l`$ by counting multiples of each denominator degree. Since $`l\le2i/n`$, [`E_B`](HookLongTop.lean) gives $`n(e*b)_i\le12m^2i^2`$. The convolution with $`c`$ vanishes for $`i\lt19n/20`$. For $`i\ge19n/20`$ we have $`n+4t\le96i/19`$ when $`t\le i`$. Hence $`n(c*b)_i\le61m^2i^3`$. By [`high_test`](HookLongGain.lean),

```math
 8(2k)^7(c*b)_i\le n W_i,\qquad
 4(2k)^8H\le(W*a)_k.
```

Together the bounds give $`2(e*a)_k\le(b*a)_k`$, completing the induction.
