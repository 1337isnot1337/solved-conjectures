# Primes near the symmetry line of an indefinite form

We prove the prime input for the [diameter gap](gaps.md). There are

```math
\gg X^{3/4}/\log X
```

ordinary primes in $`[X,2X]`$ of the form $`3a^2-b^2`$ with positive integers $`a,b`$ and $`b^2\le a/4`$. We use the full dyadic norm range. This matters because the angular width here is a constant times $`X^{-1/4}`$, narrower than the $`X^{-0.235}`$ threshold in the simultaneous short-interval and small-sector result of [Baier and Roy, Theorems 1 and 3](https://arxiv.org/pdf/2307.03513v2#page=3).

## Hecke characters and inputs

Work in $`K=\mathbb Q(\sqrt3)`$ with integers $`\mathbb Z[\sqrt3]`$. The ring is norm Euclidean, since rounding the two coordinates of a quotient leaves absolute norm at most $`3/4`$. No unit has norm $`-1`$ by reduction modulo three. The least unit greater than one is $`\epsilon=2+\sqrt3`$, by solving $`u^2-3v^2=1`$ starting at $`v=1`$. It generates the positive units by reduction into $`[1,\epsilon)`$.

For a nonzero integral ideal $`I=(\alpha)`$ with conjugate generator $`\bar\alpha`$ put

```math
N I=|\alpha\bar\alpha|,\qquad
\tau(I)=\mathop{\mathrm{sgn}}(\alpha\bar\alpha),\qquad
u(I)=\frac{\log|\alpha/\bar\alpha|}{2\log\epsilon}\pmod1.
```

These are independent of the generator. The unitary Hecke characters we need are

```math
\chi_{m,j}(I)=\tau(I)^j\exp(2\pi i m u(I)),
\qquad m\in\mathbb Z,\quad j\in\{0,1\}.
```

See [Baier and Roy, (6)](https://arxiv.org/pdf/2307.03513v2#page=4) for the angular character. The sign is a narrow class character. The finite conductor is one. For $`m\ne0`$ the opposite nonzero archimedean parameters $`\pm\pi m/\log\epsilon`$ rule out norm powers, so the Hecke $`L`$-functions are entire.

We use the following results in addition to classical Hecke theory.

By [Michel and Venkatesh, Theorem 1.1 and the following remark](https://www.numdam.org/item/10.1007/s10240-010-0025-8.pdf#page=2), there is $`0\lt\kappa\lt1/4`$ such that, for $`0\lt |m|\le M`$, $`M\ge3`$, and real $`t`$,

```math
|L(1/2+it,\chi_{m,j})|\ll M^{1/2-\kappa}(1+|t|)^2.
```

Indeed the conductor after twisting is $`O((1+|m|+|t|)^2)`$. Only a positive saving is needed.

By [Coleman's zero-free region](https://doi.org/10.1112/S0025579300013000), as stated in [Khale et al., Theorem 2.5](https://arxiv.org/pdf/2008.09677v3#page=10), nontrivial zeros $`\beta+i\gamma`$ of these nonzero modes with $`|\gamma|\le(\log M)^4`$ have

```math
1-\beta\gg(\log M)^{-2/3}(\log\log M)^{-1/3}.
```

The exceptional real character alternative does not occur. The finitely many bounded parameters are covered by nonvanishing on the line of real part one and compactness. We also use the standard bound $`O(\log(2+M+|t|))`$ for the number of zeros within one unit of height $`t`$, with multiplicity, as in [Khale et al., Lemma 2.7](https://arxiv.org/pdf/2008.09677v3#page=11). For bounded heights the same conductor bound follows directly by Jensen's formula at $`2+it`$, using the Euler product there and polynomial growth on a fixed larger disk.

The next two steps give a density estimate adapted to small heights. This avoids paying for a long range of both height and angular frequency.

## An angular second moment

Let $`d_K(I)`$ count ideal divisors. For coefficients $`|c_I|\le d_K(I)`$ and $`R\ge1`$, uniformly in $`j`$,

```math
\sum_{0\lt |m|\le M}\ \max_{R\le v\le 2R}
\left|\sum_{R\lt N I\le v} c_I\chi_{m,j}(I)\right|^2
\ll (M+R)R(\log(2MR))^{C}.
```

Here and below $`C`$ denotes an absolute constant that may increase. To see this, choose a generator with first embedding positive and angular coordinate lifted into $`[0,1)`$. Its two real embeddings have absolute values comparable to $`\sqrt R`$ in the indicated range. Work separately with each norm sign. Two distinct directions then have angles separated by $`\gg1/R`$ modulo one. Indeed one of the generators can be multiplied by $`\epsilon`$ or its inverse to realize the shorter circular difference. The absolute determinant in the two embeddings is either zero or at least $`2\sqrt3`$ by integrality in the basis $`1,\sqrt3`$. For the same sign it is bounded above by a constant times $`R`$ times the angular distance, by comparing the two embedding ratios. A zero determinant means equal angles. With the original representatives this means a common rational direction.

For separated angles the second moment of a Fourier sum over $`|m|\le M`$ is at most $`O(M+R\log(2R))`$ times the sum of squares of the grouped coefficients. Expand the square and use the geometric progression bound. In each row the off-diagonal absolute values sum to $`O(R\log(2R))`$ by ordering circular distances. The inequality $`2|xy|\le |x|^2+|y|^2`$ gives the assertion.

For a rational direction let $`\alpha_0`$ be its primitive integral vector and put $`n_0=N(\alpha_0)`$, using absolute ideal norm. Its representatives have the form $`b\alpha_0`$ with positive integers $`b\le\sqrt{2R/n_0}`$. Therefore the sum of absolute coefficients on the direction is

```math
\ll d_K((\alpha_0))\sqrt{R/n_0}(\log(2R))^3.
```

Here $`d_K((b))\le d(b)^2`$ by prime factorization, with $`d`$ the integer divisor function, and $`d(b)^2`$ is bounded by the fourfold divisor function. Also there are at most $`d(n)`$ ideals of norm $`n`$, each with at most $`d(n)^2`$ divisors. The sum of the squared grouped bounds is thus $`O(R(\log(2R))^C)`$, using

```math
\sum_{n\le 2R} d(n)^5/n\ll(\log(2R))^{32}.
```

The last bound follows from the Euler product up to $`2R`$, whose prime factors are $`1+32/q+O(q^{-2})`$. Each direction contributes at most one primitive generator in the chosen range of angles.

Finally decompose each initial segment of the ordered integer norms into at most one dyadic interval per scale, padding the list to a power of two. Cauchy–Schwarz costs a logarithm. At a single scale the intervals are disjoint, so the sum of the squares of their grouped absolute coefficients is bounded by the square of the full grouped absolute sum in each direction. Summing the scale bounds proves the maximal estimate.

## Detecting zeros

Fix $`j`$ and abbreviate $`\chi=\chi_{m,j}`$. Let $`2/3\le\sigma\le1`$, $`T=(\log M)^4`$. We prove

```math
\sum_{0\lt|m|\le M}
\#\{\rho=\beta+i\gamma:L(\rho,\chi)=0,\ \beta\ge\sigma,\ |\gamma|\le T\}
\ll M^{(4-2\kappa)(1-\sigma)}(\log M)^C.
```

It suffices to count frequencies with at least one such zero. The local zero count absorbs multiplicities and the full height range in the logarithmic factor. For each such frequency choose one zero. Put

```math
Y=M^{2-\kappa},\qquad
P_m(s)=\sum_{N I\le M}\mu_K(I)\chi(I)(N I)^{-s},
\qquad
a_I=\sum_{J\mid I,\ N J\le M}\mu_K(J)
```

with $`\mu_K`$ the ideal Möbius function. The coefficients $`a_I`$ vanish for $`1\lt N I\le M`$ and are bounded in absolute value by $`d_K(I)`$. Mellin inversion gives

```math
e^{-1/Y}+\sum_{N I>M}a_I\chi(I)(N I)^{-\rho}e^{-N I/Y}
=\frac{1}{2\pi i}\int_{\Re z=1/2-\beta}
L(\rho+z,\chi)P_m(\rho+z)\Gamma(z)Y^z\,dz.
```

Start at real part two and shift. The zero cancels the pole of $`\Gamma`$ at zero and no other pole is crossed. Polynomial growth on the strip and exponential decay justify the shift. Either the sum beyond $`M`$ or the integral including its prefactor has absolute value at least $`1/3`$ for large $`M`$.

**Large sum.** Truncate at $`Y(\log M)^2`$ with error $`o(1)`$ by exponential decay and the divisor bound. Some dyadic piece starting at $`R\ge M`$ has size $`\gg1/\log M`$. Partial summation bounds that piece by $`O((1+T)R^{-\sigma})`$ times the maximum unweighted partial sum with coefficients $`a_I\chi(I)`$ on it. Indeed the absolute integral of the derivative of $`x^{-\rho}e^{-x/Y}`$ there is $`O((1+T)R^{-\sigma})`$. The second moment and summation over the pieces therefore bound the number of these frequencies by

```math
\ll(\log M)^C\max_{M\le R\le Y(\log M)^2}(M+R)R^{1-2\sigma}
\ll Y^{2(1-\sigma)}(\log M)^C.
```

**Large integral.** We have the maximal bound

```math
\sum_{0\lt|m|\le M}\ \max_{|t|\le2T}|P_m(1/2+it)|^2
\ll M(\log M)^C.
```

In fact on each dyadic block through $`M`$, partial summation bounds the supremum by $`O((1+T)R^{-1/2})`$ times the maximal sum with coefficients $`\mu_K(I)\chi(I)`$. Apply the second moment, include the unit ideal and sum over the blocks by Cauchy–Schwarz. The part of the integral with $`|\Im z|>T`$ is $`o(1)`$ uniformly by the gamma decay, subconvex bound with polynomial dependence on height and the trivial polynomial bound for $`P_m`$. The remaining integral has absolute value

```math
\ll Y^{1/2-\sigma}M^{1/2-\kappa}(\log M)^C
\max_{|t|\le 2T}|P_m(1/2+it)|.
```

The gamma factor has bounded absolute integral uniformly since $`1/2-\beta`$ stays between $`-1/2`$ and $`-1/6`$. Squaring and summing gives at most

```math
\ll(\log M)^C Y^{1-2\sigma}M^{2-2\kappa}
=(\log M)^C M^{(4-2\kappa)(1-\sigma)-\kappa}
```

frequencies in this case. This proves the density bound.

## Primes in the shrinking sector

Choose $`1/4\lt\theta\lt\min(1/3,1/(4-2\kappa))`$ and set $`M=X^\theta`$. For a signed minorant of the dyadic interval use

```math
W(x)=(x-1)(2-x)x^{20}e^{-14x}.
```

It is nonpositive outside $`[1,2]`$ and has positive integral. Indeed after normalizing $`x^{20}e^{-14x}`$ the mean is $`3/2`$ and the variance $`21/196\lt1/4`$. Its Mellin transform $`\widehat W(s)=\int_0^\infty W(x)x^{s-1}\,dx`$ is a linear combination of shifted gamma factors times powers of fourteen.

Let $`\Lambda_K`$ be the ideal von Mangoldt function and put

```math
A_{m,j}=\sum_I\Lambda_K(I)\chi_{m,j}(I)W(N I/X).
```

For the nonzero frequencies we claim $`\sum_{0\lt |m|\le M}|A_{m,j}|=o(X)`$. The smoothed explicit formula gives

```math
A_{m,j}=-\sum_\rho X^\rho\widehat W(\rho)+O(\log(2+M)),
```

with nontrivial zeros counted with multiplicity. For details, integrate $`-(L'/L)(s,\chi)X^s\widehat W(s)`$ on the line of real part two and shift to $`-1/2`$ as in [Khale et al., Section 2.4](https://arxiv.org/pdf/2008.09677v3#page=10). The horizontal sides tend to zero at heights separated from the zeros by $`\gg1/\log(2+M+|t|)`$ using the local zero count and the standard partial fraction estimate for the logarithmic derivative. On the new line the functional equation, Stirling's formula and absolute convergence at real part $`3/2`$ give a logarithmic bound. The archimedean factors are the two real gamma factors with shifts $`j\pm i\pi m/\log\epsilon`$, so at most two trivial zeros on real part zero contribute bounded terms.

Heights above $`T`$ contribute $`o(1)`$ even after summing over frequencies by exponential decay. Zeros with $`\beta\lt2/3`$ below that height contribute $`O(MX^{2/3}(\log X)^C)=o(X)`$. For the rest group $`1-\beta`$ into intervals $`[r/\log X,(r+1)/\log X]`$, clipping the upper endpoint at $`1/3`$. Their contribution in one interval divided by $`X`$ is

```math
\ll(\log X)^C\exp\big(-r+(4-2\kappa)\theta(r+1)\big).
```

The coefficient of $`r`$ is negative. By the zero-free region any occupied interval has $`r\gg(\log X/\log\log X)^{1/3}`$. Thus the sum is $`o(1)`$, proving the claim.

Use the sign selector $`(1-\tau)/2`$. The zero frequency satisfies

```math
(A_{0,0}-A_{0,1})/2\sim X\widehat W(1)/2.
```

Indeed apart from ramified primes the degree-one prime ideals of negative sign are exactly the two above each rational prime congruent to eleven modulo twelve. Splitting requires the residue class $`\pm1`$ modulo twelve. Positive norm of a generator is one modulo three and negative norm means its absolute value is two modulo three. Now apply the prime number theorem in fixed progressions and partial summation. Prime powers of higher exponent and prime ideals of degree two contribute $`O(\sqrt X(\log X)^2)`$ in absolute value, by counting rational prime powers and using the exponential tail.

Finally take a fixed nonnegative smooth function $`F`$ supported in $`(0,1)`$ of positive integral. Periodize $`F(u/\delta)`$ with $`\delta=cX^{-1/4}`$ for a sufficiently small constant $`c>0`$. Its Fourier coefficients are bounded by $`O_A(\delta(1+|m|\delta)^{-A})`$ for any fixed $`A>0`$, and the constant coefficient is $`\delta\int F`$. The tail beyond $`M`$ contributes $`o(\delta X)`$ to the weighted ideal count by taking $`A`$ large, since $`M\delta`$ grows by a power and $`|A_{m,j}|\ll X\log^2 X`$ trivially. The nonzero modes through $`M`$ contribute $`o(\delta X)`$ by the claim. Hence the count with weights $`\Lambda_K`$, $`W`$, the sign selector and the periodized function is $`\gg\delta X`$.

Discarding terms outside the dyadic interval can only increase this count. The contribution of higher prime powers is negligible. Each rational prime contributes $`O(\log X)`$, so there are $`\gg X^{3/4}/\log X`$ distinct primes as required. To check the form, take the generator with positive first embedding and $`0\lt u\lt\delta`$. The two embeddings are $`\sqrt p\,\epsilon^u`$ and $`-\sqrt p\,\epsilon^{-u}`$. Thus for $`\alpha=b+a\sqrt3`$ one has $`a\asymp\sqrt X`$ and $`0\lt b\ll c X^{1/4}`$. Taking $`c`$ sufficiently small ensures $`b^2\le a/4`$ and completes the proof.
