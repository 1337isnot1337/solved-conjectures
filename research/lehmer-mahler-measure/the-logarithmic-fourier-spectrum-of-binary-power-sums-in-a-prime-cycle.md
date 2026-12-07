# The logarithmic Fourier spectrum of binary power sums in a prime cycle

Let $`n\to\infty`$, $`n\le C\log p`$, and let $`x\in\mathbb F_p^\times`$ have order greater than $`2n`$. Write $`\mu`$ for the law of the sum of independent fair bits times $`1,x,\ldots,x^{n-1}`$, and $`e_p(y)=\exp(2\pi i y/p)`$. For uniform $`h\in\mathbb F_p`$ consider

```math
 Z(h)=\frac{\log|2^n\widehat\mu(h)|}{\sqrt n}
     =\frac1{\sqrt n}\sum_{i\lt n}\log|1+e_p(hx^i)|,
 \qquad V=\mathop{\mathrm{Var}}_h Z,\qquad V_0=\frac{\pi^2}{12}.
```

The bounded-Lipschitz distance of $`Z`$ from a centered Gaussian of variance $`V`$ tends to zero uniformly. Variance zero denotes a point mass. For each $`1\le t<n`$, record $`u/v`$ if $`x^t=u/v\pmod p`$ with coprime $`u,v`$, $`v>0`$ and $`\max(|u|,v)\le n^3`$. At most one such rational exists for large $`p`$. Summing only the recorded lags gives

```math
 V=V_0+2V_0\sum_t (1-t/n)\frac{\epsilon(u,v)}{|u|v}+o_C(1),
 \qquad
 \epsilon(u,v)=\begin{cases}1&uv\text{ odd},\\-1/2&uv\text{ even}.\end{cases}       \tag{1}
```

At logarithmic width $`n\asymp\log p`$, every sequence with $`-\log\|\mu\|_\infty=o(n)`$ has $`V\to V_0`$, the same variance as independent uniform phases. In particular a fixed variance discrepancy forces $`\|\mu\|_\infty\le e^{-cn}`$ and at least $`e^{cn}`$ distinct binary sums, with $`c>0`$ depending only on the discrepancy and width constants. At order greater than $`4n`$ there is an exact criterion at the opposite endpoint:

```math
 V\longrightarrow0\quad\Longleftrightarrow\quad
 x^s=\pm2\pmod p\text{ for a signed }s\text{ with }|s|=o(n).             \tag{2}
```

The distribution and variance assertions also hold when $`h`$ ranges uniformly over any $`g\{1,x,\ldots,x^{L-1}\}`$ with $`g\ne0`$ and $`p^\eta\le L\le\mathop{\mathrm{ord}}_p(x)`$ for fixed $`\eta>0`$, using the same global $`V`$. The Gaussian limit controls frequency proportions. An exceptional set of vanishing proportion can still dominate $`p^{-1}\sum_h|\widehat\mu(h)|^2`$, the binary collision probability.

## Counting rational returns and controlling the logarithm

For $`2\le B\le n^4`$ the number of positive lags below $`n`$ with a rational hit of height $`\max(|u|,v)\le B`$ is $`O_C(\log^2(2B))`$. Partition the lags into $`O_C(\log(2B))`$ intervals of length at most $`\lfloor\log p/(8\log B)\rfloor`$. Divide each hit by the first in its interval. The resulting rational $`r_s`$ at offset $`s`$ has height at most $`B^2`$. Two positive offsets give $`r_s^t=r_t^s`$ over the rationals: after clearing denominators the two sides agree modulo $`p`$ and have absolute value at most $`B^{2(s+t)}\le\sqrt p`$. No positive offset has ratio $`\pm1`$ by the order assumption. The prime valuations of all $`r_s`$ therefore lie on one rational line. Its integral points are multiples of one primitive vector, giving $`r_s=\pm z^{j_s}`$ with $`z`$ a positive rational of height at least two. The $`j_s`$ are proportional to $`s`$ and $`|j_s|\le2\log B/\log2`$. This bounds the hits in each interval.

Write $`f_p(h)=\log|1+e_p(h)|`$. Its constant Fourier coefficient is $`(\log2)/p`$ by the product over the $`p`$th roots of unity. At $`0<|m|\le(p-1)/2`$ its coefficient is $`(-1)^{|m|+1}/(2|m|)+O(1/p)`$ uniformly. Expand $`\log|1+a e_p(h)|`$ for $`0<a<1`$, group by residues and let $`a\uparrow1`$. On either tail of an alias class the terms alternate because $`p`$ is odd, and the first discarded term is $`O(1/p)`$. Replace $`f_p`$ by the cosine polynomial with coefficient $`(-1)^{m+1}/m`$ at $`1\le m\le K=n^3`$. The normalized sum over the $`n`$ positions changes in $`L^2`$ by $`O(\sqrt{n/K}+\sqrt{nK}/p)`$, by Parseval at one position and the triangle inequality.

Truncating this polynomial further at $`R\le K`$ discards a normalized sum of squared norm $`O_C(1/R)`$. The same-site contribution is $`O(1/R)`$. A lag $`t>0`$ can contribute only at a rational hit, where matching absolute harmonic pairs are the integer multiples of $`(|u|,v)`$. Write $`B=\max(|u|,v)`$ and $`b=\min(|u|,v)`$. Both discarded harmonics exceed $`R`$, so the contribution per lag is at most

```math
 \frac{O(1)}{Bb}\sum_{k>R/b}k^{-2}\ll\frac1{B\max(b,R)}.
```

This sums to $`O_C(1/R)`$ by the hit count on dyadic height ranges. For each fixed hit the full cosine covariance is $`(2|u|v)^{-1}\sum_{k\ge1}(-1)^{k(|u|+v)}/k^2=V_0\epsilon(u,v)/(|u|v)`$. Hits of height greater than $`B_0`$ contribute $`O_C(\log^2(2B_0)/B_0)`$ even in absolute value, again by dyadic summation. Thus one can restrict to bounded heights, let $`K\to\infty`$ there, and then remove the restriction. The same-site full covariance is $`V_0`$. Counting $`n-t`$ pairs at lag $`t`$ proves (1) and uniform boundedness of $`V`$. A fixed variance defect forces a rational return of bounded height. The every-prime moving-rational-return estimate (2) gives the claimed binary atom bound since $`t<n`$ and $`x^t\ne\pm1`$. [Binary growth from a moving rational return](binary-growth-from-the-order-or-a-moving-rational-return.md)

## Gaussian moments at bounded harmonic degree

Fix a cutoff $`R`$ and a moment order $`k`$. Orthogonality in the moment expansion asks for ordered solutions of $`\sum_{a\le k}m_a x^{i_a}=0`$ with $`0<|m_a|\le R`$. A minimal vanishing block of fixed size $`j\ge2`$, with prescribed coefficients, has $`O_{C,j,R}(n)`$ placements. The short-cell proof for signed tuples applies with the bound on the one-norm of each polynomial minor enlarged from $`j!j^j`$ to $`j!(jR)^j`$. The number of cell assignments stays bounded, the same nonzero minor lifts the phases, and the $`m_a`$ enter the fixed coefficients of the nondegenerate unit equation. Its bound and the factor $`n`$ for the anchor are unchanged. [Short-cell proof with labeled occurrences](sparse-subsets-in-the-original-prime-cycle-window.md#counting-signed-relations-with-repetitions)

Partition a solution into minimal blocks. Those using any block of at least three have at most $`\lfloor(k-1)/2\rfloor`$ blocks and cost $`O_{C,k,R}(n^{-1/2})`$ after normalization. For each perfect pairing the sum factors exactly into paired second moments. Distinct perfect pairings count a common solution on only $`O_{k,R}(n^{k/2-1})`$ tuples: their union has at most $`k/2-1`$ connected components, and with coefficients fixed a site's index determines its partner uniquely by the order assumption. Thus the moments are the Gaussian moments at the truncated variance up to $`o(1)`$. Along any subsequence where that variance converges, Gaussian moment determinacy gives convergence, including at variance zero. The uniform $`L^2`$ truncation bound and then $`R\to\infty`$ give the assertion for $`Z`$.

On a multiplicative interval as above, the mean of every nonconstant additive character is $`O_\eta(p^{-c_\eta})`$. The sum of the absolute Fourier coefficients of $`Z`$ is $`O(\sqrt n\log p)`$, and the same bound holds for its difference from a truncation. Thus squared errors transfer with loss $`O_\eta(n\log^2p\,p^{-c_\eta})`$. Each fixed truncated moment transfers as well, its Fourier one-norm being $`O_{k,R}(n^{k/2})`$. This proves the interval law. [Multiplicative interval estimate (1)](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#heat-averages-on-multiplicative-windows)

## Isolating the dyadic displacement

Put $`W(h)=n^{-1/2}\sum_{i\lt n}(\cos(2\pi hx^i/p)-\cos(4\pi hx^i/p))`$, and let $`\mu_{\mathrm{M}}`$ denote the Möbius function. In global $`L^2`$ the following two errors tend uniformly to zero as first $`n\to\infty`$ and then $`M\to\infty`$:

```math
 W(h)-\sum_{k\le M}\frac{\mu_{\mathrm{M}}(k)}k Z(kh),
 \qquad Z(h)-\sum_{k\le M}\frac1k W(kh).                               \tag{3}
```

For the first difference insert the cosine expansion through $`K=n^3`$; for fixed $`M`$ its replacement error tends to zero. The coefficient at harmonic $`d\le M`$ after filtering is $`d^{-1}\sum_{k\mid d}\mu_{\mathrm{M}}(k)(-1)^{d/k+1}`$ and equals $`1,-1,0`$ at $`d=1,d=2,d>2`$, respectively, by divisor inversion of $`1-2\mathbf1_{2\mid d}`$. In the second difference the coefficients agree through $`M`$ by the same identity without inversion. Every remaining coefficient in either difference has absolute value at most $`3\tau(d)/d`$, where $`\tau`$ counts divisors, and $`M<d\le MK+2M\le n^4`$ eventually. For $`0<\gamma<1/4`$, use $`\tau(d)\ll_\gamma d^\gamma`$. The diagonal squared sum is $`O_\gamma(M^{-1+2\gamma})`$; a hit of height $`B`$ and smaller coordinate $`b`$ costs at most

```math
 O_\gamma((Bb)^{-1+\gamma})\min(1,(b/M)^{1-2\gamma})
       \ll_\gamma B^{-1+\gamma} M^{-1+2\gamma}.
```

Summing dyadic hits proves (3). For fixed $`M`$, multiplication by each $`k\le M`$ preserves global $`L^2`$ and the coefficient absolute sum is at most $`1+\log M`$. Hence $`\|Z\|_2\to0`$ if and only if $`\|W\|_2\to0`$. The mean of $`Z`$ tends to zero. In $`\mathbb F_p^\times/\{\pm1\}`$ let $`A`$ consist of the first $`n`$ powers of the class of $`x`$. Cosine orthogonality gives $`\|W\|_2^2=1-|A\cap 2A|/n`$, where $`2A`$ denotes multiplication by the class of two. At order greater than $`4n`$, the order in this quotient exceeds $`2n`$. An overlap exists exactly when $`x^s=\pm2`$ at a unique signed lag $`|s|<n`$, in which case it is $`n-|s|`$. This proves (2). At $`x=2`$ the same cancellation follows directly from $`\prod_{i<n}(1+z^{2^i})=(1-z^{2^n})/(1-z)`$.
