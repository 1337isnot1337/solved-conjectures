# Arbitrary powers of two affine factors

The method of [positive lower density for consecutive governors](pair-density.md) works without consecutive arguments. It permits any fixed powers, as well as simultaneous tests at several middle binomial coefficients.

**Theorem.** Let $`F(n)=an+b`$ and $`G(n)=cn+d`$ be integer affine forms with $`a,c>0`$ and $`ad-bc\ne0`$. Let $`H_1,\ldots,H_s`$ be any fixed list of integer affine forms with positive slopes. Fix any positive integer $`r`$. Then a set of integers $`n`$ of positive lower natural density satisfies

```math
(F(n)G(n))^r\mid \binom{2H_i(n)}{H_i(n)}
\qquad(1\le i\le s).
```

Only sufficiently large arguments are considered. The same result holds in every fixed arithmetic progression of positive common difference by substitution. Taking the two input forms to be distinct translates and the arguments to include both translates shows that two shifted **powers** can be required to divide both corresponding middle binomial coefficients.

## Smoothness

We use the windows and limits of the [pair proof](pair-density.md). Fix an integer $`L\ge2`$, to be chosen large at the end. Put

```math
S(m)=\mathbf{1}_{P^+(m)\le m^{1/L}},\qquad
\sigma=\rho(L),\qquad Z(n)=S(F(n))S(G(n)).
```

We have $`\mathbb E_{Y,X} Z(n)\to\sigma^2`$. Indeed set $`t=acn`$ and multiply each input by the other slope. By stability this gives $`S(t+bc)S(t+ad)`$ restricted to multiples of $`ac`$, up to negligible errors. The scaled window differs at the endpoints by bounded logarithmic weight. Apply (3) of [the prime-slope proof](stable-slopes.md) with the residue weight for $`ac`$ and replace the prime average by the coprime averages there. Expand around $`\sigma`$. A centered term has limit zero. For a single centered factor with zero shift use the zero rational projection directly. With a single nonzero shift use the mean ergodic theorem on each progression of the averaging variable. For a pair, fix a residue of that variable modulo both $`W`$ and $`ac`$ and translate away the first shift in the integral. The residue weight becomes a fixed translate of itself. The other shift has nonzero speed, since $`ad-bc\ne0`$, so the same mean ergodic argument applies. This proves the limit on every process subsequence.

## One prime and one test

Fix $`H(n)=u n+v`$ in the list. We treat a prime $`q\mid F(n)`$. Choose $`D\ge2`$ and a band with fixed $`0<\alpha<\beta<1/D`$. Write

```math
Q(n)=\{q\text{ prime}:q\mid F(n),\ F(n)^\alpha\lt q\le F(n)^\beta\},
\qquad
\theta_q(n)=\sum_{h=2}^D l_h H(n)/q^h
```

with fixed integer frequencies not all zero. We claim

```math
\mathbb E_{Y,X} Z(n)\sum_{q\in Q(n)}e(\theta_q(n))\longrightarrow0. \tag{1}
```

First, without the weight $`Z`$, every fixed nonzero multiple of the phase has average zero in the limit. Except for finitely many primes the condition $`q\mid F(n)`$ prescribes one class modulo $`q`$. Over the interval allowed by the band, write $`n=n_q+qz`$. At the last nonzero frequency index $`h_0`$ the numerator of the resulting increment, with denominator $`q^{h_0-1}`$, reduces modulo $`q`$ to $`u l_{h_0}`$ times the chosen multiplier. Hence complete periods vanish and all remainders cost $`O(X^{D\beta})`$ before normalization in an ordinary initial segment. The finitely many exceptions eventually leave the band. The mean of $`|Q|`$ tends to $`\log(\beta/\alpha)`$ by counting residue classes in the same way as in the [carry transfer](dilation-transfer.md). Restrict first to $`\eta X\lt n\le X`$ and use Mertens' estimate on the changing endpoints. Partial summation gives the window versions.

For the amplification use primes $`p\equiv1\pmod a`$ up to $`B`$, omitting the finitely many that divide $`ac(ad-bc)`$. For $`a=1`$ there is no progression restriction. Their reciprocal sum is asymptotic to $`(\log\log B)/\varphi(a)`$ by the prime number theorem in a fixed progression. The divisor count for $`p\mid F(n)`$ has limiting mean this reciprocal sum and variance at most that sum by counting residue classes. After insertion of the normalized count, substitute

```math
n=pt+(p-1)b/a,\qquad F(n)=p F(t),\qquad
aG(n)=p c F(t)+(ad-bc).
```

For fixed $`p`$ the normalized logarithmic weight changes by a factor $`1/p`$ with negligible total error. In fact shifting an endpoint by a fixed factor has bounded logarithmic cost, and the difference between $`1/(pt+(p-1)b/a)`$ and $`1/(pt)`$ is summable away from finitely many initial terms. Stability allows the first indicator to be replaced by $`S(F(t))`$, and the second by $`S(p c F(t)+ad-bc)`$. The band prime set is unchanged outside a null set. The phase is $`p\theta_q(t)+O_p(q^{-2})`$ since $`H(n)-pH(t)`$ is constant. The latter error is negligible since $`|Q|`$ is bounded and its primes tend to infinity.

Center the second indicator at $`\sigma`$. The constant part is negligible by the unweighted phase calculation and Cauchy–Schwarz, exactly as in (5) of the pair proof. For the centered part use (4) there with shift $`ad-bc`$ and the subset of primes just specified. The proof of (4) works for **any fixed nonzero shift** by the prime-slope theorem, and its estimate before normalization holds for every subset of the primes. The ratio of the two reciprocal normalizations is bounded. The argument of the maximum is now evaluated at the positive-slope progression $`z=c F(t)`$. A nonnegative average along this progression is bounded by a fixed constant times its unrestricted average, with negligible endpoint errors for each fixed $`B`$. Take a further subsequence supporting the limiting process for that unrestricted average whenever necessary. Thus the centered part tends to zero after letting $`B`$ grow. This proves (1). Interchanging the two forms gives the corresponding assertion for $`q\mid G(n)`$.

## Counting the missing carries

Fixed primes cause failures on a set of density zero. The valuations of the two forms are bounded in probability at each such prime, by first removing any common coefficient powers and then counting roots of the primitive linear forms modulo prime powers. The number of carries at $`H(n)`$ tends to infinity in probability, since this holds over all arguments and restriction to a fixed positive-slope progression preserves null sets.

Outside a fixed finite set, a prime dividing $`F(n)G(n)`$ divides only one form. Repeated primes above a cutoff $`M`$ have upper density $`O(1/M)`$ by summing the bounds $`X/q^2+1`$ up to $`q\ll\sqrt X`$ for either form. We can therefore work with simple prime factors. In band

```math
F(n)^{1/(D+1)}\lt q\le F(n)^{1/D},
\qquad D\ge L,
```

failure at a simple prime requires fewer than $`r`$ of the $`D-1`$ fractional parts $`\{H(n)/q^h\}`$, $`2\le h\le D`$, to be at least one half. The same finite box approximation as in (4) of the carry transfer, using (1) here, replaces this necessary test in the weighted sum by its volume

```math
w_{D,r}=2^{1-D}\sum_{i=0}^{r-1}\binom{D-1}{i}.
```

Truncate to finitely many bands before removing their thin upper-end strips. Binomial coefficients past the end of the row are taken as zero.

For clarity, the very small primes omitted by this truncation have vanishing total cost as the number of bands grows. Exclude primes dividing $`au`$ and let $`j=\lfloor\log X/\log q\rfloor`$. Among $`n`$ with $`q\mid F(n)`$ in a complete period modulo $`q^j`$, the bottom digit of $`H(n)`$ is fixed and the next $`j-1`$ digits are uniform independent. Each digit at least $`q/2`$ forces a carry. Counting residue classes gives at most

```math
O_r\left(\frac{X}{q}(1+j)^{r-1}(2/3)^{j-1}\right)
```

failures at a simple prime when $`q\le X`$. The prime reciprocal sum in each range of fixed $`j`$ is bounded. For $`q\le F(n)^{1/(D_0+1)}`$ with $`n\le X`$ we have $`j\ge D_0`$ for sufficiently large $`X`$ with $`D_0`$ fixed. Thus the tail tends to zero as $`D_0\to\infty`$. These ordinary upper bounds pass to the logarithmic windows. The same estimates hold for $`G`$.

Finally put $`\gamma_{L,r}=\sup_{D\ge L}(D+1)w_{D,r}`$, which tends to zero with $`L`$ for fixed $`r`$. The sum of the replacement weights over the distinct primes of $`F(n)`$ in these bands is at most $`\gamma_{L,r}`$, by charging each to $`\log q/\log F(n)`$. On $`Z=1`$ all prime divisors are within the smoothness range. A union bound over the two forms and $`s`$ arguments now gives a window lower bound

```math
\rho(L)^2\left(1-2s\gamma_{L,r}\right).
```

Choose $`L`$ large enough to make this positive. The final step of the pair proof gives positive lower natural density.
