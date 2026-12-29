# Small Mahler measure and the supports of exact signed relations

Let $`P`$ be the minimal polynomial of an algebraic unit $`\alpha`$, and put $`m=\log M(P)`$. In length $`N`$ let $`S_N(P)`$ consist of those binary masks whose ones can be assigned signs so that the resulting polynomial vanishes at $`\alpha`$. Include the zero mask. Let $`r_N`$ be the greatest Hamming distance of a mask to $`S_N(P)`$. Concatenating two signed multiples gives another, so $`r_{N+L}\le r_N+r_L`$ and $`\rho(P)=\lim_{N\to\infty}r_N/N`$ exists.

For every such $`P`$, with all logarithms natural and the expression at zero defined by continuity,
```math
 \rho(P)\le\sqrt{2m},\qquad
 \rho(P)\log\frac{2\mathrm e}{\rho(P)}
 \ \ge\ \min\left\{\frac{\log2}{2},\frac{m}{24}\right\}.
```
Thus along any sequence of algebraic units, $`M(P)\to1`$ if and only if $`\rho(P)\to0`$. Lehmer's conjecture is equivalent to a uniform positive lower bound on this worst distance for noncyclotomic reciprocal irreducible polynomials of even degree. Smyth handles every nonreciprocal irreducible unit, and inverse pairing forces even degree for the remaining noncyclotomic factors. Multiplicativity and the bounds from the leading and constant coefficients remove the other integer polynomials. The detailed reduction also allows any fixed degree divisibility condition and gives the equivalent bound on trace conjugates. [Proof of the arithmetic reduction](forcing-even-degree-in-lehmers-problem.md#reduction-of-the-general-gap). [Smyth's theorem](https://doi.org/10.1112/blms/3.2.169).

## Approximating every prescribed support

There are at most $`C_P(N+1)^{\deg P}\exp(Nm)`$ distinct values at $`\alpha`$ of length-$`N`$ binary words. This follows from Breuillard and Varjú's support bound by translating and rescaling the digits. A largest fiber $`F`$ of evaluation has uniform probability $`p`$ satisfying $`-\log p\le Nm+O_P(\log(N+1))`$. [Breuillard and Varjú, Lemma 16](https://arxiv.org/pdf/1510.04043#page=18).

Couple a uniform point $`Y`$ of $`F`$ to a uniform point $`X`$ of the cube. At each step maximally couple the next conditional digit of $`Y`$ with a fair coin, keeping the fair marginal for every joint past. Conditional Pinsker, Cauchy–Schwarz and the entropy chain rule give
```math
 \mathbb E\,d(X,Y)
 \le \sqrt{\frac N2\sum_i\mathbb E D\bigl(\mathcal L(Y_i\mid Y_{\lt i})\,\|\,\mathrm{Bern}(1/2)\bigr)}
 =\sqrt{\frac N2\log(1/p)} .
```
For any mask $`v`$, sample $`Y'`$ from the same coupling conditional on the uniform point $`X\oplus v`$. The triangle inequality gives $`\mathbb E\,d(v,Y\oplus Y')\le 2\sqrt{(N/2)\log(1/p)}`$. The integer difference $`Y-Y'`$ vanishes at $`\alpha`$ with precisely this support $`Y\oplus Y'`$. At least one realization attains the distance bound, proving the first inequality after division by $`N`$ and passage to the limit.

## Bounding every fiber after taking a power

Let $`\gamma`$ be an algebraic unit with $`M(\gamma)\ge64`$. For every $`n`$ and every value $`z`$, at most $`2^{n/2}`$ words with digits in $`\{-1,0,1\}`$ take value $`z`$ at $`\gamma`$.

Indeed, let $`D`$ be a uniform digit on $`\{0,\ldots,7\}`$, let $`G`$ be an independent standard Gaussian, and write $`h`$ for differential entropy. The discrete entropy of a length-$`n`$ evaluation with independent such digits is at least
```math
 n\sup_{t>0}\bigl(h(tM(\gamma)D+G)-h(tD+G)\bigr).
```
The cited bound is for the entropy rate. Subadditivity bounds every finite normalized entropy below by that rate. The scalar difference is nondecreasing in $`M(\gamma)`$ by Gaussian data processing. [Breuillard and Varjú, Proposition 13 and Lemma 14](https://arxiv.org/pdf/1510.04043#page=14).

At $`t=1/8`$, rounding $`(8D+G)/8`$ to the nearest digit has error probability $`p_0\le 2e^{-8}<1/1000`$. The upper bound for entropy at fixed variance, $`\mathrm{Var}(D)=21/4`$, and Fano's inequality give
```math
 h(8D+G)-h(D/8+G)
 \ge \log8-H_2(p_0)-p_0\log7-\tfrac12\log(1+21/256)
 >\log(10/\sqrt2).
```
Here $`H_2`$ is binary entropy in nats. The loss $`H_2(p)+p\log7\le p\log(7\mathrm e/p)<1/100`$ at $`0<p\le1/1000`$, the variance loss is smaller than $`21/512`$, and $`\log(8\sqrt2/10)>1/10`$.

Take one eight-digit word per distinct value. There are at least $`(10/\sqrt2)^n`$ choices by the entropy bound. Add these representatives coordinatewise to the signed words with evaluation $`z`$. The evaluation of the sum recovers the representative, and subtraction recovers the signed word. The sum has only ten possible digits. This proves the stated bound for every fiber. [Exact finite checks and rational entropy margins](verify_signed_support_patterns.py).

## Independent residue classes and sparse witnesses

Suppose $`m>0`$. For each power of two $`k`$ set $`e_k=[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$. Each doubling multiplies $`e_k`$ by one or two, because $`\alpha^k`$ satisfies a quadratic over $`\mathbb Q(\alpha^{2k})`$. Hence $`k/e_k`$ stays constant or doubles. It starts at one and tends to infinity since $`e_k\le\deg P`$. Choose the first such $`k`$ with $`(k/e_k)m\ge\log64`$. Write $`e=e_k`$ and $`\gamma=\alpha^k`$. Each embedding of $`\mathbb Q(\gamma)`$ extends to exactly $`e`$ embeddings of $`\mathbb Q(\alpha)`$, giving $`\log M(\gamma)=(k/e)m`$. When $`m<\log64`$ we have $`k/e<2\log64/m`$.

Take $`N=nk`$ and allow the target mask to vary at indices $`ki+s`$ with $`0\le i<n`$ and $`0\le s<e`$, with zeros elsewhere. There are $`2^{ne}`$ target masks. After fixing the signed digits outside these positions, the vanishing condition specifies a value for
```math
 \sum_{s=0}^{e-1}\alpha^s W_s(\gamma),
 \qquad W_s(X)=\sum_{i=0}^{n-1} w_{ki+s}X^i.
```
Since $`1,\ldots,\alpha^{e-1}`$ are independent over $`\mathbb Q(\gamma)`$, each $`W_s(\gamma)`$ is uniquely determined if a completion exists. The signed fiber bound gives at most $`2^{ne/2}`$ completions.

For an exact mismatch set $`E`$ of size $`j`$, the outside digits are zero except at the positions of $`E`$ outside the free set, where each sign has two choices. Given a signed completion and $`E`$, the target is determined. Thus the fraction of these targets within distance $`t`$ of $`S_N`$ is at most
```math
 2^{-ne/2}\sum_{j=0}^t {N\choose j}2^j .
```
For $`t>0`$ put $`x=t/(2N)`$. The sum is at most $`x^{-t}(1+2x)^N\le(2\mathrm eN/t)^t`$; at zero it equals one. With $`t=r_N`$ all targets are covered. Passing to $`n\to\infty`$ gives $`\rho\log(2\mathrm e/\rho)\ge(e/2k)\log2`$. For $`k=1`$ the right side is $`(\log2)/2`$. Otherwise it exceeds $`m/24`$, proving the second inequality. For any smaller proposed distance fraction with strict inequality, an exponentially small proportion of these targets can be covered. The case $`m=0`$ follows from the upper bound.

The remaining question is whether a fixed $`\delta>0`$ works for all noncyclotomic reciprocal irreducibles of even degree. One must find masks of arbitrarily large lengths at relative distance at least $`\delta`$ from the signed supports, uniformly across all those polynomials. The bounds above yield positive distances for individual polynomials. A single computable sequence suffices after passing to a representative of the same measure. [Fixed-sequence equivalence](one-binary-sequence-for-every-small-reciprocal-measure.md).
