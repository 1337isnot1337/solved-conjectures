# How much fair binary collision mass stays away from the Fourier zeros

Let $`a_1,\ldots,a_n\in\mathbb F_p`$ with $`p`$ odd. Write $`W=\sum_i B_i a_i`$ for independent fair bits, $`u=\Pr(W=W')`$ for an independent copy $`W'`$, and $`E=-\ln u`$. For a frequency $`h`$ put $`\theta_i=ha_i/p\bmod1`$, $`F(h)=\prod_i\cos^2(\pi\theta_i)`$, and $`\nu(h)=F(h)/(pu)`$. Parseval makes $`\nu`$ a probability law. For $`0<\rho\le1/4`$ let $`B(\rho)`$ be the frequencies with $`\|\theta_i\|_{\mathbb R/\mathbb Z}\le\rho`$ at every site. There is an absolute $`C`$ such that

```math
 \frac1p\sum_{h\in B(\rho)}F(h)\ \ge\ u^{C\ln(2/\rho)}.                 \tag{1}
```

In particular, excluding a fixed neighborhood of the antipode at every site costs at most a constant multiple of $`E`$ in the negative logarithm. At a geometric multiplier of high order, this loss can be proportional to $`E`$ at the original width $`n=\lceil\log_2 p\rceil`$. A nonzero one-site list gives $`u=1/2`$ and a left side of order $`\rho`$ when $`p\rho\ge1`$, so the logarithmic dependence on the inverse radius is necessary for arbitrary lists. An earlier short-arc bound uses the support size and the maximum number of binary-independent positions. [A support-based short-arc bound](many-independent-frequencies-put-every-power-in-one-short-arc.md)

## Visits to the antipode under the collision law

The Walsh transform on the fair input cube gives, for $`t_i=\tan^2(\pi\theta_i)`$ and $`0\le s\le1`$,

```math
 \mathbb E_\nu\prod_i(1+s t_i)\le \exp\!\left(\frac{2sE}{1+s}\right),
 \qquad \mathbb E_\nu\sum_i t_i\le 2E.                                   \tag{2}
```

Indeed let $`f_y(b)=\mathbf1_{\{\sum b_i a_i=y\}}`$ and $`p_y=\mathbb E f_y`$. For a subset $`A`$ of sites, Parseval on the residues identifies $`\sum_y|\widehat f_y(A)|^2`$ with the uniform frequency mean of $`F\prod_{i\in A}t_i`$. The Walsh signs change precisely those sites’ Fourier factors from squared cosines to squared sines. Weight the subsets by $`s^{|A|}`$ and sum. The Bonami–Beckner inequality $`\|T_{\sqrt s}f_y\|_2\le\|f_y\|_{1+s}`$ bounds this sum by $`\sum_y p_y^{2/(1+s)}\le u^{(1-s)/(1+s)}`$, by log convexity between moments one and two. Division by $`u`$ and the right derivative at zero give (2). [Bonami–Beckner hypercontractivity, lecture 16](https://www.cs.cmu.edu/~odonnell/boolean-analysis/lecture16.pdf)

Let $`N_\delta(h)`$ count sites at distance at most $`\delta`$ from $`1/2\bmod1`$, where $`0<\delta\le1/4`$. For any positive integer $`j`$ and $`0\le s\le1`$,

```math
 \nu\{N_\delta\ge j\}
 \le \frac{\exp(2sE/(1+s))}{(1+s\cot^2(\pi\delta))^j}.
 \qquad
 E\ge\min\left\{\ln\frac{p}{2K},\frac j4\cot^2(\pi\delta)\right\},
 \quad K=\#\{h:N_\delta(h)\lt j\}.                                         \tag{3}
```

The first bound tests (2) on the event. For the second, if $`u\ge2K/p`$, at least half the collision mass is outside the $`K`$ frequencies, since $`F\le1`$. In particular, taking $`j=1`$ in the first-moment estimate, a sufficiently small antipodal radius $`c/\sqrt{1+E}`$ leaves at least half the collision mass with no visits. Equation (1) treats fixed radii even when $`E`$ grows.

## The collision cost of removing one summand

Take independent symmetric random variables $`X_i`$ on a finite abelian group, each with $`\Pr(X_i=0)\ge c>0`$. Let $`m`$ be the law of their sum, let $`Z=\sum_y m(y)^2`$, and let $`Z_{-i}`$ be the collision probability after omitting site $`i`$. Then

```math
 \sum_i (Z_{-i}-Z)\ \le\ 16c^{-2}Z\ln(1/Z).                             \tag{4}
```

To prove this, fix $`i`$, let $`f`$ be the law of the other summands and $`\mu`$ the law of $`X_i`$. Put $`f_a=f(y-a)`$. At $`m(y)>0`$, the posterior law of $`X_i`$ given the sum $`y`$ has density $`f_a/m(y)`$ relative to $`\mu`$. Its relative entropy $`K_i(y)`$ is the $`\mu`$-mean of $`\psi(f_a/m(y))`$, where $`\psi(t)=t\ln t-t+1`$. On $`[0,1/c]`$ one has $`\psi(t)\ge c(t-1)^2/2`$. Whenever $`f_a\le f_0`$, both ratios lie in this interval because $`m(y)\ge cf_0`$. Keeping the downward terms and, separately, the term $`a=0`$ gives

```math
 m(y)^2 K_i(y)\ \ge\ (c^2/8)
      \sum_{a:f_a\le f_0}\mu(a)(f_a-f_0)^2 .
```

Indeed $`(f_a-f_0)^2\le2(f_a-m(y))^2+2(f_0-m(y))^2`$. At $`m(y)=0`$ the right side is zero. After summing in $`y`$, symmetry of $`\mu`$ makes the downward sum half the full difference sum. The latter dominates $`\sum_y\mathop{\mathrm{Var}}_{a\sim\mu}(f(y-a))=Z_{-i}-Z`$. Summing over $`i`$, the sum of posterior marginal relative entropies is at most the joint posterior relative entropy against the product prior, which is $`\ln(1/m(y))`$. Finally the relative entropy of $`m(y)^2/Z`$ against $`m(y)`$ gives $`\sum_y m(y)^2\ln(1/m(y))\le Z\ln(1/Z)`$. This proves (4).

## A compactly supported Fourier test

Write $`q(t)=\cos^2(\pi t)`$. Choose a nonzero nonnegative smooth even bump in $`[-1/10,1/10]`$ on the circle. Normalize its autocorrelation to take the value one at zero and call it $`b(t)`$. It is nonnegative, supported in $`[-1/5,1/5]`$, and has nonnegative summable Fourier coefficients. Put $`g=qb`$ and $`\phi_s=(1-s)q+sg`$ for $`0\le s\le1`$. Each $`\phi_s`$ is the characteristic function of a symmetric integer digit. Its probability at zero is bounded below by a fixed $`c>0`$, using the smaller of the two constant Fourier coefficients. Multiplication of the digit by $`a_i`$ and reduction modulo $`p`$ retain this lower bound. As $`1-b(t)=O(\|t\|^2)`$ at the origin and $`0\le g\le\phi_s\le q\le1`$,

```math
 2\phi_s(t)(q(t)-g(t))\le C_0(1-\phi_s(t)^2)
```

uniformly. Let $`Z_s=p^{-1}\sum_h\prod_i\phi_s(\theta_i)^2`$, the collision probability of the sum of these independent digits. Differentiating the finite product and using (4) gives $`-Z_s'\le C_0\sum_i(Z_{s,-i}-Z_s)\le C_1 Z_s\ln(1/Z_s)`$. Grönwall gives $`Z_1\ge Z_0^{\exp(C_1)}`$, and $`Z_0=p^{-1}\sum_h F(h)^2\ge u^2`$. The function $`G(h)=\prod_i g(\theta_i)^2`$ is supported on $`B(1/5)`$ and satisfies $`0\le G\le F`$. This proves (1) at radius $`1/5`$.

Apply that result to the expanded list $`2^j a_i`$, $`0\le j<k`$, with $`k`$ the least positive integer such that $`2^{1-k}/5\le\rho`$. Its collision probability is at least $`u^k`$, by requiring a separate equality in each of the $`k`$ independent lists. If all the doubled phases have magnitude at most $`1/5`$, their centered representatives double without wrapping, so the original phases have magnitude at most $`2^{1-k}/5`$. The expanded test is bounded by the original $`F`$. This proves (1) with an absolute constant. The test has nonnegative Fourier coefficients summing to one. Thus under any starting-frequency law whose nontrivial character means have magnitude at most $`\epsilon`$, the restricted mean of $`F`$ is at least $`u^{C\ln(2/\rho)}-\epsilon`$. This applies in particular to each prescribed multiplicative segment with polynomially small additive bias. [Character bounds for multiplicative windows](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#heat-averages-on-multiplicative-windows)

## Sharpness at logarithmic width

For high-order reductions of the golden ratio $`\varphi`$ at $`n=\lceil\log_2p\rceil`$, fix $`\rho=1/5`$. On $`B(\rho)`$ the centered representatives satisfy the Fibonacci recurrence over the reals, since the integer carry has magnitude at most $`3/5`$. Their weighted mass is at most $`O(p^{-1}+\varphi^{-n})`$, by the zero-carry Gaussian upper bound. The unrestricted mass is at least $`c\varphi^{-n}(1+c')^{\lfloor(n-2)/L\rfloor}`$ for absolute $`c,c'>0`$ and fixed $`L`$, by the independent separated carry construction. Since $`p^{-1}=o(\varphi^{-n})`$, the fraction of collision mass on this fixed no-defect set is $`\le e^{-c''n}`$. Such high-order reductions occur on a positive proportion of the primes in each sufficiently large dyadic interval. As $`E\le n\ln2`$, an $`o(E)`$ loss in the logarithm cannot hold uniformly. [The homogeneous bound and the separated golden-ratio carries, formulas (2) and (4)](when-repeated-fair-binary-words-have-the-homogeneous-gaussian-profile.md)

The linear dependence on $`E`$ in (2) is also necessary at the original width. There are arbitrarily large $`n`$ and primes $`p=2^n-O(2^{0.99n})`$ with $`\mathrm{ord}_p(2)>\sqrt p`$. At $`x=2`$ write $`M=2^n`$. The original integer endpoint is uniform on $`[0,M)`$, so its modular collision is $`u=M^{-1}(1+O((M-p)/M))`$. Deleting any one bit gives a uniform set of $`M/2`$ integers in the same interval. At most $`M-p`$ unordered pairs in that set coincide modulo $`p`$, and its collision is $`u_{-i}=(2/M)(1+O((M-p)/M))`$, uniformly in the bit. Since $`F t_i=F_{-i}-F`$ with $`F_{-i}`$ the product after deleting site $`i`$, one obtains

```math
 \mathbb E_\nu\sum_i t_i=(1+o(1))n
   =\left(\frac1{\ln2}+o(1)\right)E,\qquad
 \nu(h\ne0)=O((M-p)/M).
```

Thus frequencies of collectively vanishing collision mass can account for the whole first moment. [The requisite short-interval primes, formula (1)](the-centered-gaussian-and-the-fair-binary-collision-near-a-power-of-two.md)
