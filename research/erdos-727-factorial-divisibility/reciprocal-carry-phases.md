# High carry phases from rational approximation of the reciprocal frequency

**Scope.** A joint high-phase law with one smoothness condition in [Erdős problem 727](README.md). It handles marks both at the smooth site and at other shifts. The phases are controlled by an additive estimate over one large prime variable that comes from the smoothness condition.

## Statement

Use the same smoothness condition, ordered distinct marked primes, and exponent windows as in the [low-phase law](low-carry-phases.md#joint-count). Write $`I_0=\{i:j_i=j_0\}`$ for the marks at the smooth shift and set $`\beta=\sum_{i\notin I_0}b_i`$. Require $`\sum_i b_i<1`$, every $`b_i<\alpha`$, and $`\beta<\alpha/5`$. For each mark choose a fixed finite set of levels $`\mathcal H_i`$ with every $`h\in\mathcal H_i`$ satisfying

```math
h\geq2,\qquad ha_i>1-\alpha+3\beta,\qquad hb_i\lt1-2\beta.
```

A level set may be empty. For each chosen phase fix an interval $`J_{i,h}\subseteq[0,1)`$. Then the number of incidences $`(n,\boldsymbol q)`$ in $`[X,2X)`$ with the anchor $`X^\alpha`$-smooth, all marked divisibilities $`q_i\mid n+j_i`$, and all phases $`\{n/q_i^h\}\in J_{i,h}`$, divided by $`X`$, tends to

```math
\left(\prod_{i,h}|J_{i,h}|\right)
\int_{\prod_i(a_i,b_i]}
 \rho\left(\frac{1-\sum_{i\in I_0}u_i}{\alpha}\right)
 \prod_i\frac{du_i}{u_i}.
```

For example, with $`\alpha=3/5`$ and one mark at another shift in the exponent window $`(0.029,0.031]`$, the hypotheses allow all levels from 18 through 30. The earlier [short-interval argument](high-carry-phases.md) for this window reaches only levels starting at 27, using $`\gamma<2\alpha/5`$. The two results have different upper limits for the levels.

## Rational approximation near a progression character

Let $`a_0/d_0`$ be a reduced fraction with $`d_0\geq1`$ and let $`\lambda\ne0`$ be real with $`d_0^2|\lambda|`$ sufficiently small. There is a reduced fraction $`A/d`$ such that

```math
 d\asymp \frac1{d_0|\lambda|},\qquad
 \left|\frac{a_0}{d_0}+\lambda-\frac{A}{d}\right|\leq \frac1{d^2}.
```

Put $`d_*=(d_0|\lambda|)^{-1}`$ and $`t=\mathop{\mathrm{sgn}}(\lambda)`$. Choose $`d`$ within $`d_0/2`$ of $`d_*`$ satisfying $`a_0d\equiv-t\pmod{d_0}`$. If $`d_0=1`$ the congruence is void. Set $`A=(a_0d+t)/d_0`$. Any common divisor of $`A,d`$ divides $`t`$. The approximation error equals $`|d-d_*|/(d_0 d d_*)`$, which is at most $`d^{-2}`$ since $`d/d_*<2`$.

## Using the approximation in the prime sum

Use inclusion-exclusion for the prime divisors of $`n+j_0`$ exceeding $`X^\alpha`$, just as in the [low-phase proof](low-carry-phases.md#factoring-out-a-large-prime-at-the-smooth-shift). For each nonempty selection write $`n+j_0=mp`$, with $`p`$ the largest selected prime, and let $`S`$ be the other selected primes. For fixed $`m,S`$ the interval for $`p`$ is $`(L,U]`$ with $`L\geq X^\alpha`$ and $`U=(2X+O(1))/m`$. There are boundedly many $`S`$ for each $`m`$. Put $`R_0=\prod_{i\in I_0}q_i`$ and $`R_1=\prod_{i\notin I_0}q_i`$. We require $`R_0\mid m`$ and $`(R_1,m)=1`$. The tests at the other shifts give one reduced class of $`p\bmod R_1`$.

Consider a fixed nonzero character of the marked phase torus with integral coefficients $`c_{i,h}`$. Its frequency as a function of the prime $`p`$ is $`mf(\boldsymbol q)`$, where

```math
f(\boldsymbol q)=\sum_{i,h}\frac{c_{i,h}}{q_i^h}.
```

There is a fixed $`\eta>0`$ such that $`|f|\ll X^{-1+\alpha-3\beta-3\eta}`$ on the whole box. We may also assume $`|f|\geq X^{-1+2\beta+\eta}`$ except on tuples of reciprocal weight $`o(1)`$. To see this, fix all but one prime variable $`q`$ with a nonzero coefficient and let $`h_*`$ be its lowest nonzero level. On a dyadic interval $`Q<q\leq2Q`$, the derivative of $`f`$ as a function of $`q`$ has constant sign and modulus comparable to $`Q^{-h_*-1}`$ for all large $`X`$. Take $`\eta`$ small enough that $`h_*b_i<1-2\beta-3\eta`$ for every possible chosen level. The exceptional integers in that dyadic interval then lie in an interval of length $`O(QX^{-2\eta})`$. Their reciprocal weight in that variable is $`O(X^{-2\eta}+1/Q)`$. Summing dyadic intervals and the other reciprocal prime weights gives the result. The actual incidence count on exceptional tuples is $`o(X)`$, since the divisibility conditions alone give at most $`X/(R_0R_1)+1\ll X/(R_0R_1)`$ per tuple. Each $`n`$ contributes boundedly many times in the inclusion-exclusion.

For all remaining tuples expand the congruence as an additive-character average of frequencies $`a_0/d_0+\lambda`$ with $`d_0\mid R_1`$ and $`\lambda=mf`$. Since $`m\ll X^{1-\alpha}`$ and $`d_0\leq X^\beta`$, we have $`d_0^2|\lambda|\ll X^{-\beta-3\eta}`$. Apply the preceding approximation, giving

```math
 d\gg X^{2\beta+3\eta},qquad
 d/U\ll (X|f|)^{-1}\leq X^{-2\beta-\eta}.
```

By [Vaughan's estimate in Koukoulopoulos, Theorem 23.8](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf), the sum of $`\Lambda(t)e((a_0/d_0+\lambda)t)`$ up to any endpoint at most $`U`$ is bounded by

```math
O\big((Ud^{-1/2}+U^{4/5}+(Ud)^{1/2})(\log(2U))^4\big),
```

where $`e(x)=e^{2\pi i x}`$. The first and third terms save a power of $`X`$ relative to $`U/R_1`$ by the bounds on $`d`$. The middle term saves a power since $`\beta<\alpha/5`$. Removing prime powers and partial summation give the same power saving in the ordinary prime sum, possibly with a smaller saving. Averaging over congruence characters preserves this estimate. Summing over $`m`$ with $`R_0\mid m`$, and over $`S`$ and the tuples, costs at most $`O(X\log X\sum_{\boldsymbol q}1/(R_0R_1))`$ before the power saving. Thus the nonzero character contributes $`o(X)`$ for every nonempty inclusion-exclusion term.

## The zero character and the smooth condition

For the zero character we need only the prime count in one class $`p\bmod R_1`$. For each $`m,S`$, there are boundedly many ordered anchored prime choices dividing $`m`$ because their exponents are bounded away from zero. With these fixed, there are at most $`r!`$ ordered off-anchor choices per modulus $`R_1`$. The classical Bombieri–Vinogradov theorem with a maximum over endpoints and classes gives total error $`O_A(U(\log X)^{-A})`$ for each $`m,S`$, since $`R_1\leq X^\beta`$ and $`U\geq X^\alpha`$. If $`R_1=1`$ there is no progression error. The surviving main term is $`(\pi(U)-\pi(L))/\varphi(R_1)`$ when $`R_0\mid m`$ and $`(m,R_1)=1`$. Replacing $`\varphi(R_1)`$ by $`R_1`$ and dropping the last coprimality test costs $`o(X)`$, using the harmonic sum over $`m`$ divisible by $`R_0`$ and an additional marked prime, as in the low-phase proof.

The term with an empty selection of large primes follows from the [unconditional joint phase law](joint-phases.md). Hence inclusion-exclusion gives the Dickman cofactor weight in the zero character and zero in the nonzero characters. Trigonometric approximation gives the claimed rectangle law.
