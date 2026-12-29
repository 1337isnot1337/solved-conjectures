# How small the components of a binary fiber remain under bounded moves

Fix $`C,\kappa>0`$ and an integer $`t\ge2`$. At a prime $`p`$ put $`Q=\ln p`$, $`n=\lceil CQ\rceil`$ and take $`x\in\mathbb F_p^\times`$ of order at least $`\kappa n`$. Give each binary word $`u`$ the endpoint $`u(x)=\sum_{i<n}u_i x^i`$. Join words of the same endpoint when they differ at at most $`t`$ sites. For every sufficiently large prime there is a uniform bound on the largest component,
```math
          2^{-n}\max_{\mathcal C}|\mathcal C|\le e^{-c n},
          \qquad c=c(C,\kappa,t)>0.                                      \tag{1}
```
Allowing any number of successive moves is part of the definition. At the original width $`C=1/\ln2`$, order greater than $`\sqrt p`$ suffices. An endpoint of probability $`e^{-E_y}`$ therefore contains at least $`e^{cn-E_y}`$ different components. The earlier short-rule theorem used a polynomial invariant to bound the unmatched fraction for one bit. Here the invariant gives an exponential bound on the probability of each component and on its sections. See also *How many bits a first-bit matching must change*, “Arbitrary compositions of short rules.”

## A certificate shared by the bounded moves

Let $`u_n`$ be the collision probability for two independent fair words, and put $`h=-\ln(u_n)/n`$. Write $`m_n`$ for the largest endpoint probability. One has $`u_n\le m_n\le\sqrt{u_n}`$. If $`h`$ exceeds a sufficiently small positive constant, the last inequality already proves (1). Below that constant the every-prime inverse at the observed atom supplies a monic irreducible polynomial $`P`$ of a nontorsion algebraic unit $`\alpha`$, with $`P(x)=0\bmod p`$,
```math
          d=\deg P\ll_{C,\kappa}nh/\ln(2+1/h),
          \qquad H=\ln M(P)\ll_{C,\kappa}h .
```
Here $`M`$ denotes Mahler measure. The order hypothesis excludes the cyclotomic alternative at small $`h`$. [Inverse at the observed atom and the order alternative](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

In this case the following holds for every integer rule width $`L\ge1`$ with
```math
                        d\ln t+(L-1)H\lt Q.                               \tag{2}
```
After decreasing the threshold on $`h`$ in terms of $`C,\kappa,t`$, this includes $`L=n`$ and every $`L\le c'Q/h`$ for a sufficiently small $`c'>0`$. A length-$`L`$ signed polynomial $`F`$ of weight at most $`t`$ vanishing at $`x`$ must vanish at $`\alpha`$: otherwise its nonzero integral norm is divisible by $`p`$ and its absolute value is at most $`t^d e^{(L-1)H}\lt p`$. The same holds after translating the sites, by first removing the smallest exponent.

If these rules include a nonzero word, let $`D`$ be the primitive positive-leading gcd of all nonzero integral multiples of $`P`$ of squared coefficient norm at most $`t`$, with their monomial factors removed. Every signed rule in the window is divisible by $`D`$ after translation. At least one such trimmed rule has leading and constant coefficients of absolute value one. Thus $`D`$ is monic with unit constant term. The short-multiple gcd theorem gives $`\ln M(D)\ge\gamma_t>0`$ with $`\gamma_t`$ depending only on $`t`$. Its input is a bounded list: every short multiple decomposes into translates of minimal vanishing subsums on disjoint supports, and the unit-equation bound gives only boundedly many such subsums up to translation for this fixed coefficient budget. Their gcd contains $`P`$, so the bounded-input sparse gcd theorem applies. [Gcd of all short multiples, (1)](the-entire-ideal-of-short-prime-period-vectors.md) · [Uniform gap for a gcd of sparse inputs](a-uniform-gap-for-factors-isolated-by-sparse-polynomial-arithmetic.md)

Every sum of integer Laurent translates of the rules is zero modulo $`D`$. Thus arbitrary compositions preserve the remainder of the initial word in $`\mathbb Z[T,T^{-1}]/(D)`$. Since $`D`$ is monic with constant coefficient $`\pm1`$, this quotient has free additive group of rank $`\deg D`$ and $`T`$ is invertible there. If there is no nonzero rule, the words themselves are preserved.

## The probability of a remainder on any mask

For every finite set $`I`$ of exponent sites, assign fair independent binary digits on $`I`$ and fix all other digits. At every prescribed remainder $`y`$,
```math
 \Pr\!\left(\sum_{i\in I} B_iT^i=y\bmod D\right)
       \le \left(\frac{Z_{\sigma/M(D)}}{Z_\sigma}\right)^{|I|}
       \le e^{-c_t|I|},\qquad
 Z_s=\sum_{j\in\mathbb Z}e^{-j^2/(2s^2)},\quad \sigma=1/2.             \tag{3}
```
A fixed exterior sum only translates $`y`$. Negative exponents can be shifted into the nonnegative range without affecting the maximum. In particular (3) bounds even those component sections whose connecting paths may leave the chosen mask, or use integer linear combinations of the permitted rules.

To prove (3), integrate over the characters of the free additive group of the quotient. At a character whose value on $`T^i`$ is $`e^{2\pi i v_i}`$, the absolute value of the $`i`$th fair-bit factor is $`|\cos(\pi v_i)|\le e^{-\pi^2\|v_i\|_{\mathbb R/\mathbb Z}^2/2}`$. The normalized characteristic function of the integer Gaussian with scale $`\sigma`$ is at least $`e^{-2\pi^2\sigma^2\|v_i\|_{\mathbb R/\mathbb Z}^2}`$. Indeed, center $`v_i`$ in the Poisson summation formula, pair the translates indexed by $`j`$ and $`-j`$ in the periodized Gaussian and use $`\cosh z\ge1`$. With $`\sigma=1/2`$ the two exponents agree. The product of the Gaussian factors is nonnegative. Its Haar integral is
```math
  Z_\sigma^{-|I|}\sum_{\substack{F\in\mathbb Z^I\\D\mid F}}
                    e^{-\|F\|_2^2/(2\sigma^2)} .
```

Reflect the roots of $`D`$ inside the unit circle, with multiplicities, to form a polynomial $`D_{\mathrm{out}}`$ having the same absolute value on that circle and $`|D_{\mathrm{out}}(0)|=M(D)`$. Writing each integral relation $`F=D U`$ gives an integral cofactor. Choose an echelon basis for the lattice of possible cofactors in increasing order of their lowest nonzero coefficient sites. Its rank $`j`$ is at most $`|I|`$. The coefficient of $`D_{\mathrm{out}}U`$ at each pivot is the corresponding integer parameter times a number of absolute value at least $`M(D)`$, plus a function of earlier parameters. Parseval gives $`\|F\|_2=\|D_{\mathrm{out}}U\|_2`$. Keep just the pivot coefficients in the squared norm and sum the Gaussian successively from the last pivot. Each one-dimensional shifted sum is bounded by the centered sum, by Poisson summation. The numerator is at most $`Z_{\sigma/M(D)}^j\le Z_{\sigma/M(D)}^{|I|}`$. This calculation applies to reducible polynomials and repeated factors alike. Taking $`c_t=\ln(Z_\sigma/Z_{\sigma e^{-\gamma_t}})>0`$ proves (3). In the case of no rule, a prescribed word has section probability at most $`2^{-|I|}`$. Taking $`I=[0,n)`$ completes (1). [Reflected Gaussian sum on an arbitrary set of powers, (3)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

## The cost of moving between components

Permit any endpoint-preserving move on the $`n`$ bits. Charge its full Hamming distance if it changes more than $`t`$ bits and zero otherwise. There are constants $`\delta,c_1>0`$ depending only on $`C,\kappa,t`$ such that from every initial word the proportion of the entire cube reachable with total charge at most $`\delta n`$ is at most $`e^{-c_1n}`$.

In the small-$`h`$ case the free moves preserve the remainder in (3). The sum of the charged move vectors is an integral vector of one-norm at most $`S=\lfloor\delta n\rfloor`$. There are at most $`2^S\binom{n+S}{S}`$ such vectors, by counting absolute values and assigning the signs on the occupied sites. Each possible final remainder costs at most $`e^{-c_t n}`$ in uniform probability. If there is no free move, the same argument uses singleton words instead of remainders. Choose $`\delta`$ small enough that the logarithm of the vector count is at most $`\tfrac12 n\min(c_t,\ln2)`$. In the other case even the entire initial endpoint fiber has exponentially small probability.

Consequently, for independent fair words conditioned to collide, the probability of a path between them of charge at most $`\delta n`$ is at most $`\exp[-c_1 n]/u_n`$. For a specified endpoint of mass $`e^{-E_y}`$ the fraction reachable from any one of its words is at most $`\exp[E_y-c_1n]`$. If all individual moves change at most $`R`$ sites, a pair outside this exceptional set needs more than $`\delta n/R`$ charged moves on every connecting path. For $`E_y=o(n)`$ almost every pair has this property. This complements the ordered paths of $`O(\sqrt{n/E_y})`$ moves known at radius of order $`\sqrt{nE_y}`$ when $`\ln n=o(E_y)=o(n)`$. The estimates allow the full endpoint fiber to have subexponential probability cost. [Ordered paths inside a large fiber](how-far-binary-words-must-move-inside-one-fiber.md#short-paths-which-follow-the-original-order-of-the-digits)
