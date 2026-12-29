# Where the complex zeros of the original binary return accumulate

Let $`a_0,\ldots,a_{n-1}`$ be nonzero steps in $`\mathbb F_p`$ at an odd prime. Write $`c_i(h)=\cos(2\pi h a_i/p)`$ and use $`\mathbb E_h`$ for uniform averaging. Let $`u=e^{-E}`$ be the probability that two independent fair binary subset sums agree, and $`Y`$ the number of distinct sums. Define the polynomial and the cosine minimum by

```math
 D(z)=\mathbb E_h\prod_{i=0}^{n-1}(1+z c_i(h)),\qquad
 V(h)=\frac1n\sum_{i=0}^{n-1}c_i(h),\qquad a=-\min_h V(h)\in[0,1].
```

At a geometric list $`a_i=x^i`$, $`D(z)`$ is the exact weight of paths returning to zero after $`n`$ steps of the affine walk $`v\mapsto xv+e`$. Give $`e=0`$ weight one and $`e=1,-1`$ weight $`z/2`$ each. The endpoint is the signed word in reverse order, and expanding the cosine product counts that word with its weight. Thus $`D(0)=1`$, its coefficients are nonnegative, and $`2^{-n}D(1)=u`$. Let $`T_z`$ be this weighted transition matrix and $`T_z^{(0)}`$ its principal submatrix after removing vertex zero. Cramer's rule in the formal time variable $`w`$ gives

```math
 D_x(z)=(T_z^n)_{00}=[w^n]\frac{\det(I-wT_z^{(0)})}{\det(I-wT_z)}.
```

The zeros below are taken in the step weight $`z`$ of this one resolvent coefficient. The eigenvalues at a fixed step weight enter through the determinant polynomials in $`w`$.

## The limiting measure in a shrinking annulus

Along **any** sequence of such lists and scales with $`r\to0`$ and $`(E+1)/(nr)\to0`$, every continuous compactly supported test function $`f`$ on $`\mathbb C`$ satisfies

```math
 \frac1{nr}\sum_{D(\rho)=0}f(\rho/r)
 -\frac{1+a}{2\pi}\int_{\mathbb R}f(iy)\,dy\longrightarrow0.           \tag{1}
```

Zeros count with algebraic multiplicity. The value $`a`$ may change with the list. For every fixed $`0\le b\lt B`$, the annulus $`br\lt|\rho|\le Br`$ contains $`[(1+a)(B-b)/\pi+o(1)]nr`$ zeros. Each fixed open sector about either imaginary half-axis whose closure misses the other half-axis away from zero contains half this main term in the annulus. Outside fixed neighborhoods of both axial directions there are $`o(nr)`$ zeros in the annulus. A positive sum over **all** zeros satisfies

```math
 \frac1n\sum_{D(\rho)=0}\frac{r}{|\rho|^2+r^2}
                      =\frac{1+a}{2}+o(1).                              \tag{2}
```

The symmetric additive Cayley walk that chooses a label uniformly and then jumps by its positive or negative step has eigenvalues $`V(h)`$. Thus $`1+a`$ is the largest eigenvalue of its normalized graph Laplacian, and (2) recovers half of this eigenvalue. Each normalized summand is at most $`1/(nr)=o(1)`$. Since $`u\ge1/Y`$ by Cauchy–Schwarz, $`\ln(2Y)=o(nr)`$ is sufficient for every conclusion.

Put $`F(h)=\prod_i[(1+c_i(h))/2]`$, so $`\mathbb E_h F(h)=u`$. The symmetric set $`G=\{h:F(h)\ge u/2\}`$ has relative size at least $`u/2`$. On this set, $`1-t\le-\ln t`$ for $`0\lt t\le1`$ gives $`\sum_i(1-c_i(h))\le 2(E+\ln2)`$. In particular $`V(h)\ge1-2(E+\ln2)/n`$. Choose $`h_-`$ with $`V(h_-)=-a`$. For each $`g\in G`$,

```math
 \tfrac12\big(V(h_-+g)+V(h_--g)\big)
   =\frac1n\sum_i c_i(h_-)c_i(g)\le -a+2(E+\ln2)/n .
```

At least half of $`h_-+G`$ therefore meets the same upper bound. This translates the large set of frequencies supplied by the original collision to a large set near the cosine minimum.

For $`W_r(z)=(nr)^{-1}\ln|D(rz)|`$, expanding $`\ln|1+rz c_i|`$ gives the locally uniform upper envelope

```math
 W_r(z)\le \max\{\mathop{\mathrm{Re}} z,-a\mathop{\mathrm{Re}} z\}+O_K(r)
                    \qquad(z\in K,\ K\subset\mathbb C\ \text{compact}).
```

The first-order term for each factor is $`r c_i\mathop{\mathrm{Re}}z`$ and the remainder is $`O_K(r^2)`$. At real arguments $`1`$ and $`-1`$ of $`W_r`$ all products are positive for $`r\lt1`$. Keeping the respective large sets in the averages proves $`W_r(1)\ge1-o(1)`$ and $`W_r(-1)\ge a-o(1)`$, with errors $`O(r+(E+1)/n+(E+1)/(nr))`$.

Pass to a subsequence with $`a\to a_0`$. Local compactness of subharmonic functions gives a further $`L^1_{\mathrm{loc}}`$ limit $`W`$. Local convergence to minus infinity is excluded by $`W_r(0)=0`$. The upper semicontinuous representative dominates the pointwise upper limits by the submean inequality. It obeys the displayed upper envelope and attains it at $`1`$ and $`-1`$. The maximum principle in each half-plane gives $`W(z)=\max(\mathop{\mathrm{Re}}z,-a_0\mathop{\mathrm{Re}}z)`$ there, and the envelope and upper semicontinuity give the same value on the boundary. Applying $`\Delta/(2\pi)`$ in distributions sends the potentials to their normalized zero measures. The jump of the normal derivative across the imaginary axis is $`1+a_0`$. This proves (1) for smooth compact tests. Jensen's formula and $`|D(z)|\le(1+|z|)^n`$ give, for every $`t>0`$,

```math
 N(t)=\#\{\rho:|\rho|\le t\}\le\frac{n\ln(1+2t)}{\ln2}
                                  \le\frac{2nt}{\ln2}.                 \tag{3}
```

This local mass bound extends (1) to continuous tests. Every subsequence with $`a\to a_0`$ gives the same comparison with its own $`a`$, proving the stated moving-parameter version. The annulus and sector boundaries have limiting line measure zero. For (2), (3) on dyadic shells bounds the normalized contribution of $`|\rho|>Rr`$ by $`O(1/R)`$ for $`R\ge1`$. Integrating $`(1+y^2)^{-1}`$ along the line gives (2).

## Finite bounds and the converse at the original width

There is a finite lower bound even before taking the scaling limit. Whenever $`0\lt r\le1/8`$ and $`nr\ge16(E+1)`$,

```math
 \#\{\rho:2^{-10}r\le|\rho|\le 2^7 r\}\ge nr/32 .                    \tag{4}
```

On $`G`$, use $`\ln(1+s)\ge s-s^2`$ for $`|s|\le1/2`$ to get $`\ln D(r)\ge nr-nr^2-(1+2r)(E+\ln2)`$. At $`-r`$, log Jensen and $`\mathbb E_h c_i(h)=0`$ give $`\ln D(-r)\ge-nr^2`$. Consequently $`\ln[D(r)D(-r)]\ge(3/4-5/64)nr`$. Factorization at zero identifies this log with $`\sum_\rho\ln|1-r^2/\rho^2|`$. Write $`c_0=2/\ln2`$. For $`0\lt\epsilon\lt1`$ the sum over $`|\rho|\lt\epsilon r`$ is bounded above by $`c_0 n\epsilon r[\ln 2+2\ln(1/\epsilon)+2]`$, from (3) and integration of $`2N(t)/t`$. For $`|\rho|>Rr`$ it is at most $`2c_0 nr/R`$ by integration of $`2r^2N(t)/t^3`$. At $`\epsilon=2^{-10}`$, $`R=2^7`$, these costs together are less than $`nr/8`$. Each middle term is at most $`\ln(1+2^{20})\lt16`$, giving (4).

Now specialize to the uninterrupted list $`1,x,\ldots,x^{n-1}`$ for $`x\in\mathbb F_p^\times`$. Let $`b`$ be the maximum number of sites with distinct binary subset sums. Translate a maximum such mask along the interval of length $`n`$ and intersect the translates with the interval, for shifts $`-(n-1),\ldots,n-1`$. Each site is covered exactly $`b`$ times among the $`M=2n-1`$ masks. Every intersection is still dissociated because translating exponents scales the steps by a nonzero residue. For $`\lambda\ge0`$ the chord bound $`e^{\lambda c}\le\cosh\lambda(1+c\tanh\lambda)`$ on $`[-1,1]`$, followed by character orthogonality, gives a mean at most $`(\cosh\lambda)^{|J|}`$ for the exponential of $`\lambda\sum_{i\in J}c_i`$ on any dissociated mask $`J`$. The only zero-frequency term in the product of the chord factors is the constant. Apply Hölder with exponent $`M`$ across the masks and use $`\ln\cosh t\le t^2/2`$. This yields $`\ln\mathbb E_h e^{2r\sum_i c_i(h)}\le 2nr^2M/b`$. For $`0\lt r\le1/2`$ it bounds $`\ln D(2r)`$ as well. Nonnegative coefficients allow the Jensen bound $`N(r)\ln2\le\ln D(2r)`$. Thus

```math
 N(r)\ge\kappa nr\quad\Longrightarrow\quad
 \frac bn\le\frac{4r}{\kappa\ln2},\qquad
 \frac{\ln Y}{n}\ll\frac r\kappa\ln(2+\kappa/r)
                      \quad(r/\kappa\ \text{sufficiently small}).       \tag{5}
```

For the last inequality take the lexicographically first representing word of each endpoint. Its family of words can shatter only dissociated sets, since a later equal-sum pattern could be replaced by an earlier one on those sites. Sauer's lemma therefore gives $`Y\le\sum_{i=0}^b\binom ni`$. [Translated masks and the binary shattering bound](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md#an-upper-bound-from-dissociated-positions)

In particular along any sequence at $`n=\lceil\log_2p\rceil`$ with $`p\to\infty`$, $`E=o(n)`$ is equivalent to the existence of radii $`r\to0`$ and a fixed $`\kappa>0`$ with $`N(r)\ge\kappa nr`$ eventually. In the forward direction take $`r=\sqrt{(E+1)/n}`$ and apply (1) to the unit disk. In the reverse direction (5) gives $`E\le\ln Y=o(n)`$. The equivalence holds for every multiplicative order.

**One fixed disk suffices for the uniform growth question.** For every $`0<R\le1`$, (4) at $`r=R/128`$ gives the pointwise implication

```math
 N_x(R)\lt nR/4096 \quad\Longrightarrow\quad E>nR/2048-1.          \tag{5a}
```

Conversely, on any family with $`\ln Y\ge\eta n`$ for a fixed $`\eta>0`$, Sauer's bound gives $`b\ge c_\eta n`$. The Jensen and translated-mask estimate preceding (5) gives $`N_x(R)\le 4nR^2/(c_\eta\ln2)`$ for $`0<R\le1/2`$. Taking any fixed $`0<R\lt c_\eta\ln2/16384`$ in that range gives the strict inequality in (5a) throughout the family.

At the original width, Lehmer's conjecture is therefore equivalent to the existence of **one** fixed $`0<R\le1`$ and a density-one set of primes such that $`N_x(R)\lt nR/4096`$ for every sufficiently large prime in the set and every $`x`$ of order above $`\sqrt p`$. The original binary growth criterion gives a uniform positive exponent on all such marks under Lehmer. If Lehmer fails, fixed units of arbitrarily small logarithmic Mahler measure give slow marks on positive proportions of primes in every sufficiently large dyadic interval, which a density-one set cannot discard. Establishing this simultaneous disk bound remains open. [Original-width growth criterion and prime quantifiers](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md) · [High-order reductions on positive proportions of primes](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

There is an unconditional estimate across the multipliers at **each** prime. A zero in $`|z|\le r`$ requires $`D_x(r)-1\ge1`$ by the nonnegative expansion about its constant term. Each nonzero signed word of width $`n`$ has at most $`n-1`$ roots $`x`$ in the field, since its leading coefficient is $`\pm1`$. Summing its weight over roots gives

```math
 \#\{x\in\mathbb F_p^\times:N_x(r)\ge1\}
       \le\sum_{x\ne0}(D_x(r)-1)\le(n-1)((1+r)^n-1).                  \tag{6}
```

For each fixed $`\delta>0`$ and fixed $`r>0`$ with $`\log_2(1+r)\lt\delta`$, the disk $`|z|\le r`$ is zero-free at all but at most $`p^\delta`$ marks of every sufficiently large prime at the original width. The exceptional multipliers in (6) may occur at every prime.
