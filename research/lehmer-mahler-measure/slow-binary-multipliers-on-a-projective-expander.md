# Slow binary multipliers on a projective expander

Fix the two permutations of the projective line given by

```math
s(z)=4-\frac1{z-7},\qquad t(z)=10-\frac1{z-13}.
```

Reduce them modulo a prime and use both maps and their inverses as generators. This graph moves the multiplier itself. At each finite nonzero multiplier $`x`$ measure growth in the original binary walk by $`Y_n(x)`$, the number of subset sums of $`1,x,\ldots,x^{n-1}`$ modulo $`p`$. All the conclusions below use $`n=\lceil\log_2p\rceil`$. The projective graphs have a uniform spectral gap for large primes, by the Bourgain–Gamburd theorem and passage to the transitive permutation representation. The estimates on binary words below are elementary. [Bourgain and Gamburd, Theorem 1](https://annals.math.princeton.edu/2008/167-2/p07)

Fix $`0\lt\delta\lt1`$. Outside $`O(X/(\ln X)^2)`$ primes in each interval $`X\lt p\le2X`$, every $`x`$ with $`Y_n(x)\le p^\delta`$ reaches at least $`p^{1-\delta-o(1)}`$ distinct finite nonzero multipliers $`y`$ at which $`Y_n(y)\ge p^{1-\delta-o(1)}`$. One may take all the projective words to have length $`r=\lceil(1-\delta)\log_3p\rceil`$. For each fixed $`0\lt\rho\lt1-\delta`$, at $`r=\lfloor\rho\log_3p\rfloor`$ a proportion tending to one of the reduced words have *both* a unique endpoint among all words of that length and the indicated binary growth. At either length a proportion tending to one of the distinct fast points furnished by the count can be required to have multiplicative order at least $`p^{\min(\rho,1-\delta)-o(1)}`$, with $`\rho=1-\delta`$ in the first assertion.

There is also an individual criterion valid at every prime. Suppose a nonempty reduced word $`g`$ satisfies $`g(x^a)=x^b`$ with $`a,b\ge1`$. The first $`m`$ binary powers are fully dissociated whenever

```math
(m-1)\ln(2\cdot144^{|g|})+\tfrac12(a+b)\ln m\lt\ln p.                         \tag{1}
```

In particular a bounded word and $`a+b=o(\ln p/\ln\ln p)`$ give $`p^c`$ ordinary sums inside the original window for some fixed $`c>0`$ depending only on the bound on word length. For example the fixed points of $`s`$ satisfy $`x^2-11x+29=0`$. At any prime with such a root all binary prefixes with $`29^m\le19p`$ are fully dissociated. Indeed the two real roots exceed two, have product 29, and the product of their differences from one is 19. A nonzero signed difference of width $`m`$ has nonzero absolute norm strictly below $`29^m/19`$ by the two geometric series. The general finite-field question remains open at multipliers without a short relation of the stated type.

## Separation over the complex numbers

The matrix of $`z\mapsto u-1/(z-v)`$ has rows $`(u,-uv-1)`$ and $`(1,-v)`$ and determinant one. Its inverse interchanges $`u,v`$. It maps the exterior of the closed unit disk about $`v`$ into the open unit disk about $`u`$. The four disks about $`4,7,10,13`$ are disjoint and miss $`|z|\le2`$. Applying the letters of a reduced word in succession shows that each nonempty word maps that entire latter disk into one of the four open disks. This proves freeness and hence non-elementarity for the spectral-gap assertion. The entries of a matrix for $`g`$ have magnitude at most $`B^{|g|}`$ with $`B=144`$, since each generator and inverse has maximum absolute row sum at most $`B`$.

Subtract two independent fair binary words. Identical words occur with probability $`2^{-n}`$. Otherwise remove the initial monomial and choose the leading sign to obtain a monic polynomial $`F`$ with ternary coefficients and constant term of absolute value one. Its roots are units and all have modulus strictly below two by leading-term dominance. Its Mahler measure satisfies $`M(F)\le\sqrt n`$ by Jensen's inequality and Parseval. A constant host has no roots. For a finite nonzero mark put $`b_x=\Pr[F(x)=0,\ \text{words unequal}]`$, and put $`b_0=b_\infty=0`$. The ordinary collision probability is $`b_x+2^{-n}\ge1/Y_n(x)`$.

Write $`g(z)=(Az+B')/(Cz+D)`$. For an independent host $`G`$ of degree $`e`$, the polynomial

```math
(CT+D)^eG\big((AT+B')/(CT+D)\big)
```

has nonzero resultant with $`F`$ because every image of a root lies outside the disk of radius two. Multiplying the homogeneous evaluation over the roots of $`F`$ bounds the log absolute resultant by $`O(n^2(1+|g|))`$. Likewise the three polynomials $`CT+D`$, $`AT+B'`$, and $`CT^2+(D-A)T-B'`$ have no common root with $`F`$, and their resultant costs are each $`O(n(1+|g|))`$ in logarithmic size. These detect a pole, a zero and a fixed point of $`g`$.

For each such test, every distinct common modular root contributes a factor $`p`$ to the absolute resultant. Indeed the evaluation functionals at distinct roots of the monic host are linearly independent on $`\mathbb F_p[T]/(F)`$ and annihilate the image of multiplication by the test polynomial. The rank defect gives the asserted divisibility of the integer determinant. Averaging, and treating the boundedly many widths in a dyad separately, proves the two estimates

```math
\sum_{X\lt p\le2X}\sum_x b_x b_{gx}\ll (1+|g|)\ln X,\qquad
\sum_{X\lt p\le2X}\sum_{x:\ gx\in\{x,0,\infty\}} b_x\ll 1+|g|.          \tag{2}
```

For (1), put $`D_{a,b}(T)=AT^a+B'-T^b(CT^a+D)`$. A unit root $`\alpha`$ of any host has a conjugate of modulus at most one, by its unit norm. At this embedding $`g(\alpha^a)`$ lies outside the disk of radius two whereas $`|\alpha^b|\le1`$. Thus $`D_{a,b}`$ and the host are coprime. Its evaluation at any conjugate has magnitude at most $`2B^{|g|}\max(1,|\alpha|)^{a+b}`$. A nontrivial modular collision at width $`m`$ forces $`p`$ to divide the resulting determinant, whose log absolute value is at most the left side of (1).

The same determinant gives a count at the full width. For $`a,b\le J`$ and $`1\le |g|\le R`$, summing over the exponents and reduced words charges at most

```math
O\!\left(\frac{3^R}{\ln X}\left[n(1+R)J^2+J^3\ln n\right]\right)
```

to the sum of $`b_x`$ over prime–multiplier pairs admitting any such relation. This follows by averaging the nonzero resultants just used, counting each distinct modular root by rank loss. For $`Y\le 2^{n-1}`$ the count of those pairs with $`Y_n(x)\le Y`$ is at most twice $`Y`$ times the displayed bound. In particular if $`3^R\le X^\beta`$, $`J\le X^\tau`$ and $`\beta+3\tau+\delta\lt\epsilon`$, the subset with $`Y_n(x)\le X^\delta`$ occurs at $`O_\epsilon(X^\epsilon)`$ primes in the dyad, with fixed exponents. This uses ordinary sums in the original window even when the two powers occur far beyond that window.

## Counting distinct fast endpoints

Choose a uniform reduced word $`U`$ of length $`r\ge1`$, so there are $`N=4\cdot3^{r-1}`$ choices. Take an independent copy $`V`$. Average the first estimate of (2) over $`U`$, the second over $`U`$ for poles, zeros and fixed points, and the second over $`V^{-1}U`$ on $`U\ne V`$ for coincidences. The last words reduce to nonempty words of length at most $`2r`$. Summing over $`r\le2\ln(2X)`$ and applying Markov's inequality removes $`O(X/(\ln X)^2)`$ primes so that at each surviving prime, every mark and each such radius satisfy, with $`K_p=(\ln p)^7/p`$ for sufficiently large $`p`$,

```math
b_x\,\mathbb E b_{Ux}\le K_p,\qquad
b_x\Pr[Ux\in\{x,0,\infty\}]\le K_p,\qquad
b_x\Pr[Ux=Vx,\ U\ne V]\le K_p.                                    \tag{3}
```

If $`Y_n(x)\le p^\delta`$ then $`b_x\ge p^{-\delta}/2`$ for large $`p`$. By (3), outside a fraction $`o(1)`$ of the words the point $`y=Ux`$ is finite, nonzero and has $`b_y\le p^{-1+\delta}(\ln p)^9`$. Cauchy–Schwarz gives at least $`(1-o(1))^2/(1/N+2p^\delta K_p)`$ distinct such endpoints. The fraction of words with a nonsingleton endpoint is at most $`2Np^\delta K_p`$ by counting off-diagonal ordered pairs. This proves the two radius assertions. At any fixed radius bound $`R`$, (3) also applies to every individual word by paying the bounded number of words. For large surviving primes, all nonempty reduced words of length at most $`R`$ send a slow mark to finite nonzero points with $`Y_n(gx)\gg_R p^{1-\delta}/(\ln p)^7`$. Their endpoints are mutually distinct and distinct from the initial point, since an identification would give a nonempty fixed word of length at most $`2R`$, charged by the unary estimate in (2). Finally $`\mathbb F_p^\times`$ has at most $`T\tau(p-1)`$ elements of order at most $`T`$, summing over the divisors of $`p-1`$. Since $`\tau(p-1)=p^{o(1)}`$, discarding small-order points preserves the stated exponents.
