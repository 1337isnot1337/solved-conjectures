# A factorwise gap for the complement of a canonical Salem section

Let $`P(X)=X^dQ(X+X^{-1})`$ be the minimal polynomial of a Salem number $`\lambda`$ and put $`h=\log\lambda`$. Write $`D_N(z+z^{-1})=z^N+z^{-N}`$, let $`C_N`$ be the remainder of $`D_N`$ modulo $`Q`$, and for $`N\ge d`$ set

```math
             S_N(z)=z^{2N}-z^NC_N(z+z^{-1})+1,\qquad H_N=S_N/P.
```

Both $`S_N`$ and $`H_N`$ are monic reciprocal integer polynomials with constant coefficient one. Write $`m`$ for the logarithmic Mahler measure. [Construction and effective degree isolation](every-reciprocal-unit-as-a-factor-of-a-separated-quadratic-section.md).

**Every irreducible factor of $`H_N`$ has a uniform positive gap when $`\lambda`$ stays bounded and $`Nh/(d\log(2d))`$ is sufficiently large.** Along sequences for which this ratio goes to infinity, uniformly over irreducible factors $`V\mid H_N`$,

```math
                       \liminf m(V)\ge\frac{\log2}{4} .
```

In particular this applies for every $`N\ge d^3`$ as $`d\to\infty`$, including the cubic prime window used to encode the reciprocal factor problem. For a fixed reciprocal input in any signature, the last section proves that every other factor can be made to have arbitrarily large measure.

## Compact conjugates and the two radii

Fix $`B>1`$. For every $`\lambda\le B`$, if $`Nh\ge C_B d\log(2d)`$ with sufficiently large $`C_B`$, every root $`z`$ of $`H_N`$ satisfies

```math
       \big|\,|\log|z||-h\,\big|\le\Delta,\qquad
         \Delta=\frac{c_B d\log(2d)}{N}\le h/2.                   \tag{1}
```

Thus the original Salem factor carries every unit-circle root of the complete section in this range.

Write $`y=z+z^{-1}`$, label the compact traces $`t_1,\dots,t_{d-1}`$ and set $`t_*=\lambda+\lambda^{-1}`$. By Lagrange interpolation $`C_N(y)/Q(y)=\sum_i D_N(t_i)/(Q'(t_i)(y-t_i))`$, including the exterior index. The Laurent polynomial $`W_N=Q'(t_*)(y-t_*)\lambda^{-N}z^{d-N}H_N(z)`$ is holomorphic on $`\mathbb C^\times`$. Subtract the interpolation formula from $`D_N(y)/Q(y)`$ to obtain

```math
\begin{aligned}
 W_N+1+\lambda^{-2N}
 &=\frac{Q'(t_*)(z^N+z^{-N})}{\lambda^N\prod_{i\lt d}(y-t_i)}
 \\ &\quad-\frac{Q'(t_*)(y-t_*)}{\lambda^N}
             \sum_{i\lt d}\frac{D_N(t_i)}{Q'(t_i)(y-t_i)}.
\end{aligned}
```

Take both circles $`|\log|z||=r`$ with $`h/2\le r<h`$. For each compact pair $`\zeta_i,\zeta_i^{-1}`$ one has $`|y-t_i|=|z-\zeta_i|\,|z-\zeta_i^{-1}|/|z|\ge c(B)h^2`$ by radial separation. Also $`|D_N(t_i)|\le2`$ and $`|Q'(t_*)|\le C(B)^d`$. To bound the inverse derivatives, use the monic basis $`1,D_1,\ldots`$ for Vandermonde determinants. The quotient of the Vandermonde with node $`i`$ removed (using degrees through $`d-2`$) by the full Vandermonde has modulus $`1/|Q'(t_i)|`$. The full determinant has modulus at least one since its squared modulus is the absolute integral discriminant. Hadamard's inequality gives for the minor

```math
          |Q'(t_i)|^{-1}\le (2\sqrt d)^{d-1}B^{d-2}.
```

Only the exterior row can cost the last factor. The quadratic unit bound on the $`2d`$ conjugate logarithms of $`\lambda`$ gives $`4d h^2\ge1/10`$. Consequently the powers of $`h^{-1}`$ in the contour estimate contribute at most $`\exp(O_B(d\log(2d)))`$. Since $`|z^N+z^{-N}|\le2e^{Nr}`$, we obtain on both circles

```math
               |W_N+1|\le\exp\{c'_B d\log(2d)-N(h-r)\}.         \tag{2}
```

Take $`r=h-\Delta`$ with $`c_B`$ sufficiently large in (1). The right side of (2) is less than one. The maximum modulus principle gives the same strict inequality on the closed annulus between the two circles, excluding a root of $`W_N`$ or $`H_N`$ there. [Quadratic unit bound](a-quadratic-lehmer-bound-from-the-capacity-of-a-disk-and-radial-slits.md).

For the outer estimate expand $`C_N`$ in the same monic basis. Every coefficient has modulus at most $`\exp(Nh+O_B(d\log(2d)))`$ by Cramer's rule: expand the replacement column down its entries, bounded by $`2e^{Nh}`$, and apply Hadamard to its minors. Each compact row costs at most $`2\sqrt d`$ and the exterior row at most an additional $`B^{d-1}`$. At any section root of modulus $`s\ge1`$ the root equation gives $`s^N\le1+|C_N(z+z^{-1})|`$. The Laurent support is in $`[1-d,d-1]`$, so $`(N-d+1)\log s\le Nh+O_B(d\log(2d))`$. Enlarging the constants in the threshold and in $`\Delta`$ gives the upper half of (1); reciprocity gives the bound for inner roots.

## Individual measures and the derivative at the exterior trace

Let $`V`$ be an irreducible factor of $`H_N`$ of degree $`e`$. Its constant coefficient has absolute value one and (1) excludes unit-circle roots. For its logarithmic root moduli $`\ell_j`$ one has $`2m(V)=\sum_j|\ell_j|\ge e(h-\Delta)`$. If $`V`$ is reciprocal, Dimitrov's house theorem for a reciprocal polynomial without unit-circle zeros gives $`e\max_j\ell_j\ge(\log2)/2`$. Hence

```math
          m(V)\ge\frac{\log2}{4}\frac{h-\Delta}{h+\Delta}.       \tag{3}
```

For a nonreciprocal $`V`$, Smyth's gap gives $`m(V)\ge\log\theta`$, where $`\theta`$ is the plastic number, and this also implies (3). The asymptotic bound follows as $`\Delta/h\to0`$; its multiplicative constant $`2^{1/4}`$ is strictly larger than Lehmer's number. In the cubic window the vanishing relative error follows from $`h\ge1/\sqrt{40d}`$. In fact $`N/(d^{3/2}\log(2d))\to\infty`$ already suffices uniformly for bounded Salem numbers. For the contour estimate the general house theorem applied to the original $`P`$ also suffices to obtain $`\log^+(1/h)=O(\log(2d))`$. [Dimitrov, Theorems 1 and 6](https://arxiv.org/pdf/1912.12545#page=18). [Smyth's nonreciprocal gap](https://doi.org/10.1112/blms/3.2.169).

Take $`r=h/2`$ in (2). The estimate extends to the unit circle. Once its bound is at most one half, $`\log|W_N|=O(\exp(c'_B d\log(2d)-Nh/2))`$ there. The mean of $`\log|z+z^{-1}-t_*|`$ is $`h`$ by its two reciprocal roots and Jensen's formula. Integration gives

```math
\begin{aligned}
 m(H_N)&=(N-1)h-\log|Q'(t_*)|
              +O\!\left(\exp(c'_B d\log(2d)-Nh/2)\right),
 \\ m(S_N)&=Nh-\log|Q'(t_*)|
              +O\!\left(\exp(c'_B d\log(2d)-Nh/2)\right).
\end{aligned}
```

Here the second identity uses $`m(P)=h`$.

The derivative satisfies a uniform estimate of its own. Let $`\mu`$ be the uniform probability on the $`b=2d-2`$ compact unit-circle roots, with Fourier coefficients $`\widehat\mu(j)`$. Their discriminant energy with $`\rho=1-1/b`$ gives $`\sum_{j\ge1}\rho^j|\widehat\mu(j)|^2/j\ll_B \log(2d)/d`$. Expanding $`\log(2\cosh h-2\cos\vartheta)=h-2\sum_{j\ge1}e^{-jh}\cos(j\vartheta)/j`$ and using Cauchy–Schwarz gives, as $`d\to\infty`$,

```math
     \left|\log Q'(t_*)-(d-1)h\right|
             \ll_B\sqrt{d\log(2d)\log(2+1/h)}.
```

Indeed $`h\ge1/\sqrt{40d}`$ implies $`1-e^{-2h}/\rho\gg_B h`$ for sufficiently large $`d`$, so $`\sum_{j\ge1}(e^{-2h}/\rho)^j/j\ll_B\log(2+1/h)`$. Dobrowolski's lower bound on the logarithmic measure $`h`$ then makes this error $`o(dh)`$. In particular the complete section in the cubic window satisfies $`m(S_N)=(N-d+1)h+o(dh)`$. [Compact-phase energy estimate](compact-fourier-sampling-and-powered-angular-discrepancy-for-salem-numbers.md#an-effective-discrepancy-estimate-from-the-discriminant). [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401).

## One bounded-measure factor in every reciprocal signature

Fix an arbitrary monic irreducible reciprocal $`P`$ of positive measure and degree $`2d\ge4`$. Choose $`|z_i|\ge1`$ from each inverse pair. Put $`h=\max_i\log|z_i|`$, $`J=\{i:\log|z_i|=h\}`$ and $`s=|J|`$. For every fixed $`0<\varepsilon<h`$ and all sufficiently large $`N`$, **at most $`2(s-1)`$ roots of the entire complement**, with multiplicity, have $`|\log|z||\le h-\varepsilon`$. All section roots satisfy $`|\log|z||\le h+o_P(1)`$ by the coefficient estimate, now with fixed nodes, and reciprocity.

Indeed take any sequence of exponents tending to infinity. Pass to a subsequence on which $`(z_i/e^h)^N`$ converges to $`a_i`$ for every $`i\in J`$. Each limit has modulus one. Uniformly on compact subsets of the open annulus $`|\log|z||<h`$,

```math
 e^{-Nh}z^{d-N}H_N(z)
           \longrightarrow
       -\sum_{i\in J}\frac{a_i}{Q'(t_i)(z+z^{-1}-t_i)}.       \tag{4}
```

Away from the traces of $`P`$ this follows by Lagrange interpolation since all nondominant radii are strictly smaller. At every removed point in the annulus the convergence follows by applying the maximum modulus principle to the difference on a small surrounding disk. The right side has no pole inside the annulus. As a function of $`y=z+z^{-1}`$ it has distinct simple poles of nonzero residue, so it is nonzero and its numerator has degree at most $`s-1`$. It has at most $`2(s-1)`$ zeros in the annulus, counted with multiplicity. Enclose the prescribed compact subannulus in a slightly larger closed annulus without zeros of the limit on its boundary. Rouché's theorem on its boundary gives the same zero count there for large exponents in the subsequence. A subsequence contradiction proves the assertion for all sufficiently large $`N`$.

The exceptional-root count can be attained. Take $`Q(Y)=Y^4-3Y^2-1`$, whose reciprocal lift is $`P=X^8+X^6-X^4+X^2+1`$. Its trace field has degree four: if $`u=(3+\sqrt{13})/2`$, then $`Y^2=u`$ has no root in $`\mathbb Q(\sqrt{13})`$ since the other embedding of $`u`$ is negative. A real trace $`\sqrt u`$ lies in $`(0,2)`$, so its reciprocal quadratic is irreducible. The two nonreal traces are conjugate purely imaginary numbers and give precisely $`s=2`$ maximal inverse pairs. For odd $`N`$ both $`D_N`$ and its remainder modulo the even $`Q`$ are odd. Thus $`y=0`$ contributes both $`z=i,-i`$ to the complement for every odd exponent, accounting for all $`2(s-1)`$ possible interior exceptions once $`N`$ is large.

It follows that along any sequence on which the smallest degree of an irreducible factor of $`H_N`$ tends to infinity,

```math
            \sup_{V\mid H_N,\,\mathrm{irreducible}}
                \left|\frac{2m(V)}{\deg V}-h\right|
                        \longrightarrow 0.
```

Indeed at most $`2(s-1)`$ logarithmic moduli of any factor miss $`[h-\varepsilon,h+o_P(1)]`$ in absolute value. The factor average is $`2m(V)/\deg V`$ since it is a unit. Now let $`\varepsilon`$ decrease to zero. In particular the smallest logarithmic measure among complementary irreducible factors tends to **infinity**. The effective degree-isolation progression exists for every fixed $`P`$; when its roots have no pair with root-of-unity ratio, degree escape holds along all exponents tending to infinity. [Isolation of other factor degrees](every-reciprocal-unit-as-a-factor-of-a-separated-quadratic-section.md).

Thus every small reciprocal measure can be represented by the only irreducible factor with logarithmic measure below any prescribed ceiling exceeding its measure. For Salem inputs the explicit uniform gap (3) already holds for the complementary factors in the cubic prime window. A lower bound on the original factor remains necessary for Lehmer's conjecture.
