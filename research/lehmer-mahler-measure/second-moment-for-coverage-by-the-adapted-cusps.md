# A second moment for coverage by the adapted Hilbert cusps

Use the maximal adapted quotient $`X=\mathrm{SL}(O_F\oplus\mathfrak D)\backslash\mathbb H^d`$ with Haar probability $`\mu`$. Let $`C_u(z)`$ count rational lines $`v`$ with normalized height $`U_v(z)\ge u>0`$ as in AH4. With ordinary class number $`h_F`$, regulator $`R_F`$ and discriminant $`D`$, put

```math
 K=\frac{(2\pi)^d h_F R_F}{4D\zeta_F(2)},\qquad M=K/u .
```

Then

```math
 \mathbb E C_u=M,\qquad \mathop{\mathrm{Var}} C_u\le 2M,\qquad
 \frac{M}{M+2}\le\mu\{C_u>0\}\le\min(1,M).                 \tag{HC1}
```

Every median of the maximum height lies in $`[K/3,3K]`$. The factor $`(2\pi)^d/(4\zeta_F(2))`$ is part of the height scale when the degree varies. The same statements hold for the pullback count on any finite-index cover. [Definitions and cusp geometry AH1–AH4](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md).

## The scalar series on the adapted component

For a finite idèle $`\delta`$ with $`\delta\widehat O_F=\mathfrak D\widehat O_F`$, take $`t_f=\mathrm{diag}(1,\delta)`$. At a finite place the spherical height on $`\mathrm{PGL}_2`$ is the absolute determinant divided by the squared sup norm of the bottom row. For $`v=(a,c)`$ the bottom row of $`g_v^{-1}t_f`$ is $`(-c,a\delta)`$, where $`g_v\in\mathrm{SL}_2(F)`$ has first column $`v`$. Its entries generate $`\mathfrak D\mathfrak j`$ locally, with $`\mathfrak j=(a)+c\mathfrak D^{-1}`$. The product of the sup norms is $`1/(D N\mathfrak j)`$ and the determinant product is $`1/D`$. The archimedean height is the product of the imaginary coordinates of $`g_v^{-1}z`$. Thus $`U_v`$ is the full spherical height at $`(z,t_f)`$, with factor $`D(N\mathfrak j)^2`$. This translate is defined even for a nonprincipal different.

For $`\mathop{\rm Re}s>1`$, the sum $`E(z,s)=\sum_{v\in\mathbb P^1(F)} U_v(z)^s`$ is therefore the adelic spherical Eisenstein series with trivial inducing character evaluated on this component. At each rational line its unipotent average, in that line's height $`y`$, is

```math
 y^s+\phi(s)y^{1-s},\qquad
 \phi(s)=\frac{\Lambda_F(2s-1)}{\Lambda_F(2s)},\qquad
 \Lambda_F(w)=D^{w/2}\pi^{-dw/2}\Gamma(w/2)^d\zeta_F(w). \tag{HC2}
```

Unfolding the two Bruhat cells gives the identity term and the spherical intertwining integral. Its real factor is $`\int_{\mathbb R}(1+x^2)^{-s}dx=\sqrt\pi\,\Gamma(s-1/2)/\Gamma(s)`$. At a finite place of residue size $`q`$, integrating $`\max(1,|x|)^{-2s}`$ over valuation shells, with unit ball volume one, gives $`(1-q^{-2s})/(1-q^{1-2s})`$. Normalizing the global additive quotient to volume one contributes $`D^{-1/2}`$. This gives HC2. The normalized adelic unipotent average agrees with the normalized horizontal average since additive strong approximation identifies the quotient by the finite unipotent stabilizer with the archimedean translation torus.

The denominator is nonzero for $`\mathop{\rm Re}s>1/2`$ by the Euler product. The sole pole of $`\phi`$ there is at $`s=1`$, with residue $`K`$ by the class number formula. The functional equation gives $`|\phi(1/2+it)|=1`$ almost everywhere. A quadratic determinant twist would be constant on this fixed determinant component. The scalar constant term of this all-line sum contains only the trivial inducing character. Estala Arias computes the all-cusp functional equation and unfolding for the conventional Hilbert modular group. Kelmer and Mohammadi establish the factor-two incomplete Eisenstein second-moment bound with exceptional-residue terms at a single cusp. Here HC2 supplies the scalar for the sum over cusps on the adapted component. [Estala Arias, Sections 4–5](https://arxiv.org/pdf/1112.1146#page=11). [Kelmer and Mohammadi, Proposition 2.3](https://arxiv.org/pdf/1105.5325#page=14).

## Unfolding the second moment

In the product hyperbolic measure $`\prod_\sigma dx_\sigma\,dy_\sigma/y_\sigma^2`$, each cusp has cross-section coefficient $`2^{d-1}R_F\sqrt D`$ against $`dy/y^2`$ in the normalized height. The translation covolume and logarithmic unit-square covolume are as in AH4. The kernel $`\{\pm1\}`$ acts trivially and contributes no further factor on the effective quotient. The ambient volume is $`2\pi^{-d}D^{3/2}\zeta_F(2)`$, as for the standard Hilbert modular group. Indeed the adapted finite compacts are locally conjugate by $`t_f`$ to the standard compacts, have the same Haar measure and give the archimedean covolume by strong approximation for $`\mathrm{SL}_2`$. Summing the cusp coefficients over $`h_F`$ classes and dividing by volume gives $`K`$. [Estala Arias, Lemma 7 and volume after the Maass–Selberg relation](https://arxiv.org/pdf/1112.1146#page=16).

For real smooth $`f`$ compactly supported in $`(0,\infty)`$ put $`\Theta_f=\sum_v f(U_v)`$ and $`\widehat f(s)=\int_0^\infty f(y)y^{-s}dy/y`$. Unfolding gives $`\mathbb E\Theta_f=K\widehat f(1)`$. Unfold one copy of $`\Theta_f`$ in the second moment, Mellin-invert the other on $`\mathop{\rm Re}s>1`$, and use HC2. The identity term contributes $`K\int f^2\,dy/y^2`$. The other term is the integral of $`K\phi(s)\widehat f(s)^2\,ds/(2\pi i)`$. Shift to $`\mathop{\rm Re}s=1/2`$. The pole contributes exactly $`(\mathbb E\Theta_f)^2`$. This is the spherical contour shift in the incomplete Eisenstein second moment. The Mellin transform decays rapidly and the fixed-field zeta ratio has polynomial growth on the strip along contours avoiding the pole. The remaining integral has absolute value at most

```math
 \frac{K}{2\pi}\int_{\mathbb R}|\widehat f(1/2+it)|^2dt
       =K\int_0^\infty f(y)^2\,\frac{dy}{y^2}
```

by HC2 and Mellin Plancherel. Hence $`\mathop{\rm Var}\Theta_f\le2K\int f^2\,dy/y^2`$.

Approximate the indicator of $`[u,\infty)`$ by nonnegative smooth compactly supported functions in both $`L^1`$ and $`L^2`$ for $`dy/y^2`$. The mean and variance estimates make their sums Cauchy in $`L^2`$. The unfolded mean of the summed absolute approximation error tends to zero, identifying the limit with $`C_u`$. Both indicator integrals equal $`1/u`$. Cauchy–Schwarz on $`\{C_u>0\}`$ and Markov's inequality give HC1. At $`u=K/3`$ coverage is at least $`3/5`$, while at $`u=3K`$ it is at most $`1/3`$. The maximum $`U_{\max}`$ exists almost everywhere since there are finitely many lines above each fixed positive rational threshold almost surely, and every point has a rational line of positive height. In fact for $`t\ge0`$,

```math
 \mu\{|\log(U_{\max}/K)|>t\}\le3e^{-t}.
```

Apply the two coverage bounds at $`K e^t`$ and $`K e^{-t}`$. Thus $`(U_{\max}/K)^{1/d}`$ converges in probability to one along any degree-growing sequence, with exponential tails for fixed deviations of its logarithm.

## Transfer to cusp-sector energy

For any $`F\in L^4`$ on this quotient or a finite cover, let $`|F|`$ denote its invariant physical scalar norm and use probability norms. Cauchy–Schwarz and HC1 give

```math
 \left|\frac{\mathbb E[C_u|F|^2]}{M}-\|F\|_2^2\right|
       \le \sqrt{\frac{2}{M}}\,\|F\|_4^2,\qquad
 \int_{\{C_u=0\}}|F|^2\,d\mu
       \le \sqrt{\frac{2}{M+2}}\,\|F\|_4^2 .                        \tag{HC3}
```

On the cover, the count is pulled back and the measure is normalized Haar probability. The first numerator integrates each cusp sector with its overlap multiplicity. Its relative error for a nonzero function tends to zero whenever $`M`$ grows faster than $`\|F\|_4^4/\|F\|_2^4`$. Uniform control of this ratio over the Mahler synthesis directions is a further estimate.
