# A global critical mean square for the period energy

Let $`F`$ be the totally real trace field of a Salem number at most $`B`$. Write $`d=[F:\mathbb Q]`$, $`D=|\mathop{\rm disc}F|`$ and $`r=D^{1/d}`$. We work along the even-degree sequences of WM7 with $`d,r\to\infty`$. Let $`e=\sum_j w_j|f_j|^2`$ be a finite nonnegative sum of the actual weight-three synthesis intensities, $`\bar e=\int e\,d\mu`$ its mean on the adapted cover, and $`Z_e(s)=\int e(z)E(z,s)\,d\mu(z)`$ its all-cusp transform, initially for $`\mathop{\rm Re}s>1`$. For each fixed $`0<b<\pi/2`$, all sufficiently large fields in this family satisfy
```math
 |Z_e(1/2+it)|\le C_{B,b}^{\,d}\sqrt D\,e^{-bd|t|}\bar e
          \qquad\text{for almost every real }t .                       \tag{GS1}
```
With $`P`$ the spherical projection of WM4, $`H_e`$ the all-cusp horospherical average and $`K=(2\pi)^d h_F R_F/(4D\zeta_F(2))`$, this gives
```math
 K\int_0^\infty |H_e(y)-\bar e|^2\frac{dy}{y^2}
       =2\|Pe\|_2^2\le C_B^d\,\frac D K\,\bar e^2 .                    \tag{GS2}
```
The constants are independent of the number of directions and their weights. GS2 bounds the finite-rank contribution left in LS4 at the same scale as its other terms. [Definitions and normalization WM4–WM7](weighted-moments-and-the-spherical-energy-projection.md#the-energy-component-seen-by-the-cusp-count). [Finite-rank estimate LS4](scattering-below-the-covering-height.md#finite-rank-of-the-remaining-unobserved-spectrum).

## Subtracting the maximal line

Fix $`z`$ on the base, let $`U=U_*(z)=\max_v U_v(z)`$, and choose one line attaining it. Write
```math
 \begin{aligned}
 \Lambda_F(s)&=D^{s/2}\pi^{-ds/2}\Gamma(s/2)^d\zeta_F(s),\qquad
 \phi(s)=\Lambda_F(2s-1)/\Lambda_F(2s),
 \\ R_z(s)&=E(z,s)-U^s-\phi(s)U^{1-s},
 \qquad E(z,s)=\sum_{v\in\mathbb P^1(F)}U_v(z)^s
       \quad(\mathop{\rm Re}s>1).
 \end{aligned}
```
By the determinant inequality every other line has height at most $`\min(U,U^{-1})\le1`$. At threshold $`0<v\le1`$, WM8 bounds the number of lines by $`\pi/\arcsin v\le\pi/v`$. Integrating against $`(1+\eta)v^\eta\,dv`$ bounds the sum of the remaining heights to power $`1+\eta`$ by $`\pi(1+\eta)/\eta`$. [Angular packing WM8](weighted-moments-and-the-spherical-energy-projection.md#how-many-cusp-sectors-can-overlap).

Take $`\eta=1/\log d\le1/4`$. On $`\mathop{\rm Re}s=1+\eta`$ the gamma ratio in $`\phi`$ is bounded by an absolute constant per place, by Stirling's formula for large ordinates and continuity on the remaining compact set. The Euler product bounds the absolute zeta ratio by $`\zeta_F(1+2\eta)\zeta_F(2+2\eta)`$. SM4 gives $`\zeta_F(1+\eta)\le C_B^d`$. LF2 gives $`r\le4B^2d`$, hence $`D^\eta\le C_B^d`$. Finally $`U\ge(\pi/4)^d/D`$ by AH2. Thus for every $`z,t`$,
```math
 |R_z(1+\eta+it)|\le \pi(1+\eta)/\eta+
   C^dD^{-1/2}\zeta_F(1+2\eta)\zeta_F(2+2\eta) U^{-\eta}
   \le C_B^d .                                                         \tag{GS3}
```
[Prime-ideal estimate SM4](second-moment-of-realized-rank-one-returns.md). [Trace discriminant LF2](relative-lvalue-damping.md). [Height and determinant normalization AH2–AH4](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md).

Put $`R_z^*(s)=\Lambda_F(2s)R_z(s)`$. The completed all-line series $`\Lambda_F(2s)E(z,s)`$ is symmetric about $`s=1/2`$ and has only the simple poles at zero and one. These statements apply on the adapted quotient. In fact Hecke's square-class theorem and Steinitz classification give an ideal $`I`$ and $`g\in\mathrm{GL}_2(F)`$ with $`g(I\oplus I)=O_F\oplus\mathfrak D`$. Therefore $`|N\det g|(NI)^2=D`$. For a column $`v=g(a,c)`$, the adapted content is $`I^{-1}(a,c)`$. At each embedding, transformation by $`g`$ multiplies the height factor $`y/|a-cz|^2`$ by $`1/|\det g|`$, using the reflected chart when the determinant is negative. The product cancels the factor $`D/(NI)^2`$ in AH4. Thus the adapted normalized heights become the standard all-line heights with ordinary coordinate content. [Hecke's theorem in Simon, Theorem 5, p. 824](https://www.numdam.org/article/JTNB_2008__20_3_811_0.pdf#page=15). [Estala Arias, Proposition 10 and its all-cusp sum, pp. 11–12](https://arxiv.org/pdf/1112.1146#page=11).

The constant term at the standard cusp is $`\Lambda_F(2s)q^s+\Lambda_F(2s-1)q^{1-s}`$. Its pole at one is independent of $`q`$ and supplies the full residue there. Subtracting the two terms with $`q=U`$ removes the pole at one and, by symmetry, the pole at zero. At $`s=1/2`$ the two subtracted poles have opposite residues and the same height factor. Hence $`R_z^*`$ is entire and symmetric. For each fixed field and point, it is bounded in a fixed vertical strip at large ordinates. In the completed Fourier expansion the nonconstant terms obey $`|K_{\sigma+it}(x)|\le K_\sigma(x)`$ for $`x>0`$. The divisor sums have polynomial growth in the frequency, uniformly in the ordinate on each strip. The product of Bessel factors gives exponential decay in the largest embedded frequency. Small coordinates cost at most a polynomial in that frequency because nonzero elements of the fixed fractional ideal have norm bounded away from zero. The completed zeta factors in the constant terms are bounded there by Stirling and fixed-field vertical-strip estimates. This growth input is used only for strip interpolation at fixed $`F,z`$. [Completed Fourier expansion](https://arxiv.org/pdf/1112.1146#page=11). [Rademacher's strip estimates](https://geodesic.mathdoc.fr/item/MZ_1959__72_183607/).

Apply the three-lines theorem to the entire function
```math
 A_z(s)=D^{-s}\pi^{ds}\Gamma(s+2)^{-d}R_z^*(s)
       =\frac{\zeta_F(2s)R_z(s)}{[s(s+1)]^d}
```
on $`-\eta\le\mathop{\rm Re}s\le1+\eta`$. Its growth is at most exponential in $`|\mathop{\rm Im}s|`$ for each fixed field and point, which suffices by first multiplying by $`\exp(\epsilon s^2)`$ and then letting $`\epsilon\downarrow0`$. On the right, GS3 bounds $`|A_z|`$ by $`C_B^d`$. On the left, the functional equation gives
```math
 |A_z(s)|=D^{1+2\eta}\pi^{-(1+2\eta)d}
     \left|\frac{\Gamma(1-s)}{\Gamma(s+2)}\right|^d
     |\zeta_F(2-2s)R_z(1-s)|\le C_B^d D^{1+2\eta}.
```
Here the gamma ratio is $`O((1+|t|)^{-1+2\eta})`$ with uniform constant. At the midpoint, multiplying back by $`|s(s+1)|^d`$ and absorbing $`D^\eta`$ yields
```math
 |\zeta_F(1+2it)R_z(1/2+it)|
       \le C_B^d\sqrt D\,(1+|t|)^{2d} .                               \tag{GS4}
```
The product at the central point has its continued value.

## Uniform critical division

Put $`H(t)=1+\log D+d\log(3+|t|)`$ and $`\delta=c/H(t)`$ for an absolute constant $`c>0`$ sufficiently small. Uniformly on the entire real line,
```math
 |1/\zeta_F(1+it)|\le C_B^d H(t).                                     \tag{GS5}
```
The reciprocal at the pole is zero. To prove the estimate away from the pole, use the positive zero sum for $`\xi_F(s)=s(s-1)\Lambda_F(s)`$. Pairing the factors of its order-one Hadamard product about $`1/2`$ gives, for $`\sigma\ge1`$,
```math
 \mathop{\rm Re}\frac{\xi'_F}{\xi_F}(\sigma+it)
      =\sum_{\rho=\beta+i\gamma}
        \frac{\sigma-\beta}{(\sigma-\beta)^2+(t-\gamma)^2} .
```
At real $`1+h`$, $`0<h\le1/4`$, this gives $`-\zeta'_F/\zeta_F(1+h)\le 1/h+C(\log D+d)`$ by positivity. The Euler series for the logarithmic derivative majorizes its modulus at $`1+\delta+it`$ by the same real bound at $`h=\delta`$. Stirling in the explicit logarithmic derivative of $`\xi_F`$ now bounds the entire zero sum at $`1+\delta+it`$ by $`C H(t)`$. [Positive zero sum in LS3](scattering-below-the-covering-height.md#finite-rank-of-the-remaining-unobserved-spectrum).

Kadiri's zero-free region gives $`1-\beta\ge2\delta`$ for the zeros with $`|t-\gamma|\le1`$, with at most a single simple real exception $`\beta_0`$. The high-ordinate region applies at $`\gamma`$ because $`H(\gamma)\ll H(t)`$ within this interval. For $`1\le\sigma\le1+\delta`$, compare each nonexceptional summand to its value at the right endpoint. In the interval of near ordinates their horizontal distances are within a factor of two. For the other ordinates the squared vertical distance is at least one and both horizontal distances are at most two. Thus the sum excluding the exception remains $`O(H(t))`$. The explicit formula on this segment gives
```math
 \mathop{\rm Re}\frac{\zeta'_F}{\zeta_F}(\sigma+it)
 \le C H(t)-\mathop{\rm Re}\frac1{\sigma-1+it}
                   +\mathop{\rm Re}\frac1{\sigma-\beta_0+it},
```
where the last term occurs only in the exceptional case. [Kadiri, Theorem 1.1 and §2.1](https://arxiv.org/pdf/1106.1868).

Integrate from left to right. In the upper bound for $`|\zeta_F(1+\delta+it)/\zeta_F(1+it)|`$, the pole and possible real zero together contribute at most two. Indeed with $`x=1-\beta_0\ge0`$ their joint factor is
```math
 \frac{|t|\,|x+\delta+it|}{|\delta+it|\,|x+it|}
   \le \frac{|t|}{|\delta+it|}
        +\frac{\delta}{|\delta+it|}\,\frac{|t|}{|x+it|}\le2 .
```
The pole alone costs at most one. The other terms cost $`\exp(O(\delta H(t)))=O(1)`$. By the absolute Euler product, $`|1/\zeta_F(1+it)|\le C\zeta_F(1+\delta)`$. For all large $`d`$ we have $`\delta\le\eta`$. Integrate the real logarithmic derivative bound from $`\delta`$ to $`\eta`$ to obtain
```math
 \zeta_F(1+\delta)\le \zeta_F(1+\eta)
     \frac{\eta}{\delta}\exp(C\eta(\log D+d))
       \le C_B^d H(t).
```
This proves GS5 even when the distance of the possible real zero from one is arbitrarily small.

## Pairing with the actual intensity

Since $`|\phi(1/2+it)|=1`$, GS4 and GS5 imply
```math
 |E(z,1/2+it)|\le 2\sqrt{U_*(z)}
       + C_B^d\sqrt D\,(1+|t|)^{2d+1}.                                \tag{GS6}
```
Here $`H(2t)\le C_B^d(1+|t|)`$ follows from LF2. Continuity gives the bound at the central point. The normalized height has the weighted first moment
```math
 \int e\sqrt{U_*}\,d\mu\le C_B^d\sqrt D\,\bar e .                      \tag{GS7}
```
Indeed the region $`U_*\le D`$ costs at most $`\sqrt D\,\bar e`$. On $`U_*>D>1`$ there is exactly one line above $`D`$. Unfolding therefore gives $`K\int_D^\infty H_e(y)y^{-3/2}\,dy`$. Using $`H_e(y)\le C_B^d D\bar e/K`$ from WM9 and integrating gives GS7. [Horospherical estimate WM9](weighted-moments-and-the-spherical-energy-projection.md#the-deep-half-of-the-scalar-mean-square).

Take the analytic continuation $`M_{i\theta}e`$ of the product of the hyperbolic circle means from LS2, with $`0<\theta<\pi/2`$. Let $`g_\pm`$ carry $`i`$ to $`\pm\sin\theta+i\cos\theta`$ in each factor. Polarization bounds its modulus by the compact average of
$`(\cos\theta)^{-3d}\sqrt{e(gkg_+)e(gkg_-)}`$. Each fixed right translate moves each base point a bounded distance depending only on $`\theta`$. At every embedding the logarithm of a line's height factor is a Busemann function with Lipschitz constant one. Thus $`U_*(g)\le\exp(C_\theta d)U_*(gkg_\pm)`$, where $`k`$ ranges over the product of rotation groups. Right invariance of Haar and Cauchy–Schwarz on the two translated factors give
```math
 \int (1+\sqrt{U_*})|M_{i\theta}e|\,d\mu
     \le C_\theta^d \int (1+\sqrt{U_*})e\,d\mu ,
 \qquad \int |M_{i\theta}e|\,d\mu\le C_\theta^d\bar e .                \tag{GS8}
```
Pair GS6 with the continued mean. By GS7–GS8 the integral in absolute value is at most $`C_{B,\theta}^d\sqrt D(1+|t|)^{2d+1}\bar e`$. Its spectral value for almost every $`t`$ is
```math
 \int (M_{i\theta} e)(z)E(z,1/2+it)\,d\mu(z)
       =P_{-1/2+it}(\cos\theta)^d Z_e(1/2+it).
```
For the identification, the compact-window multiplier identity of LS2 holds in $`L^2`$. On any compact $`t`$ interval GS6 bounds the kernel by a fixed multiple of $`1+\sqrt{U_*}`$. Cut the continued mean off on compact subsets exhausting the quotient. The cutoff functions converge to the continued mean both in $`L^2`$ by LS2 and in $`L^1((1+\sqrt{U_*})d\mu)`$ by GS8, and can be approximated by smooth compactly supported functions in both norms. For a compactly supported test its Eisenstein coefficient is the integral against $`E`$, by unfolding on the right and continuing to the boundary (equivalently by WM4–WM6 for the scalar channel). Passing to the limit identifies the compact-window coefficient with the displayed integral. The same identification applies to $`e`$. [Analytic continuation and multiplier in LS2](scattering-below-the-covering-height.md#an-exponential-spectral-tail-for-the-actual-intensities).

For $`0<\theta'<\theta`$ the positive Mehler integral in LS2 gives $`P_{-1/2+it}(\cos\theta)\ge c_{\theta',\theta}\exp(\theta'|t|)`$. Given $`b<\pi/2`$, choose $`b<\theta'<\theta<\pi/2`$. The boundedness of $`(1+v)^3\exp(-(\theta'-b)v)`$ for $`v\ge0`$ absorbs the entire polynomial, proving GS1. Squaring and using the exact Plancherel identity WM6 proves GS2.

At the covering height $`u=(\pi/4)^d/D`$, the sufficient relative-error criterion of WM4 is $`\|Pe\|_2^2=o((K/u)\bar e^2)`$. The ratio of the scale $`D/K`$ in GS2 to $`K/u`$ is exactly $`(\pi/4)^d/K^2`$. It can grow with the field since AH1 gives $`K\le D^{-1/2+o(1)}`$. For the two directions in WM7 there is also the lower bound $`c_B^d(D/K)s_f^2\bar e^2`$, where $`s_f`$ is the fraction of energy in the embedded identity cusp. Improving the scale thus requires information on how the actual intensity is distributed, or a sharper estimate for its signed covariance with the count. The Salem gap remains open.
