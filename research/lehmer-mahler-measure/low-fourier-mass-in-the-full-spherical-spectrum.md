# Low Fourier mass in the full spherical spectrum

Let $`e=\sum_i a_i|f_i|^2`$ be an actual weight-three intensity, with $`a_i\ge0`$ and Petersson probability mean $`\bar e>0`$. Use the bounded-Salem family of growing even trace degree $`d`$, discriminant $`D`$ and growing root discriminant $`r=D^{1/d}`$. Write $`K`$ for the horosphere residue and $`P`$ for the spherical continuous projection of WM4. All estimates below are uniform in the number and choice of input directions. The constants in the family estimates may depend on the Salem ceiling $`B`$. [Spectral normalization WM4–WM6](weighted-moments-and-the-spherical-energy-projection.md).

For each cusp and signed Fourier orbit use its normalized frequency $`x_\rho`$ and its actual finite-sheet averaged weight $`w_\rho\ge0`$ in HB3. Write $`Q=2^d D N\mathfrak n\le C_B^dD`$ as in FR4, so $`Qx_\rho`$ is a positive integer. Define
```math
 X=D^{-1/2},\qquad
 b_n=\sum_{Qx_\rho=n}w_\rho x_\rho^{-1/2},\qquad
 B_j=\sum_{\substack{1\le n\le QX\\j\sqrt d\le\log n<(j+1)\sqrt d}}b_n .
                                                                    \tag{LM1}
```
The scalar functionals $`B_j`$ are positive quadratic forms on a single input. There are at most $`1+\lfloor\log(QX)/\sqrt d\rfloor`$ bins when $`QX\ge1`$. The following estimate applies to their actual values, allowing interference among all source components within each Fourier coefficient. [Physical all-cusp weights HB3](horizontal-concentration-on-the-critical-height-bands.md#the-upper-band-selects-finitely-many-actual-fourier-rows). [Integral norm indexing FR4](frequency-rank-and-the-full-period-spectrum.md#positive-approximation-by-finitely-many-coefficient-maps).

Put $`s_t=1/2+it`$, use $`L^2(dt/(2\pi))`$ for spectral norms, and set
```math
 a(t)=\frac{\Gamma(5/2+it)}{(4\pi)^{1/2+it}},\qquad
 M(t)=a(t)^d\sum_{1\le n\le QX} b_n(n/Q)^{-it}.
```
Then
```math
 \left|\sqrt K\,\|Pe\|_2-\|M\|_{L^2(dt/(2\pi))}\right|
       \le D^{1/4+o(1)}\bar e,\qquad
 \|M\|_{L^2(dt/(2\pi))}
       \asymp (3/8)^d d^{-1/4}\left(\sum_j B_j^2\right)^{1/2}.        \tag{LM2}
```
The comparison constants in the second statement are absolute. In particular, a power larger than $`1/4`$ in the normalized spectral norm can be detected by the low Fourier weights with an additive error of strictly smaller order.

## Removing the bounded part of the Eisenstein pairing

Let $`\phi(s)=\Lambda_F(2s-1)/\Lambda_F(2s)`$. In the reflected Mellin convention used here the scattering involution is $`(Jh)(t)=\phi(s_t)h(-t)`$. We first prove
```math
 \|Z_e(s_t)-(I+J)M(t)\|_{L^2(dt/(2\pi))}
                 \le D^{1/4+o(1)}\bar e.                              \tag{LM3}
```
The actual intensity pairs directly with the Eisenstein series on the line by the compact-exhaustion argument after GS8. On the whole space FRE1 bounds the remainder after subtracting $`U_*^{s_t}+\phi(s_t)U_*^{1-s_t}`$ by $`C_B^d(1+|t|)^{2d+1}D^{1/4}`$. Either radial term has modulus at most one when $`U_*\le1`$. Above height one the cusps are disjoint. For the first radial term HB3 therefore gives
```math
 M_{\rm cusp}(t)=\sum_\rho w_\rho x_\rho^{-1/2-it}
       \mathbb E\!\left[G^{1/2+it}\,\mathbf{1}_{G>x_\rho}\right],
```
where $`G`$ is the product of $`d`$ independent gamma variables of shape two and rate $`4\pi`$. The other term contributes $`JM_{\rm cusp}`$. [Direct intensity pairing GS7–GS8](global-critical-mean-square-of-the-period-energy.md#pairing-with-the-actual-intensity). [Global remainder FRE1](a-fourth-root-bound-for-the-nonconstant-eisenstein-remainder.md).

For $`x_\rho\le X`$ dropping the restriction costs at most $`\sum_{x_\rho\le X}w_\rho`$, since $`\sqrt{G/x_\rho}\le1`$ on the discarded event. The unrestricted expectation is $`a(t)^d`$, and $`a(0)=3/8`$. For $`X<x_\rho\le1`$ the total contribution is at most $`X^{-1/2}a(0)^d\sum_{x_\rho\le1}w_\rho`$. For $`x_\rho>1`$ use $`\sqrt G\,\mathbf{1}_{G>x_\rho}\le G^2x_\rho^{-3/2}`$ and $`\mathbb E G^2=(6/(4\pi)^2)^d`$. The HB3 cumulative bound $`\sum_{x_\rho\le V}w_\rho\le C^d(1+V)\bar e`$ gives $`\sum_{x_\rho>1}w_\rho/x_\rho^2\le C_1^d\bar e`$ by dyadic summation. These bounds give an error in LM3 of at most $`C_B^d(1+|t|)^{2d+1}D^{1/4}\bar e`$ pointwise.

Integrate its square up to $`|t|=3\log r`$. The extra factor in the norm is $`D^{o(1)}`$ since $`\log(1+\log r)=o(\log r)`$. Past this cutoff GS1 gives $`|Z_e|\le C_B^d\sqrt D e^{-d|t|}\bar e`$. The same bound holds for $`M`$ and $`JM`$ by $`|a(t)|\le C e^{-|t|}`$, $`x_\rho\ge1/Q`$ and HB3. Their tails are absorbed in LM3. [Global transform bound GS1](global-critical-mean-square-of-the-period-energy.md). [Stirling estimate](https://dlmf.nist.gov/5.11.E9).

## The reflected deep contribution

Define the low-frequency horosphere profile $`g`$ on all positive heights by
```math
 K g(y)\frac{dy}{y^2}
        =\sum_{x_\rho\le X}w_\rho\,{\rm Law}(G/x_\rho)(dy),\qquad
 M(t)=K\int_0^\infty g(y)y^{-3/2+it}\,dy .
```
Write $`g_h=\mathbf{1}_{y>1}g`$ and $`M_h`$ for its Mellin transform with this same factor $`K`$. The density $`p_d`$ of $`\log G`$ is a convolution power of the bounded probability density of the logarithm of a single gamma variable, so $`\|p_d\|_\infty\le C`$. Thus $`Kg(y)=y\sum_{x_\rho\le X}w_\rho p_d(\log(x_\rho y))`$. Below height one HB3 and Mellin Plancherel give $`\|M-M_h\|_2\le C^d\bar e`$. The full profile belongs to $`L^2(dy/y^2)`$ by gamma decay in the finite sum for $`M`$ (or directly from the gamma densities). Moreover $`K\int g_h\,dy/y^2\le\bar e`$, since the low terms are contained in the full positive profile on the disjoint cusps.

For a real seed supported above one the uncentered incomplete Eisenstein sum has at most one nonzero term pointwise. Unfolding its variance and using $`S^*S=I+J`$ in WM4 give the exact reflected inner product
```math
 \langle M_h,JM_h\rangle=-K^3
                    \left|\int_1^\infty g_h(y)\frac{dy}{y^2}\right|^2.
                                                                    \tag{LM4}
```
Indeed the geometric variance is $`K\int g_h^2dy/y^2-K^2|\int g_hdy/y^2|^2`$. Multiplying by $`K`$ expresses it in the spectral normalization of $`M_h`$, with first term $`\|M_h\|_2^2`$. Compactly supported seeds above one approximate $`g_h`$ in both integrals. Since $`J`$ is a self-adjoint isometric involution, LM4 gives $`|\|(I+J)M_h\|_2-\sqrt2\|M_h\|_2|\le\sqrt{2K}\,\bar e`$. Transfer to $`M`$ by its low-height error. Combining with LM3, $`K\le D^{-1/2+o(1)}`$, and $`\|Z_e\|_2=\sqrt{2K}\|Pe\|_2`$ proves the first statement of LM2. [Variance and Plancherel WM4–WM6](weighted-moments-and-the-spherical-energy-projection.md#the-energy-component-seen-by-the-cusp-count). [Residue estimate AH1](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md).

## Positive interactions in logarithmic norm intervals

Let $`G_1,G_2`$ be independent gamma variables of shape $`5/2`$ and rate $`4\pi`$. The density of $`\log(G_1/G_2)`$ is $`p(v)=\Gamma(5)(2\cosh(v/2))^{-5}/\Gamma(5/2)^2`$. The change of variables $`G_1=e^vG_2`$ gives this formula and its characteristic function $`\varphi(t)=|a(t)/a(0)|^2`$. Fourier inversion with $`p^{*d}`$ the $`d`$-fold convolution now gives
```math
 \|M\|_2^2=(3/8)^{2d}
     \sum_{m,n\le QX} b_m b_n\,p^{*d}(\log(m/n)).                     \tag{LM5}
```
In particular all mixed terms in the actual norm are positive. [Euler beta integral](https://dlmf.nist.gov/5.12.E3).

There are absolute $`c,C>0`$ such that
```math
 p^{*d}(v)\ge c/\sqrt d\quad (|v|\le\sqrt d),\qquad
 p^{*d}(v)\le \frac C{\sqrt d}
           \exp[-c\min(v^2/d,|v|)]\quad (v\in\mathbb R).              \tag{LM6}
```
For the lower bound and the global supremum bound, $`\varphi(t)=1-\sigma^2t^2/2+O(t^4)`$ with $`\sigma^2>0`$, $`|\varphi(t)|<1`$ off zero, and $`\varphi`$ is integrable with exponential decay. Hence $`\varphi(t/\sqrt d)^d`$ converges in $`L^1(dt)`$ to $`\exp(-\sigma^2t^2/2)`$. Inside $`|t|\le\delta\sqrt d`$ use Gaussian domination and beyond it use $`\sqrt d\|\varphi\|_1\sup_{|s|\ge\delta}|\varphi(s)|^{d-1}`$. Inversion gives uniform convergence of $`\sqrt d\,p^{*d}(v\sqrt d)`$ to a positive Gaussian density, bounded below on $`[-1,1]`$. Finitely many small $`d`$ are covered by positivity and continuity. To obtain the decaying upper bound, convolve the laws of two partial sums with sizes differing by at most one. At least one summand has magnitude at least $`|v|/2`$ in the convolution integral. Bound the opposite density by $`C/\sqrt d`$ and the tail probability by $`2\exp[-c\min(v^2/d,|v|)]`$. The latter follows from Chernoff's inequality since $`\int e^{sv}p(v)dv\le e^{Cs^2}`$ on a fixed interval about zero. The case $`d=1`$ follows from the explicit density.

Within one bin LM6 bounds the kernel below by $`c/\sqrt d`$. Between bins with indices $`j,k`$ and $`|j-k|\ge2`$, the separation of the arguments is at least $`(|j-k|-1)\sqrt d`$, giving an upper bound $`C e^{-c(|j-k|-1)}/\sqrt d`$. The other pairs cost $`C/\sqrt d`$. Sum using $`\sum_j B_j B_{j+\ell}\le\sum_j B_j^2`$ to prove the second part of LM2.

## A necessary physical mass for a large projection

Write $`q(v)=\bar e^{-1}\sum_{x_\rho\le v}w_\rho`$. At the level of powers of $`D`$, one scalar suffices. For $`1/Q\le v\le X`$ put $`H=\sup_v q(v)/\sqrt v`$ (zero for an empty interval). Then
```math
 H\ \le\ \frac{\sum_{n\le QX}b_n}{\bar e}
     \le \left(1+\tfrac12\log(QX)\right) H \qquad(QX\ge1).             \tag{LM7}
```
The first inequality is positivity. For the second integrate by parts on the finite step function $`q`$ to get $`q(X)/\sqrt X+\tfrac12\int_{1/Q}^X q(v)v^{-3/2}dv`$, including an atom at the lower endpoint. The numbers of bins and the factor in LM7 are $`D^{o(1)}`$. The ratio between the sum of the $`B_j`$ and their Euclidean norm is at most the square root of the number of bins. Consequently, for each fixed $`\alpha>1/4`$ the uniform bound $`\sqrt K\|Pe\|_2/\bar e\le D^{\alpha+o(1)}`$ is equivalent to $`H\le D^{\alpha+o(1)}`$.

For instance, if $`K\|Pe\|_2^2/\bar e^2\ge D^{1/2+\delta}`$ with fixed $`\delta>0`$, there is a frequency threshold $`v\le D^{-1/2-\delta+o(1)}`$ such that $`q(v)\ge D^{1/4+\delta/2-o(1)}\sqrt v`$. Indeed LM2 and LM7 imply this last inequality at a maximizer, and HB3 gives $`q(v)\le C^d(1+v)`$. If $`s_{-1/2}`$ denotes the fraction of source Petersson mass in the retained span of FR7, all coefficient maps below $`X`$ vanish on its orthogonal complement by FR3–FR6. Thus $`b_n(e)=b_n(\sum_i a_i|P_{-1/2}f_i|^2)`$ for $`n\le QX`$. Applying HB3 to the projected inputs gives $`\sum b_n\le C_B^d\sqrt D\,s_{-1/2}\bar e`$. This sharpens the dependence on the retained mass in FR7 to
```math
 K\|Pe\|_2^2/\bar e^2
      \le D^{1/2+o(1)}+C_B^d D s_{-1/2}^2.                            \tag{LM8}
```
In particular the same large projection forces $`s_{-1/2}\ge D^{-1/4+\delta/2-o(1)}`$. HB3 also puts at least $`\tfrac12 q(v)\bar e`$ of the physical energy at $`U_*\ge (8\pi)^{-d}/v`$ for the threshold just found. This follows by its inverse first gamma moment and disjointness above one. Uniform decay of these low-frequency weights for the arithmetic packet, and estimates below the fourth-root error in LM2, remain open. [Rank and retained span FR3–FR7](frequency-rank-and-the-full-period-spectrum.md).

## Lower bounds down to the covering-height scale

The additive fourth-root loss in LM2 can be removed from its lower bound. There is an absolute $`C`$ such that, eventually along the family,
```math
 \sqrt K\,\|Pe\|_2\ge(1-e^{-d})\|M\|_2-C^d K D^{-1/4}\bar e .          \tag{LM9}
```
To see this, fix $`Y>1`$, write $`g_Y=\mathbf{1}_{y>Y}g`$, and let $`M_Y`$ be its transform. The disjoint cusp variance gives $`\|Sg_Y\|_2\le\sqrt K\,\|g_Y\|_{L^2(dy/y^2)}`$. Since $`Sg_Y`$ lies in the range of $`P`$, unfolding and $`H_e\ge g`$ give
```math
 \|Pe\|_2\,\|Sg_Y\|_2
 \ge \langle e,Sg_Y\rangle
 \ge K\int g_Y^2\,\frac{dy}{y^2}-K\bar e\int g_Y\,\frac{dy}{y^2}.
```
Cauchy–Schwarz on a set of height measure $`1/Y`$ now gives $`\sqrt K\,\|Pe\|_2\ge\|M_Y\|_2-K\bar e/\sqrt Y`$, including the case $`g_Y=0`$.

For the single log-gamma density $`p_1`$ of the reflected-deep-contribution calculation, $`e^{-v}p_1(v)`$ is bounded and integrable. Young's convolution inequality gives $`e^{-v}p_d(v)\le C^d`$ by taking one $`L^\infty`$ norm and $`d-1`$ $`L^1`$ norms. Thus $`Kg(y)\le C^d y^2\sum_{x_\rho\le X} w_\rho x_\rho`$. By Mellin Plancherel on $`0<y\le Y`$,
```math
 \|M-M_Y\|_2\le C^d Y^{3/2}\sum_{x_\rho\le X} w_\rho x_\rho
              \le C_1^d d^{1/4}(YX)^{3/2}\|M\|_2 .
```
Indeed $`\sum w_\rho x_\rho=X^{3/2}\sum b_n (n/(QX))^{3/2}`$. For the bin containing $`\log(QX)`$ and the bin immediately below it bound the last weight by one. In the $`k`$th bin below the top, $`k\ge2`$, it is at most $`\exp[-3(k-1)\sqrt d/2]`$. Cauchy–Schwarz in the bins followed by LM2 proves the estimate, independently of the number of bins. Empty sums cause no difficulty. Now take $`Y=\eta^d/X`$ for a sufficiently small absolute $`\eta>0`$. Then $`Y>1`$ eventually and the discarded relative norm is at most $`e^{-d}`$, proving LM9.

There is a direct bound on each cumulative weight. Set $`g_0=e^{1-\gamma}/(4\pi)`$, $`\sigma^2=\pi^2/6-1`$, and $`u_v=g_0^d e^{-\sigma\sqrt d}/v`$. Whenever $`u_v>1`$,
```math
 q(v)\le 2K/u_v+2\sqrt{K/u_v}\,\|Pe\|_2/\bar e .                     \tag{LM10}
```
The single shape-two log-gamma variable has mean $`\log g_0`$ and variance $`\sigma^2`$ by two derivatives of its gamma moment at zero. The one-sided Chebyshev inequality gives $`\Pr(G\ge g_0^d e^{-\sigma\sqrt d})\ge1/2`$. A row with $`x_\rho\le v`$ thus puts at least half its weight in $`U_*\ge u_v`$ by HB3. The spherical count there is an indicator of Haar mean $`m=K/u_v`$. Its centering lies in the range of $`P`$ and has norm $`\sqrt{m(1-m)}\le\sqrt m`$. Pairing this indicator with $`e`$ proves LM10. [Logarithmic derivatives of the gamma function](https://dlmf.nist.gov/5.15).

For $`u_0=(\pi/4)^d/D`$, the sufficient count criterion of WM4 is $`\|Pe\|_2^2=o((K/u_0)\bar e^2)`$. Even a bounded ratio forces, simultaneously for every $`1/Q\le v\le D^{-1/2}`$,
```math
 q(v)\le C^d K\sqrt{Dv}\le D^{o(1)}\sqrt v .                          \tag{LM11}
```
Here $`u_v>1`$ uniformly for large root discriminant. Apply LM10 and $`K\le D^{-1/2+o(1)}`$. LM9 retains the joint Euclidean constraint on the bin masses at the same target. These are necessary mass bounds for the projected-moment method. An upper bound for the whole spectrum at this scale still requires control of the other heights.
