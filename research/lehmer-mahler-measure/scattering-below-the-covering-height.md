# Spectral information below the cusp covering height

Let $`e=\sum_j w_j|f_j|^2`$, with nonnegative weights and actual parallel-weight-three synthesis directions on the adapted finite cover. Use WM4–WM6 for the all-cusp average $`H_e(y)`$, mean $`\bar e`$, constant $`K`$, projection $`P`$ and Rankin–Selberg transform $`Z_e`$. Give log-height $`x=\log y`$ its Lebesgue measure and set
```math
 k_e(x)=\sqrt K\,e^{-x/2}\bigl(H_e(e^x)-\bar e\bigr),\qquad
 G_e(t)=\int_{\mathbb R}k_e(x)e^{-itx}dx
       =K^{-1/2}Z_e(1/2-it).
```
The spectral measure is $`dt/(2\pi)`$. In particular $`\|k_e\|_2^2=2\|Pe\|_2^2`$. The trivial-character scattering relation is
```math
 G_e(t)=q(t)G_e(-t),\qquad
 q(t)=\frac{\Lambda_F(1+2it)}{\Lambda_F(1-2it)} .                  \tag{LS1}
```
This follows from $`S^*S=1+J`$ and the functional equation of $`\Lambda_F`$. The measures include every cusp and every finite sheet. [Projection identities WM4–WM6](weighted-moments-and-the-spherical-energy-projection.md#the-energy-component-seen-by-the-cusp-count).

## An exponential spectral tail for the actual intensities

For each $`0<b<\pi`$ an absolute $`C_b`$ gives, uniformly in the field, level, packet rank and $`T\ge0`$,
```math
 \int_{|t|\ge T}|G_e(t)|^2\frac{dt}{2\pi}
       \le C_b^d e^{-bdT}\|e\|_2^2 .                                 \tag{LS2}
```
Take the hyperbolic circle mean of radius $`s`$ in each real factor, denoting their product by $`M_s`$. It averages the right translates $`g k a(s)`$ over the product compact group with $`a(s)=\mathop{\rm diag}(e^{s/2},e^{-s/2})`$ in each factor. For real $`s`$ its multiplier on LS1 is $`P_{-1/2+it}(\cosh s)^d`$. Indeed each Eisenstein series has Laplace eigenvalue $`1/4+t^2`$ at every place. Its circle mean solves the radial eigenfunction equation with derivative zero at radius zero and initial value the original function. The regular radial solution with value one is the indicated Legendre function. One may first apply this to smooth bounded spectral windows and use self-adjointness of the real circle mean.

The product mean continues holomorphically in $`L^2`$ to $`|\mathop{\rm Im}s|<\pi/2`$. Polarize the real expression for each $`|f_j|^2`$ by continuing the holomorphic form at $`i e^s`$ and the conjugate form by the conjugate of its value at $`i e^{\bar s}`$, with the weight automorphy factors. At $`s=i\theta`$ the two base points are $`-\sin\theta+i\cos\theta`$ and $`\sin\theta+i\cos\theta`$. For a real left translate $`g`$ and classical weight-three form $`f`$, the invariant modulus at $`gz`$ is $`(\mathop{\rm Im}z)^{3/2}|j(g,z)|^{-3}|f(gz)|`$. Also $`|j(a(i\theta),\pm i)|=1`$. The two invariant factors therefore cost $`(\cos\theta)^{-3}`$ per place. Cauchy–Schwarz on the weighted forms bounds the polarized intensity by $`(\cos\theta)^{-3d}\sqrt{e(g g_+)e(g g_-)}`$, where $`g_\pm`$ are real translates sending $`i`$ to the two points in every factor. Right invariance of group Haar and compact averaging give
```math
 \|M_{v+i\theta}e\|_2\le(\cos\theta)^{-3d}\|e\|_2
       \qquad(v\in\mathbb R,\ |\theta|<\pi/2).
```
The real factor $`a(v)`$ is absorbed in the real left translate. Compactly supported tests give weak holomorphy by local domination, and the locally uniform norm bound extends it to all $`L^2`$ tests.

Against compact spectral windows the multiplier formula continues to $`s=i\theta`$. For $`0<\theta<\pi/2`$ the multiplier is the $`d`$th power of the Ferrers function
```math
 P_{-1/2+it}(\cos\theta)=\frac{\sqrt 2}{\pi}\int_0^\theta
        \frac{\cosh(t v)}{\sqrt{\cos v-\cos\theta}}\,dv .
```
For $`0<\theta'<\theta`$ this is at least $`c_{\theta',\theta} e^{\theta'|t|}`$ by integrating on a fixed subinterval above $`\theta'`$. WM4 bounds the squared norm of the transformed spectral profile by twice the squared norm of the continued mean. Take $`b<2\theta'<2\theta<\pi`$ and exhaust the spectral line to obtain LS2. [Mehler–Dirichlet formula, DLMF 14.20.9](https://dlmf.nist.gov/14.20.E9).

## Finite rank of the remaining unobserved spectrum

Fix $`a=\log u_0\le0`$ and translate the log-height variable by $`a`$, writing $`g_a(t)=e^{iat}G_e(t)`$. Let $`\chi_T`$ be multiplication by $`1_{[-T,T]}`$. There is an orthogonal projection $`Q_{F,T}`$ on this frequency band, independent of the packet and of $`a`$, with
```math
 \begin{aligned}
 \mathop{\rm rank}Q_{F,T}
    &\le C(1+T)(\log D+d\log(2+T)),
 \\ \|G_e\|_2^2
    &\le 8K\int_{u_0}^\infty|H_e(y)-\bar e|^2\frac{dy}{y^2}
      +9\|(1-\chi_T)G_e\|_2^2+\|Q_{F,T}\chi_T g_a\|_2^2 .
 \end{aligned}                                                        \tag{LS3}
```
Only the phase applied to the input depends on $`a`$. For even-degree bounded-Salem sequences with $`r=D^{1/d}\to\infty`$, take $`T=2+\log r`$ and $`u_0=(\pi/4)^d/D`$. Combining WM1, WM10 and LS2 with $`b=2`$ gives
```math
 2\|P e\|_2^2\le C_B^d\,\frac D K\,\bar e^2
                      +\|Q_{F,T}\chi_Tg_a\|_2^2,\qquad
 \mathop{\rm rank}Q_{F,T}\le C d(1+\log r)^2 .                        \tag{LS4}
```
Indeed $`\|e\|_2^2\le C_B^dD^2\bar e^2`$ and $`e^{-2dT}\le D^{-2}`$. The last term is an explicit projection of the critical Dirichlet series WM5–WM6. Its rank bound leaves its norm undetermined. [Energy estimate down to the Minkowski height WM10](weighted-moments-and-the-spherical-energy-projection.md#the-deep-half-of-the-scalar-mean-square).

Let $`\mathcal H_\pm`$ be Fourier transforms of $`L^2`$ functions supported respectively on the positive and negative log-height half-lines, with orthogonal projections $`P_\pm`$. With our convention $`\mathcal H_-`$ is the upper half-plane Hardy space. Let $`R g(t)=g(-t)`$. The shifted scattering involution is $`J_a=q_a R`$, with
```math
 q_a(t)=e^{2iat}q(t)=\frac{B(t)}{b_0(t)e^{-2iat}},\qquad
 B(t)=\frac{\xi_F(1+2it)}{\xi_F(1-2it)},\quad
 b_0(t)=\frac{t-i/2}{t+i/2},\quad
 \xi_F(s)=s(s-1)\Lambda_F(s).
```
The denominator is inner in the upper half-plane since $`a\le0`$. The numerator is a Blaschke product up to a constant of modulus one. Its zeros are $`z_\rho=\gamma/2+i(1-\beta)/2`$ for the nontrivial zeros $`\rho=\beta+i\gamma`$ of $`\zeta_F`$, with multiplicity. Indeed $`\xi_F(1/2+z)`$ is even, entire and of order one. Pair its nonzero roots at $`z,-z`$ in the Hadamard product and retain the central zero with its multiplicity. In the original variable the real part of its logarithmic derivative at $`\sigma+i\tau`$ is consequently $`\sum_\rho(\sigma-\beta)/|\sigma+i\tau-\rho|^2`$ for $`\sigma\ge1`$. The argument derivative of $`B`$ on the line is $`4\mathop{\rm Re}\xi'_F/\xi_F(1+2it)`$, precisely the sum $`\sum_\rho 2\mathop{\rm Im} z_\rho/|t-z_\rho|^2`$. The Blaschke convergence condition follows from order one and $`0<\mathop{\rm Im}z_\rho<1/2`$. The product has that same argument derivative on every compact real interval, hence agrees with $`B`$ up to a constant. This excludes an extra exponential factor. [Completed Dedekind function and its zeros, Kadiri and Ng](https://arxiv.org/abs/1201.3932).

Multiplication by an upper half-plane inner function maps $`\mathcal H_-`$ isometrically into itself. Hence $`q_a\mathcal H_-\supseteq B\mathcal H_-`$. Since $`R`$ interchanges the half-lines,
```math
 P_++J_aP_+J_a^*\ \succeq\ I-P_{\mathcal K},\qquad
             \mathcal K=\mathcal H_-\ominus B\mathcal H_- .
```
For one zero $`z`$, the complement of $`((t-z)/(t-\bar z))\mathcal H_-`$ in $`\mathcal H_-`$ is the Hardy evaluation line at $`z`$. Indeed the subspace consists exactly of the functions vanishing there, by division by the Blaschke factor, and the Cauchy formula supplies the evaluation kernel. In measure $`dt`$ its normalized squared modulus is $`\mathop{\rm Im}z/(\pi|t-z|^2)`$. Successive zero factors multiply each new evaluation line by the previous partial product, preserving its modulus. These lines exhaust $`\mathcal K`$ because multiplication by the partial products and by their conjugates converges strongly on boundary $`L^2`$. Thus the positive contraction $`A_T=\chi_TP_{\mathcal K}\chi_T`$ has trace
```math
 \mathop{\rm tr} A_T=
   \sum_\rho\int_{-T}^T
         \frac{\mathop{\rm Im}z_\rho}{\pi|t-z_\rho|^2}\,dt .
```
The trace is the same in $`dt/(2\pi)`$ by unitary normalization. Zeros with $`|\gamma|\le4(T+1)`$ each cost at most one. Their number is $`O((T+1)(\log D+d\log(T+2)))`$. Indeed every unit interval about $`v`$ contains $`O(\log D+d\log(2+|v|))`$ zeros by the positive zero sum at $`2+iv`$. The explicit logarithmic derivative of $`\xi_F`$ there satisfies this bound by Stirling's formula and the absolute Euler product at two. For the latter, the sum of residue degrees over a rational prime is at most $`d`$. For farther zeros the integral is $`O(T/\gamma^2)`$ since $`\mathop{\rm Im}z_\rho<1/2`$. Summing the unit-interval estimate gives the asserted majorant.

Take $`Q_{F,T}=1_{(1/2,1]}(A_T)`$, of rank at most twice the trace. For a band-limited $`J_a`$-fixed vector $`w`$, the projection inequality gives $`2\|P_+w\|^2\ge\|w\|^2-\langle A_Tw,w\rangle`$. The spectral theorem then gives $`\|w\|^2\le4\|P_+w\|^2+\|Q_{F,T}w\|^2`$. Now $`w=\chi_Tg_a`$ is fixed because the band is reflection-invariant. Bound $`\|P_+w\|^2`$ by $`2\|P_+g_a\|^2+2\|(1-\chi_T)g_a\|^2`$ and add the squared high-frequency norm. Plancherel in shifted log-height gives LS3.

## Exact invisibility in the unrestricted scalar channel

Given any field and any cutoff $`u_0>0`$, LS1 admits infinitely many linearly independent real signed log-height profiles vanishing identically for $`x>\log u_0`$. They are actual horospherical averages of signed spherical $`L^2`$ functions. To construct them, take a nonzero even real smooth bump $`\psi`$ supported in $`[-1,1]`$ with positive integral. Write $`K_\nu`$ for the modified Bessel function. Put
```math
 G_A(t)=\widehat\psi(t)\frac{K_{it}(A)^d}{\Lambda_F(1-2it)},
 \qquad
 \mathop{\rm supp}\mathcal F^{-1}G_A
       \subseteq\bigl(-\infty,\,1-\log D-d\log(A/(2\pi))\bigr].
                                                                    \tag{LS5}
```
Evenness of the numerator gives precisely LS1. The profile is real because $`G_A(-t)=\overline{G_A(t)}`$. It is nonzero at small nonzero $`t`$ because $`K_0(A)>0`$ and the only zeta pole there is at $`t=0`$. Choose $`A`$ large enough for any prescribed cutoff. The even polynomial multiples $`t^{2m}G_A(t)`$ have the same support bound and are linearly independent. To realize each as an automorphic average, take the inverse log Fourier transform, undo the unitary change to $`K\,dy/y^2`$, and denote the resulting vector by $`h`$. Then $`S^*(Sh/2)=h`$ by WM4, since the scattering involution fixes $`h`$.

For the support, Basset's cosine integral gives
```math
 \frac{K_{it}(A)}{\Gamma(1/2-it)}
   =\frac{(A/2)^{it}}{\sqrt\pi}\int_0^\infty
                  \cos(Aw)(1+w^2)^{-1/2+it}\,dw .
```
On the horizontal line $`\mathop{\rm Im}t=\epsilon>0`$ this integral converges absolutely and its inverse log Fourier support is at most $`-\log(A/2)`$, since $`\log(1+w^2)\ge0`$. The reciprocal Dedekind series for $`1/\zeta_F(1-2it)`$ on that line is absolutely convergent and adds shifts $`-2\log N\mathfrak a\le0`$. The completed denominator contributes the further phase $`(D/\pi^d)^{it}`$, while $`\widehat\psi`$ has inverse support in $`[-1,1]`$. Convolving these finite measures on the shifted line proves the indicated support bound there. [Basset's integral, DLMF 10.32.11](https://dlmf.nist.gov/10.32.E11).

For clarity, the passage to the real line needs only fixed-field polynomial bounds. Uniformly for $`0\le\epsilon\le1/4`$, the cosine integral grows at most polynomially in $`|\mathop{\rm Re}t|`$: integrate by parts once in $`w`$, bounding the differentiated power at infinity by $`C(1+|t|)/(1+w)^2`$. The reciprocal zeta factor has polynomial growth too. For $`1\le\sigma\le3/2`$ and $`|v|\ge2`$, the classical fixed-field vertical-strip bounds for $`\zeta_F`$ and its derivative are $`O_F((2+|v|)^N)`$ for some fixed $`N`$. The derivative follows by Cauchy on a slightly larger strip. With $`\delta=(2+|v|)^{-8N-4}`$, the Euler logarithm and $`3+4\cos x+\cos(2x)\ge0`$ give
```math
 \zeta_F(\sigma+\delta)^3
       |\zeta_F(\sigma+\delta+iv)|^4|\zeta_F(\sigma+\delta+2iv)|\ge1 .
```
The first factor before cubing is $`O_F(1/\delta)`$. Hence the middle modulus before its fourth power is at least $`c_F\delta^{3/4}(2+|v|)^{-N/4}`$. This exceeds twice the cost of shifting back by $`\delta`$, namely $`O_F(\delta(2+|v|)^N)`$, for large $`|v|`$. On compact portions of the line use nonvanishing at real part one, taking the reciprocal as zero at the pole. The bump transform decays faster than any fixed power, uniformly on the shifted lines. Dominated convergence therefore gives the asserted real-boundary $`L^2`$ support even after polynomial multiplication. [Rademacher's vertical-strip estimates](https://geodesic.mathdoc.fr/item/MZ_1959__72_183607/).

The actual intensities have additional regularity. LS2 gives $`G_e`$ a finite squared exponential moment with any strictly smaller exponent. Its inverse Fourier transform is analytic on a horizontal strip of positive width by Cauchy–Schwarz and Fourier inversion. Thus an actual centered average that vanishes on an open height interval vanishes everywhere. For a nonzero intensity made from cusp forms, $`H_e(y)\to0`$ as $`y\to\infty`$ and $`\bar e>0`$, so it cannot be identically equal to its mean. LS5 tests precisely the reach of the scattering identity without these holomorphic constraints. LS4 retains the finite-dimensional contribution that requires a quantitative estimate for the actual spectrum.
