# What the full torus period sees in a two-place Salem lift

Take the first field-doubling positive square root $`\alpha=\sqrt{\sigma}`$ of a Salem number, after any earlier square roots that stayed in its field. Write $`F_0=\mathbb Q(\sigma+\sigma^{-1})`$, $`d=[F_0:\mathbb Q]`$, $`F=\mathbb Q(\alpha+\alpha^{-1})`$ and $`E=\mathbb Q(\alpha)`$. Thus $`[F:\mathbb Q]=2d`$, with exactly two real places split in $`E`$. On an explicit compact arithmetic quotient of $`\mathbb H^5\times\mathbb H^5`$, the marked flat contains a circle's worth of translates of a short closed diagonal geodesic. In a genuine joint spectral interval tending to $`(4,4)`$ from the tempered side, the squared full-flat periods divided by the squared periods on any individual translated geodesic, each summed over that joint spectrum, give a ratio
```math
                         \asymp (1+\ell)^{-1}
              \ll \frac{\log\sigma\,(\log(3d))^{26}}{d}.                 \tag{FT1}
```
Here $`\ell`$ is the circumference of the transverse parameter circle in the physical metric. For every nonnegative spherical spectral filter whose kernel cannot reach another lift, the ratio to the mean squared period of the translated geodesics has sharp upper asymptotic $`1/(c_0\ell)`$ as $`d,\ell\to\infty`$. For the original diagonal geodesic the sharp upper asymptotic is $`1/(2c_0\ell)`$, where
```math
             c_0=\frac{2\sqrt2}{\pi^2}\big(\zeta(2)-\zeta(4)\big).
                                                                           \tag{FT2}
```
These ratios involve squared periods of actual ambient eigenfunctions. They quantify the loss in replacing the individual short orbits by their common mean in this doubled signature. [Field and signature of the lift DP2](forcing-even-degree-in-lehmers-problem.md#the-first-doubling-of-an-odd-trace-degree-salem-number). [Relative unit spacing UF4–UF5](a-band-of-large-eigenvalues-for-logarithmic-unit-translates.md#primitive-periods-over-the-same-totally-real-field).

## An embedded tube about the arithmetic flat

Over $`F`$ use the quaternion algebra definite at all infinite places and split at all finite places, which exists since $`[F:\mathbb Q]`$ is even. Let $`\mathcal O`$ be a maximal quaternion order and use the full lattice $`O_E\oplus\mathcal O`$ with the sum of the two reduced norm forms. At the two split places its signature is $`(5,1)`$. At the others it is definite, hence it is anisotropic over $`F`$. The proper integral group, acting effectively on the two spaces of negative lines, gives a compact arithmetic orbifold $`X`$. Write $`\mathscr A`$ for the product of the two geodesics belonging to the binary plane.

For distinct lifted flats put $`\Delta_1,\Delta_2`$ for the distances between their axes at the two places, allowing zero at an intersection. Then
```math
                         \Delta_1+\Delta_2\ge 2d\log 2 .                 \tag{FT3}
```
Indeed the projection between the marked binary planes has the form $`x\mapsto a x+c\bar x`$. The two coefficient norms $`U=N(a),V=N(c)`$ are integral by the local polar-unimodular quaternion calculation (IPR1), which uses no infinite signatures. If either coefficient vanishes, the complement map has norm form a scalar times the indefinite binary norm at a split place. Positive definiteness of the quaternion complement forces that scalar and the complement map to vanish, so the planes coincide. Two distinct planes cannot have a common ideal endpoint at a split place: their intersection line would descend over $`F`$ and have zero binary norm, impossible in the field $`E`$. At each compact place $`\sqrt{U_\tau}+\sqrt{V_\tau}\le1`$. At a split place $`j`$ the difference of the two compression eigenvalues is $`4\sqrt{U_jV_j}=\cosh^2\Delta_j-\cos^2\theta_j`$, where $`\theta_j`$ is the angle between the transported tangents. The formula at a crossing has $`\Delta_j=0`$. Taking the integral norm of $`UV\ne0`$ gives
```math
  \prod_{j=1}^2(\cosh^2\Delta_j-\cos^2\theta_j)\ge4^{2d}.
```
Now $`\cosh\Delta_j\le e^{\Delta_j}`$ proves (FT3). Thus the product of the open radius-$`b`$ tubes about the axes embeds modulo its stabilizer for $`b=d\log(2)/2`$. [Integral compression and the eigenvalue identities IPR1–IPR2](integral-binary-coefficients-and-coplanar-axis-counts.md#distances-at-every-degree).

Let $`\Lambda`$ be the logarithms, in the two expanding coordinates, of all relative norm-one units of $`E/F`$. It has rank two. Choose the axial parameters so that the logarithm of $`\alpha`$ is diagonal. The torus $`T=\mathbb R^2/\Lambda`$ carries Haar probability. Projection onto the perpendicular $`(1,-1)/\sqrt2`$ gives a circle of circumference $`\ell`$ since the diagonal direction is rational. Denote the covolume of $`\Lambda`$ by $`V`$. The actual flat stabilizer acts on $`T`$ by identity or simultaneous reversal about the chosen origin. Indeed an integral stabilizer preserves the binary plane and its full lattice. Its binary action is multiplication by a relative norm-one unit, possibly followed by conjugation. Every such translation extends by the identity on the quaternion order. Simultaneous conjugation on the field and on the quaternion algebra supplies a proper integral reverser. There is no interchange of the two real places in this $`F`$-linear group. Let $`w`$ be the order of the pointwise stabilizer of the flat in the effective group; it is finite. Thus the measure for radial functions in both normal spheres and a flat variable with Haar probability has the factor
```math
              C_T=\frac{|S^3|^2 V}{2w}.
```
The reversal accounts for the denominator two. On the oriented torus one may use the real probability-orthonormal transverse functions $`e_0=1`$, $`e_n(y)=\sqrt2\cos(2\pi n y/\ell)`$ for $`n\ge1`$. In the two axial coordinates the frequencies are $`(\xi_n,-\xi_n)`$, $`\xi_n=2\pi n/(\sqrt2\ell)`$.

For a joint eigenbasis $`\phi_j`$ orthonormal in physical volume, let $`P_j(y)`$ be the Haar-probability integral of $`\phi_j`$ along the primitive diagonal cycle at transverse $`y`$. This uses the full period even at a cycle with a reversing symmetry. Put $`p_{jn}=\int P_j(y)e_n(y)\,dy/\ell`$. The functions $`P_j`$ are even by the reverser. For nonnegative spectral weights giving finite energies $`h_j`$ the ratio of the two observed energies is exactly
```math
       \mathfrak f(h)=
       \frac{\sum_j h_j |p_{j0}|^2}
            {\sum_{n\ge0}\sum_j h_j |p_{jn}|^2}.                       \tag{FT4}
```
This is just disintegration of Haar probability and Parseval on the transverse circle; in particular the denominator measures the physical family of closed geodesics, including its original translation parameter. The spacing identity (UF5) gives $`\ell=iL_-/\sqrt2`$ for $`i=1`$ or $`2`$, where $`L_-`$ is the primitive period of the companion quadratic Salem-type field over $`F_0`$. Pontreau's two-height inequality for the independent primitive generators in their degree-$`4d`$ compositum gives $`\ell\gg d/(\log\sigma\,(\log(3d))^{26})`$, since the primitive period in the first field is at most $`\log\sigma`$. This is the arithmetic input in (FT1). [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3).

## All positive spherical filters below the return distance

Let $`k(r_1,r_2)`$ be a smooth compactly supported bi-radial kernel on the product of hyperbolic spaces with $`r_1+r_2<2d\log2`$ on its support. Suppose its spherical transform $`h(t_1,t_2)`$ is nonzero and nonnegative on the universal tempered spectrum, and its values $`h_j`$ on the physical joint spectrum are nonnegative as well. Its periodization acts on $`X`$ by these eigenvalues. These hypotheses include convolution squares of smooth bi-radial kernels of sufficiently small support. Define $`g(y)=\pi y/\sinh(\pi y)`$, with $`g(0)=1`$. Then
```math
    \mathfrak f(h)\le
    \left(1+\sum_{n\ge1} g\!\left(\frac{\pi n}{\sqrt2\ell}\right)^4
    \right)^{-1}.                                                       \tag{FT5}
```

To prove this, restrict $`k`$ to two geodesic lines and write $`K(s_1,s_2)=k(|s_1|,|s_2|)`$. Use the Euclidean Fourier transform with phase $`e^{-i\langle s,\xi\rangle}`$. By (FT3) only the flat stabilizer contributes to the two-point kernel on $`T\times T`$. Periodization gives
$`w\sum_{\lambda\in\Lambda}\{K(s-s'-\lambda)+K(s+s'-\lambda)\}`$.
On the even orthonormal modes this is diagonal, and for all $`n\ge0`$ it gives
```math
          \sum_j h_j |p_{jn}|^2=(2w/V)\widehat K(\xi_n,-\xi_n).         \tag{FT6}
```
The same factor occurs at $`n=0`$ and at $`n>0`$ because the latter modes are normalized cosines. Positive spherical inversion expresses $`\widehat K`$ as a mixture of the products of the restricted spherical-function densities at the two places, with weights $`h\,d\mu_{\rm Pl}`$. This uses only the universal tempered Plancherel formula; the left side of (FT6) includes every physical representation permitted by the filter. The Fourier integrals may be interchanged: the tempered spherical functions on a line are bounded in absolute value by the integrable function for $`t=0`$, and the smooth transform has rapid decay against Plancherel measure. [Spherical inversion in real hyperbolic space, section 6](https://doi.org/10.1007/s00208-026-03349-0).

For completeness, the density of the normalized spherical function restricted to a line in $`\mathbb H^5`$ is
```math
       H_t(\xi)=
       3\,\frac{g((t+\xi)/2)g((t-\xi)/2)}{|\Gamma(2+it)|^2},
       \qquad t\in\mathbb R.                                            \tag{FT7}
```
Indeed in the spherical unitary boundary model on $`\mathbb R^4`$ the fixed vector is proportional to $`(1+|x|^2)^{-2-it}`$. A translation along the axis acts by the dilation $`u=\log|x|\mapsto u+s`$ and phase $`e^{its}`$ after the unitary change of radial functions by $`e^{2u}`$. The Fourier transform of the resulting fixed vector at $`\xi-t`$ is $`\Gamma(1+i(t-\xi)/2)\Gamma(1+i(t+\xi)/2)/(2\Gamma(2+it))`$ by the beta integral. The squared radial norm before normalization is $`\int e^{4u}(1+e^{2u})^{-4}du=1/12`$. The Fourier transform of its correlation is the squared modulus of its Fourier transform, yielding (FT7) by $`|\Gamma(1+iy)|^2=g(y)`$. This calculation at $`t=0`$ also gives integrability of the positive restricted spherical function, since the fixed vector in the $`u`$ coordinate is integrable. [Euler beta integral](https://dlmf.nist.gov/5.12.E1). [Absolute gamma value](https://dlmf.nist.gov/5.4.E3).

One has $`H_t(\xi)\ge H_t(0)g(\xi/2)^2`$ for every real $`t,\xi`$. To see this write $`h_0=\log g`$. Its even second derivative is increasing with distance from zero: after rescaling by $`\pi`$ this follows from $`(\sinh x/x)^3\ge\cosh x`$ at positive $`x`$. For the last inequality the derivative of the logarithmic ratio has the sign of $`x(3+2\sinh^2x)-3\sinh x\cosh x`$, whose derivative is $`4\sinh x(x\cosh x-\sinh x)\ge0`$. Integrating $`h_0''`$ against the symmetric triangular kernel on $`[-|\xi|/2,|\xi|/2]`$ has its minimum when centered at zero, since a centered interval minimizes the integral of an even increasing function. The resulting second-difference inequality gives the claim. Applying it at both real places inside the positive spherical mixture gives (FT5).

As $`\ell\to\infty`$ the denominator in (FT5) is $`c_0\ell+O(1)`$, by the monotone integral comparison. Indeed $`\int_0^\infty g(y)^4dy=2(\zeta(2)-\zeta(4))/\pi`$, by expanding $`\sinh^{-4}x=16\sum_{m\ge2}\binom{m+1}{3}e^{-2mx}`$ and integrating $`x^4`$. The coefficient is attainable along sequences with $`d,\ell\to\infty`$. Choose a nonzero even real $`\psi\in C_c^\infty((-1,1))`$ with $`\widehat\psi(0)\ne0`$. Use the product of the multipliers $`\widehat\psi(Rt_j)^2`$, with $`R\to\infty`$ and $`R=o(d)`$. It has support radius at most $`2R`$ in each physical factor by finite propagation of the shifted wave equation, and is nonnegative also for imaginary spectral parameters. In (FT6) normalized by its constant-mode weight, the one-place measure on $`t\ge0`$ is proportional to $`\widehat\psi(Rt)^2 t^2(1+t^2)H_t(0)\,dt`$. It concentrates at zero with convergence of every fixed polynomial moment, by scaling, (FT7) and rapid decay. [Scalar hyperbolic Plancherel density](https://doi.org/10.1016/0393-0440(94)90047-7).

For the Riemann sum at each $`t_1,t_2`$, the one-place ratio $`H_t(\xi)/H_t(0)`$ is at most one because $`\log g`$ is concave. When $`|\xi|\ge2|t|`$ it is at most $`C(1+|\xi|)^2 e^{-\pi|\xi|/2}`$ by (FT7). Consequently the sum divided by $`\ell`$ has a bound $`C(1+|t_1|+|t_2|)`$ for $`\ell\ge1`$. On compact ranges of $`t_1,t_2`$ the Riemann sums converge uniformly by the exponential tail and continuity. At $`t_1=t_2=0`$ the pointwise inequality in (FT5) is equality. Concentration at zero therefore gives $`\mathfrak f(h)\sim1/(c_0\ell)`$ for this family of physical filters. Numerically $`c_0=0.1612327786\ldots`$. For the numerical spacing $`\ell=1.500869586\ldots`$ computed in the quartic unit example of (UF5), the right side of (FT5) evaluates to $`0.9999374325\ldots`$. The numerical check integrates the boundary vector directly and compares its squared Fourier transform with (FT7). [Spectral-factor regression](verify_two_split_flat_spectral_factors.py).

## The hard joint spectral window

There are absolute $`A,c,C>0`$ such that for all sufficiently large $`b=d\log(2)/2`$ the characteristic function of the joint eigenvalue box $`I(b)\times I(b)`$, with
```math
      I(b)=\left[4+\frac{A^2}{2b^2},\,4+\frac{3A^2}{2b^2}\right],
```
satisfies the two-sided bound (FT1). This filter has no assumed finite propagation.

Write $`J(r)=\sinh^3r\cosh r`$. In the embedded tube, multiply $`e_n`$ by $`C_T^{-1/2}v(r_1)v(r_2)/\sqrt{J(r_1)J(r_2)}`$, with $`v`$ smooth, supported in $`(0,b)`$, and of ordinary squared norm one. This gives a physical unit vector. Normal angular integration and the two axial characters show its coefficient against $`\phi_j`$ has modulus
```math
        \sqrt{C_T}\,|p_{jn} B_v(t_{j1},\xi_n)B_v(t_{j2},\xi_n)|,
 \qquad B_v(t,\xi)=\int v(r)u_{t,\xi}(r)\,dr,\quad \lambda_{ji}=4+t_{ji}^2 .
```
Indeed in either variable the averaged radial equation is
```math
 -u''+\left(\frac{3}{4\sinh^2r}+
             \frac{1/4+\xi^2}{\cosh^2r}\right)u=t^2u,
                    \qquad u(r)\sim r^{3/2}\quad(r\downarrow0).
```
Averaging successively in the two factors gives the product solution, with initial coefficient precisely the physical flat Fourier period. Normal rotations in the stabilizer disappear under angular integration and reversal preserves $`e_n`$. Diagonalizing the commuting factor Laplacians on each finite-dimensional eigenspace of their elliptic sum gives the joint orthonormal basis. [One-place Fermi density and radial equation GPW3–GPW5](geodesic-periods-in-shrinking-tempered-intervals.md).

For $`0\le\xi_n\le1`$ use $`v=b^{-1/2}\chi(r/b)e^{iAr/b}`$ with a fixed smooth normalized cutoff supported in $`(1/4,3/4)`$. Each partial Laplacian on the physical test differs from multiplication by $`4+A^2/b^2`$ by at most $`C(1+A)b^{-2}`$ in norm. With $`A`$ large the sum of the squared masses outside the two individual intervals is less than $`1/2`$. For $`t^2+4\in I(b)`$, the regular solution satisfies $`|u_{t,\xi_n}(r)|\le C(1+r)`$ uniformly in this frequency range. Its data at $`r=1`$ are bounded by integration of the regular equation for $`u/\sqrt J`$ at zero. Variation of constants on $`[1,b]`$ then uses $`|\sin(tx)/t|\le x`$ and the integrable first moment of the potential there. Thus $`|B_v|\le Cb^{3/2}`$, and
```math
          C_T\sum_{j\ {\rm in\ box}} |p_{jn}|^2\ge c b^{-6}
                      \qquad(0\le\xi_n\le1).                            \tag{FT8}
```

For an upper bound **at every transverse frequency**, the regular zero-energy solution $`u_{0,\xi}`$ is positive and strictly increasing by its equation. It and its derivative at one are bounded below by absolute positive constants, by comparison with $`\xi=0`$ (the derivative of the Wronskian of the two solutions has the sign of the difference of the potentials). On $`[1,2]`$ the potential is at least $`c\xi^2`$. Comparison with the hyperbolic cosine solution there and convexity afterwards give $`u_{0,\xi}(r)\ge c e^{c|\xi|}r`$ for $`r\ge4`$, decreasing $`c`$ to cover bounded $`\xi`$. For real $`t`$ before the first zero the ratio $`w_t=u_{t,\xi}/u_{0,\xi}`$ satisfies
$`(u_{0,\xi}^2 w_t')'=-t^2u_{0,\xi}^2w_t`$. Its initial value is one and the initial weighted derivative vanishes. Monotonicity of $`u_{0,\xi}`$ gives $`w_t\ge1-t^2r^2/2`$ for $`tr\le1`$, uniformly in $`\xi`$. Take a nonnegative normalized bump $`v`$ at scale $`b/[10(1+A)]`$ supported where $`r`$ is comparable with that scale and $`tr\le1`$ on the box. Both transforms are then at least $`c b^{3/2}e^{c|\xi_n|}`$. Bessel's inequality gives
```math
            C_T\sum_{j\ {\rm in\ box}}|p_{jn}|^2
                          \le C b^{-6}e^{-c|\xi_n|}\quad(n\ge0).        \tag{FT9}
```
There are $`\asymp1+\ell`$ nonnegative frequencies through one, and $`\sum_{n\ge0}e^{-c|\xi_n|}\ll1+\ell`$. Equations (FT8)–(FT9) applied to the numerator and denominator of (FT4) prove (FT1).

## Each individual translated geodesic

Write $`E_h(y)=\sum_j h_j|P_j(y)|^2`$, $`\overline E_h=\int E_h(y)\,dy/\ell`$ and $`N_h=\sum_jh_j|p_{j0}|^2`$. For every filter in (FT5) and every translate one has
```math
       \tfrac14\overline E_h\le E_h(y)\le 2\overline E_h,\qquad
       \frac{N_h}{E_h(0)}=\frac{N_h}{E_h(\ell/2)}
       \le\left(1+2\sum_{n\ge1}g\!\left(\frac{\pi n}{\sqrt2\ell}\right)^4
         \right)^{-1}.                                                   \tag{FT10}
```
The sharper bound at the native geodesic has leading constant $`1/(2c_0)`$ after multiplication by $`\ell`$. The near-threshold filters following (FT7) attain this constant as $`d,\ell\to\infty`$.

Indeed put $`D_n=\widehat K(\xi_n,-\xi_n)`$. These positive numbers decrease with $`n`$. In (FT7) the logarithmic derivative with respect to $`\xi\ge0`$ is $`[h_0'((t+\xi)/2)-h_0'((t-\xi)/2)]/2\le0`$ by concavity of $`h_0=\log g`$. The spherical mixture preserves monotonicity. Set $`S(x)=D_0+2\sum_{n\ge1}D_n\cos(nx)`$. The diagonal kernel identity (FT6), including its vanishing between distinct cosine modes, gives
```math
 E_h(y)=\frac wV\big[S(0)+S(4\pi y/\ell)\big],\qquad
 \overline E_h=\frac wV[S(0)+D_0],\qquad N_h=\frac{2w}V D_0 .
```
For every $`x`$, $`-S(0)/2\le S(x)\le S(0)`$. In fact summation by parts expresses $`S`$ as the sum of the Dirichlet kernels of orders $`m\ge0`$ with nonnegative weights $`D_m-D_{m+1}`$. By symmetry take $`0\le x\le\pi`$. A negative kernel of order $`m\ge1`$ has $`x\ge 2\pi/(2m+1)`$. Its absolute value divided by $`2m+1`$ is at most $`[(2m+1)\sin(\pi/(2m+1))]^{-1}<1/2`$. This proves (FT10) by the two-place density inequality used for (FT5). The full–to–individual energy ratio is consequently $`O((1+\ell)^{-1})`$ for every translate and every such filter.

The same comparison, now two-sided, holds for **every individual geodesic in the hard joint box**. For the fixed sufficiently large $`A`$ in (FT8), let $`h_{\rm box}`$ be that characteristic function. Uniformly for all large $`d`$ and all transverse parameters $`y`$,
```math
 E_{h_{\rm box}}(y)\asymp\frac wV b^{-6}(1+\ell),\qquad
 \frac{N_{h_{\rm box}}}{E_{h_{\rm box}}(y)}
                  \asymp\frac1{1+\ell}.                                \tag{FT11}
```
A signed spectral minorant controls the correlations between transverse frequencies that disappear upon averaging in (FT4).

Choose a fixed even, real, nonnegative, nonzero smooth $`\psi`$ supported in $`(-1/8,1/8)`$. Its transform is bounded below on $`[-2,2]`$, by integrating the cosine. Write $`v_i=bt_i`$ and set $`B(v)=c[\widehat\psi(v-A)+\widehat\psi(v+A)]^2`$, with fixed $`c>0`$ chosen so that $`B\le1`$ on the real axis. The even entire function being squared is real on the real and imaginary axes. Put
```math
 H=B(v_1)B(v_2),\qquad
 H_{\rm err}=H\sum_{i=1}^2\frac{4(v_i^2-A^2)^2}{A^4},\qquad
 H-H_{\rm err}\le h_{\rm box}.
```
The inequality holds even at complementary spectral parameters, since $`v_i^2`$ is real and outside the box at least one summand is at least one. Both $`H`$ and $`H_{\rm err}`$ are nonnegative there and on the universal tempered spectrum. Their geometric kernels have support radius at most $`b/4`$ in each factor by wave propagation. The polynomial in $`v_i^2`$ acts by a differential operator and preserves support.

Here is the size of both filters. In the spherical integral for $`\overline E_H`$, use (FT6), set $`v_i=bt_i`$, and write
```math
 F_\ell(t_1,t_2)=\frac1{1+\ell}\sum_{n\ge0}H_{t_1}(\xi_n)H_{t_2}(\xi_n).
```
Formula (FT7) gives $`F_\ell(0,0)\asymp1`$, and $`F_\ell(t_1,t_2)-F_\ell(0,0)\to0`$ as $`(t_1,t_2)\to(0,0)`$, uniformly in $`\ell>0`$. For the latter claim truncate the exponentially decaying sum at a fixed $`\xi_n`$ and use uniform continuity on the remaining compact interval. The number of frequencies in an interval of length one is $`O(1+\ell)`$. The polynomial bound following (FT7), together with the bounded value of $`H_t(0)`$, dominates the integral after scaling. The Plancherel density is proportional to $`b^{-3}v^2(1+v^2/b^2)\,dv`$ in each coordinate. Hence for each fixed $`A`$, uniformly in $`\ell`$,
```math
 \overline E_H\asymp_A\frac wV b^{-6}(1+\ell),\qquad
 \frac{\overline E_{H_{\rm err}}}{\overline E_H}
 =\frac{8\int_0^\infty v^2 B(v)(v^2-A^2)^2\,dv}
        {A^4\int_0^\infty v^2 B(v)\,dv}+o_{b\to\infty}(1).
```
The displayed quotient of integrals is $`O(A^{-2})`$ for $`A\to\infty`$. Indeed the denominator integral before the $`A^4`$ factor is of order $`A^2`$ by restricting to a fixed interval about $`A`$, and rapid decay away from $`v=A`$ bounds the numerator integral by $`O(A^4)`$. Choose $`A`$ large enough and then $`b`$ large enough that $`\overline E_{H_{\rm err}}\le\overline E_H/16`$. Now (FT10) gives $`E_{h_{\rm box}}(y)\ge E_H(y)-E_{H_{\rm err}}(y)\ge\overline E_H/8`$ at every translate. For the upper bound, a fixed large constant times $`\widehat\psi(v_1/A)^2\widehat\psi(v_2/A)^2`$ majorizes the box on the full physical spectrum. Its support still meets the distance condition, and the same change of variables bounds its mean by $`O_A((w/V)b^{-6}(1+\ell))`$. Apply (FT10) to this majorant. Finally (FT8)–(FT9) at $`n=0`$ give $`N_{h_{\rm box}}\asymp(w/V)b^{-6}`$, proving (FT11). The estimate concerns squared periods summed over a full joint interval. A lower bound for the inverse theta period of a specified vector still needs information on its spectral coefficients.
