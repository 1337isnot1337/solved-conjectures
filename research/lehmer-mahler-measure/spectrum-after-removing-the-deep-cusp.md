# The spectrum after removing the deep shifted cusp

The subsequent [global multiplication bound](global-upper-bound-for-the-genus-multiplication-norm.md) uses all rational cusps and the entire complementary region. In the even-degree finite-split source it gives $`\|A\|\le25^{-d}`$ for sufficiently large degree at fixed Mahler ceiling.

In the even-degree finite-split Salem construction, the part of the shifted cusp above product height $`4^{-d}\sqrt D`$ contributes at most $`(0.049086+o(1))^d`$ to the trace of the normalized genus multiplication Gram operator. Its full target scale is $`16^{-d}e^{-o(d)}`$. The estimate includes every horizontal frequency, every height shape, and all binary input directions together. It also gives a constraint on the original toric trace pairing.

## A uniform height estimate for the quaternion mean

Use the signed finite fiber, fractional ideal $`I`$, and adapted compact line fixer $`K`$ of the [shifted cusp calculation](finite-cusp-frequencies-with-varying-field.md). Write $`d=[F:\mathbb Q]`$, $`D=|D_F|`$, $`Y=\prod_j y_j`$, and $`\Omega=(Y/D)^{1/d}`$. In modulus the classical auxiliary factor $`\Theta`$ is the proper-genus probability mean in (8), up to a common unit phase. Each summand is a theta series of a lattice in real dimension $`4d`$. Its weighted Euclidean norm has minimum nonzero length at least $`m=2\sqrt{d\Omega}`$.

For $`R\ge m`$, balls of radius $`m/2`$ centered at the lattice points of norm at most $`R`$ have disjoint interiors. The count of nonzero points is at most $`(1+2R/m)^{4d}\le(3R/m)^{4d}`$. Below $`m`$ this count vanishes. Each nonconstant Fourier term has modulus at most its Gaussian weight. Integrating the counting bound against $`4\pi R e^{-2\pi R^2}\,dR`$ and extending this last integral down to zero gives, for every horizontal coordinate,
```math
 |\Theta|\le 1+B_d(D/Y)^2,\qquad
 B_d=\left(\frac32\right)^{4d}\frac{\Gamma(2d+1)}{(2\pi d)^{2d}}.       \tag{1}
```
The same bound holds after taking the genus probability mean. It uses no restriction on the shape of $`y`$.

## The trace on the whole height range

Let $`T_{\rm m}`$ be the original multiplication map in its unitarily equivalent shifted realization, $`h`$ the binary class number in the packet, and $`L`$ the primitive relative-unit logarithm. In a classical frame its value is $`D^{-1}\Theta b`$ for the actual shifted binary form $`b`$. For $`Y_0>1`$ let $`U`$ denote the image of the entire cusp region $`Y\ge Y_0`$ in this identity finite chart. Let $`R_U`$ restrict in the original probability metric. Put
```math
 A=hL\,T_{\rm m}^*T_{\rm m},\qquad
 A_U=hL\,(R_U T_{\rm m})^*(R_U T_{\rm m}).
```
Write $`\kappa=\mathrm{vol}(K)`$ and $`u_F=[O_F^{\times,+}:O_F^{\times2}]`$. Then
```math
 \mathrm{tr}(A_U)\le
 \frac{2\kappa u_F}{L}\frac{\zeta_F(2)^3}{\zeta_F(4)}(16\pi)^{-d}
 \left[D^{-1}+B_d D/Y_0^2\right]^2.                               \tag{2}
```

To verify (2), sum the squared norms over an orthonormal basis of the binary input. Apply (1) outside the resulting sum of binary squared moduli. At each height horizontal Parseval gives the squared Euclidean row norm at each binary frequency. The [binary coefficient bound](aligned-genus-displacement-and-binary-cusp-support.md) gives
```math
 \|a_\xi\|^2\le\frac4{hL^2D}\,\tau_F(\mathfrak n_\xi)^2,\qquad
 \mathfrak n_\xi=(\xi)\mathfrak D_F.
```
Here $`\tau_F`$ counts integral ideal divisors. The upper translations are $`O_F`$. The diagonal integral units preserve the binary line and the quaternion line, and commute with the finite diagonal shift. Thus their full square action occurs at the adapted level. The absolute row norms are constant on unit-square orbits. Nonparabolic translates of $`Y>1`$ are disjoint since $`Y(\gamma z)\le 1/Y(z)`$. The probability factor after horizontal integration is $`\kappa\sqrt D/(2V_{\rm src})`$, with $`V_{\rm src}=D^{3/2}\zeta_F(2)/\pi^d`$. The weight-three invariant square gives the remaining measure $`\prod_j y_j\,dy_j`$. [Unit action and probability normalization](all-binary-genus-covariance.md#8-the-literal-line-level-and-the-exact-cusp-measure).

For one orbit representative unfold the unit-square sum over all height shapes. Extending its remaining positive integral to every height gives
```math
 \prod_j\int_0^\infty y_j e^{-4\pi|\sigma_j(\xi)|y_j}\,dy_j
   =(4\pi)^{-2d}\frac{D^2}{N(\mathfrak n_\xi)^2}.
```
Each integral ideal occurs for at most $`u_F`$ orbits in the specified sign cone. The divisor-square sum over all integral ideals is $`\zeta_F(2)^4/\zeta_F(4)`$. Combining these factors with the actual product scale $`D^{-2}`$ gives (2). Taking the trace before bounding the row norms avoids any factor equal to the dimension of the input.

For a hypothetical near-one family take $`Y_0=4^{-d}\sqrt D`$. This exceeds one eventually by $`D\ge58.6^d e^{-70}`$. The sparse Euler estimate gives $`\zeta_F(2)=e^{o(d)}`$, $`u_F\le2^{d-1}`$, $`\kappa\le1`$, and the height bound gives $`L^{-1}=e^{o(d)}`$. Stirling's formula gives $`B_d^{1/d}\to81/(16\pi^2e^2)`$. Consequently
```math
 \mathrm{tr}(A_U)\le(\beta+o(1))^d,\qquad
 \beta=\frac{6561}{8\pi^5e^4}=0.04908545\ldots \lt\frac1{16}.          \tag{3}
```
Here $`D^{-1/d}\le 1/58.6+o(1)`$ is smaller than the root limit $`81/(\pi^2e^2)`$ of $`16^d B_d`$. [Sparse Euler estimate](all-binary-genus-covariance.md#11-the-exact-window-contribution-and-its-size). [Voutier's height bound](https://arxiv.org/pdf/1211.3110#page=3).

## Consequences for the full spectrum and the original period

Put $`A_{\rm out}=A-A_U`$, the positive Gram operator from restricting to the complement of $`U`$. Write eigenvalues in decreasing order with zeros appended. The min-max principle and additivity of trace give the exact identity
```math
 \sum_i |\lambda_i(A)-\lambda_i(A_{\rm out})|=\mathrm{tr}(A_U).       \tag{4}
```
Thus discarding this full part of the cusp changes any ordered eigenvalue sum, including the leading eigenvalue and every tail sum, by at most (3). The Salem target $`\lambda_1(A)\ge 16^{-d}e^{-o(d)}`$ is equivalent at exponential scale to the same bound on $`\lambda_1(A_{\rm out})`$.

For the [original toric operator](fourier-tail-of-the-full-toric-operator.md), transport both sides of $`P=\mathrm{tr}(W^*S)>0`$ by the common output isometry and use the ambient probability $`L^2`$ space. Here $`S=D T_{\rm m}`$ up to the input unitary. Multiplication by $`1_U`$ is an orthogonal projection in this ambient space. Hilbert–Schmidt Cauchy–Schwarz gives
```math
 |\mathrm{tr}(W^*1_U S)|
 \le D\,\|W\|_{\rm HS}\sqrt{\mathrm{tr}(A_U)/(hL)}.                  \tag{5}
```
At the proposed sufficient trace-norm budget $`\|W\|_1\le B_*e^{o(d)}`$, where $`B_*=4^d\sqrt{hL}\,P/D`$, (3) and (5) show that the relative contribution of this cusp to the original pairing is at most $`(4\sqrt\beta+o(1))^d`$, with $`4\sqrt\beta<0.887`$. Even the weaker Hilbert–Schmidt budget suffices for this conclusion. Conversely, if the cusp accounts for a fixed positive fraction in absolute value, (5) forces $`\|W\|_{\rm HS}/B_*`$ to grow at least as $`(1/(4\sqrt\beta)+o(1))^d`$.

The estimate controls the spatial contribution to the multiplication Gram operator and the indicated part of the pairing. A degree-uniform singular-value tail for the original $`W`$, and the required lower bound on the complement for $`T_{\rm m}`$, remain open.


## A test of the remaining mass by the size of the invariant genus value

Write $`\mathcal B:x\mapsto b_x`$ for the shifted binary operator in its invariant weight-one metric and put $`m=hL\|\mathcal B\|^2`$. The inversion-orbit orthogonality of the binary characters bounds its squared operator norm by twice the largest squared column norm. The shifted binary-column bound is uniform on the hypothetical near-one family. Hence
```math
 m\le 2^{1-d}D^{-1+o(1)} .
```
[Orthogonality and its multiplicity in AC3](all-binary-genus-covariance.md#2-inversion-multiplicity-controls-the-whole-binary-map). [Column bound and invariance under the shift](hilbert-geodesic-cylinder-and-fourier-norm.md#the-size-of-this-particular-lower-estimate).

Let $`E`$ denote the **invariant** modulus of the shifted weight-two genus section, so the modulus of the invariant product is $`D^{-1} E\,|b_x|`$. Take $`H=D^{6/5}`$, and restrict $`A`$ further to
```math
 V=U^c\cap\{E>H\}.
```
On $`U^c\cap\{E\le H\}`$ the positive Gram operator has norm at most $`mH^2/D^2`$. Its degree-root limsup is at most $`(2\cdot58.6^{3/5})^{-1}<0.04348`$. Together with (3), this proves
```math
 0\preceq A-A_V,\qquad \|A-A_V\|\le(\beta+o(1))^d .                 \tag{6}
```
Every ordered eigenvalue changes by at most this error. The new bounded-amplitude estimate uses operator norm. The trace bound (3) holds on $`U`$ itself. The threshold exponent $`6/5`$ can be replaced by any fixed exponent below $`(3-\log(8)/\log(58.6))/2`$ while keeping a strict margin below $`1/16`$ for the bounded-amplitude part.

For $`t\ge H`$ form the binary Gram operator on the superlevel set
```math
 C(t)=\mathcal B^*1_{U^c\cap\{E>t\}}\mathcal B .
```
Its operator norm is the greatest binary squared mass on that set for a single unit input. Layer-cake integration in each input quadratic form gives the full remaining positive operator:
```math
 A_V=\frac{hL}{D^2}\left[H^2 C(H)+2\int_H^\infty t C(t)\,dt\right]. \tag{7}
```
Indeed $`s^2 1_{s>H}=H^2 1_{s>H}+\int_H^\infty2t1_{s>t}\,dt`$. The multiplication image is square-integrable, so the positive integrals converge. Taking the quadratic form on one vector throughout retains its correlations between levels.

At any one threshold, $`A_V\succeq (hL/D^2)t^2 C(t)`$. Thus one superlevel set carrying $`(hL/D^2)t^2\|C(t)\|\ge 16^{-d}e^{-o(d)}`$ suffices for the lower target. In the opposite direction, suppose along a family one can establish for all $`t\ge H`$, with a fixed $`c<1/16`$,
```math
 \frac{hL}{D^2}t^2\|C(t)\|
 \le\frac{c^d e^{o(d)}}{(1+\log(t/H))^2},                          \tag{8}
```
where the subexponential factor is uniform in $`t`$. Then (7) gives $`\|A_V\|\le3c^d e^{o(d)}`$, since $`\int_0^\infty (1+s)^{-2}ds=1`$. By (6) this would put the **global** multiplication norm below the sufficient scale on that family. Neither superlevel bound has been established. Proving (8) conditional on a hypothetical family would answer a question about the estimator. A counterexample to Lehmer requires an actual sequence with Mahler measure tending to one.


## Positive mass at a second cusp and an upper bound for its entire high region

There are points of $`V`$ with arbitrarily large $`E`$. At the rational cusp zero use $`w:z'\mapsto-1/z'`$, write $`Y'=\prod_j y'_j`$, and keep the same adapted $`\Gamma_0(\mathfrak n)`$ level. Its translation ideal in this chart is $`\mathfrak n`$ with trivial unipotent character. This cusp for $`Y'>1`$ is disjoint from $`U`$. Indeed for $`\gamma\in\Gamma_0(\mathfrak n)`$ the lower-left entry of $`\gamma w`$ is its old lower-right entry, a nonzero integer of $`F`$. Vanishing would force the old lower-left entry to be a unit in the proper ideal $`\mathfrak n`$. The product height of $`\gamma w z'`$ is therefore at most $`1/Y'`$.

For the invariant auxiliary modulus, Poisson summation gives the exact formula
```math
 E(wz')=E(z'/16).
```
In the shifted lattice calculation the polar trace dual of $`I M_i`$ is $`I M_i`$, where $`2M_i`$ is in the proper genus of $`2O_B`$. This follows locally from the perfect reduced-trace pairing on the finite-split maximal order and $`(r)I^2=\mathfrak D_F^{-1}`$. The real sign changes identifying this dual with the Euclidean polar dual preserve the norm in each embedding. The dual of $`2I M_i`$ is therefore represented by $`I M_i/2`$. The polar covolume of $`2I M_i`$ is $`2^{4d}`$. Its weight-two slash by $`w`$ has coefficient $`16^{-d}`$ multiplying the original theta function at $`z'/16`$, up to the common real frame phase. The invariant factor $`Y'`$ gives exactly the identity above after the proper-genus mean. Equivalently the finite relative split Weil transform sends $`1_{2O_B}`$ to $`|2|_v^4 1_{O_B/2}`$, the action of $`m(4)`$ on the same seed. [Split Weil normalization](split-quaternion-rankin-section.md).

In particular (8) of the [shifted cusp calculation](finite-cusp-frequencies-with-varying-field.md) gives $`E(wz')\ge Y'/(2\cdot16^d)`$ as soon as $`Y'\ge16^dD`$, at every horizontal point. This proves that each $`C(t)`$ is positive definite modulo $`\ker\mathcal B`$. Indeed the superlevel set contains an open part of this second cusp and a nonzero binary form cannot vanish on an open subset of the connected classical component. Strong approximation identifies this component with the scalar quotient at the given level. This gives strict positivity for each field and threshold.

One can bound the size of this positive mass independently of the Fourier coefficients at cusp zero. Define $`U_0`$ there by $`Y'\ge16^dD^{3/5}`$. Its full contribution satisfies
```math
 \|A_{U_0}\|\le
 2m\left(\frac{N\mathfrak n}{16^d}\right)^2(\pi^2e^2)^{-d}
       +2m B_d^2D^{4/5}.                                          \tag{9}
```
To see this, at cusp zero let $`I_x(y')`$ be the horizontal mean of the squared *classical* binary form for a fixed unit input $`x`$. Each frequency lies in $`(\mathfrak D_F\mathfrak n)^{-1}`$ in the prescribed sign cone. Write $`s=(Y'/(D\,N\mathfrak n))^{1/d}`$. The arithmetic–geometric mean and Parseval give
```math
 I_x(y')\le e^{-2\pi d s} I_x(y'/2).
```
The remaining weight-one height measure is $`\prod_j dy'_j/y'_j`$; scaling every height by one half preserves it and commutes with the unit-square action. The scaled product height on $`U_0`$ is still above one, so the integral of the scaled binary square, with the original horizontal covolume and probability factor, is at most its global norm squared.

By (1) and Poisson, $`E(wz')\le Y'/16^d+B_d D^2 16^d/Y'`$. For the square of the first term use the Parseval estimate and $`s^2 e^{-2\pi s}\le1/(\pi^2e^2)`$. For the square of the second term use the lower cutoff on $`Y'`$ and the global binary norm. The inequality $`(a+b)^2\le2a^2+2b^2`$ gives (9) with the normalized $`m`$. The [actual finite level](projected-cusp-coefficients-and-petersson-diagonal.md#1-the-actual-scalar-level-and-its-unit-character) has $`N\mathfrak n=16^d e^{o(d)}`$ because its extra ramified factor is bounded by the square of the relative discriminant norm, which is $`e^{o(d)}`$. The degree-root limsups of the two terms in (9) are at most
```math
 \frac{1}{2\cdot58.6\,\pi^2 e^2},\qquad
 \frac1{2\cdot58.6^{1/5}}\left(\frac{81}{16\pi^2e^2}\right)^2 ,
```
respectively. Both are below $`0.002`$. Thus one may also delete $`U_0`$ from $`V`$ in (6) with the same exponential error base $`\beta`$. This identifies actual positive mass outside the first cusp, quantifies why the entire high region of the second cusp is insufficient, and leaves a test on the rest of the quotient.
