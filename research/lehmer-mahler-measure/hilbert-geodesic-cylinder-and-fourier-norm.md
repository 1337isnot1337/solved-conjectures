# An arithmetic cylinder and a scalar spectral bound for the Salem period

Use the even-$`d`$ Salem source and the Petersson probability norm of
[TP9](norm-one-toric-lower-bound.md). Put $`D=D_F`$,
$`R=N_{F/\mathbb Q}\mathfrak d_{E/F}`$, $`L=\log\beta`$ for the
primitive positive norm-one unit, and $`h=|C_E|`$. The circle of
[one-branch positivity](positive-period-on-one-archimedean-branch.md)
has period $`T=mL`$ and period integral $`P_U>0`$.
Use the unshifted weight spaces at the points $`\iota(t_s)M_s`$
of TP9, where $`t_s`$ has primary eigenvalues $`e^s,e^{-s}`$
and identity components elsewhere. In this note write $`M^\circ`$
for TP9's fixed matrix $`M_s`$ to distinguish it from this parameter.
The mixed weights have absolute values one for the binary forms and
three for their products with the weight-two genus form.
The source group here is the restriction of scalars of
$`\mathrm{SL}_2/F`$, with symmetric space $`\mathbb H^d`$.

## The other real places exclude all nonunit returns

Use the basis $`1,\theta`$ of $`E/F`$, with
$`\theta=\beta-\beta^{-1}`$ and $`\tau=\theta^2`$.
Choose a compact open $`K`$ fixing the finite data, contained in the
stabilizer of $`\widehat O_E`$ in this basis, and set
$`U=T^1(\mathbb A_{F,f})\cap K`$, where $`T^1`$ is the norm-one
torus. Write $`\Gamma_K=\mathrm{SL}_2(F)\cap K`$ under the finite
diagonal embedding. At the primary place use the cylinder of
perpendicular radius $`R_0`$ about the split axis. At every other
place take a disk of radius $`r_\sigma`$ about the torus-fixed point
$`M^\circ_\sigma i`$. If
```math
 R e^{2R_0}\prod_{\sigma\ne0}\sinh^2(r_\sigma)\lt1,                 \tag{1}
```
then every $`\gamma\in\Gamma_K`$ taking a point in this product back
to the product acts on $`E`$ by multiplication by a norm-one unit.

Indeed every $`F`$-linear endomorphism has a unique expression
$`\gamma x=p x+q\bar x`$. At a finite place take an integral basis
$`1,\eta`$ of the maximal quadratic algebra. Such a basis exists
over a DVR also in the split case, since $`1`$ is primitive. Then
```math
 q=\frac{\gamma(\eta)-\eta\gamma(1)}{\bar\eta-\eta}
       \ \in\ \mathfrak D_{E/F}^{-1}O_{E,v}.
```
The denominator generates the local relative different and the numerator
is integral. Thus $`q\ne0`$ implies $`|N_{E/\mathbb Q}q|\ge1/R`$
by the norm of the integral ideal $`(q)\mathfrak D_{E/F}`$.

At a definite place use the Euclidean frame at $`M^\circ_\sigma i`$.
In this frame $`\gamma`$ acts as $`z\mapsto p_\sigma z+q_\sigma\bar z`$
up to the choice of complex coordinate. Its determinant is one and
its two singular values are $`|p_\sigma|\pm|q_\sigma|`$. If it
moves the center a distance $`\ell`$, these are $`e^{\pm\ell/2}`$.
A return gives $`\ell\le 2r_\sigma`$, whence
$`|q_\sigma|\le\sinh r_\sigma`$. At the split place take the
footpoints on the axis at parameters $`s,s'`$ of the two points.
In the orthonormal eigenbasis, $`t_{-s'}\gamma t_s`$ moves the
origin by at most $`2R_0`$, so its operator norm is at most $`e^{R_0}`$.
Its off-diagonal entries are the two real images of $`q`$ multiplied
by $`e^{\pm(s+s')}`$ in opposite order. Their product bounds
$`|q_+q_-|\le e^{2R_0}`$. Multiplication over all places contradicts
(1) for nonzero $`q`$. Finally $`q=0`$ gives $`N_{E/F}(p)=1`$,
and preservation of the maximal lattice in both directions makes
$`p`$ a unit.

The integral norm-one group is $`\{\pm\beta^n:n\in\mathbb Z\}`$.
On the portion with footpoint $`0\le s<T`$ the multiplicity is at
most
```math
 w_K=[\,\Gamma_K\cap T^1(F):\langle\beta^m\rangle\,]\le2 .
```
The positive units in the intersection are exactly
$`\langle\beta^m\rangle`$. Each sign coset can contribute at most
one lift with footpoint in a half-open period, including the central
sign in the adelic count. At bounded Salem measure
$`\log R=o(d)`$ by [RC3](relative-lvalue-damping.md).
In particular one may take all $`r_\sigma=r<\mathop{\mathrm{arsinh}}(1)`$
fixed and $`R_0=c d`$ for any fixed $`0<c<-\log\sinh r`$ at large degree.

## The cylinder gives a diagonal Fourier estimate

Put $`a=\tfrac12\arctan(\sinh R_0)`$ and take a common transverse
radius $`r`$ satisfying (1). Write $`\rho=\tanh(r/2)`$ and
```math
 A_1=-4\pi\log(1-\rho^2),\qquad
 A_3=4\pi(\rho^2-\rho^4/2),\qquad
 C_k=\frac{4\,\mathrm{vol}(K)\,T\, A_k^{d-1}}{w_K V_F},\qquad
 V_F=\frac{D^{3/2}\zeta_F(2)}{\pi^d}.
```
Take a mixed holomorphic or antiholomorphic form $`G`$ of absolute
weight $`k\in\{1,3\}`$ with the specified level and signs. Let
$`g(s)`$ denote its unitary value on the real axis with all transverse
points fixed. Analytically continue that real-parameter value in
$`s`$. With $`\mathop{\mathrm{av}}_s=T^{-1}\int_0^T`$, one has
```math
 \|G\|_{\rm prob}^2\ \ge
 C_k\int_{-a}^{a}\cos^{k-2}(2y)\mathop{\mathrm{av}}_s
           |g(s+iy)|^2\,dy.                                       \tag{2}
```
For the transverse integrations, center each disk at zero in a
holomorphic disk chart normalized to unit fiber norm at its center.
Squared unitary norm times area is $`4(1-|w|^2)^{k-2}|f(w)|^2d^2w`$.
Angular integration of the Taylor series bounds its mean below by
the constant term squared. Integrating the radial weight gives
exactly $`A_k`$, also for the conjugate type. Apply this one disk
at a time.

In a primary eigenframe the coordinate is $`z=i e^{2(s+iy)}`$.
The signed perpendicular distance has absolute value
$`\mathop{\mathrm{arsinh}}|\tan(2y)|`$, and the area element is
$`4\,ds\,dy/\cos^2(2y)`$. On the real axis the unitary
trivialization multiplies the holomorphic scalar by $`e^{ks}`$.
Continuation supplies $`e^{k(s+iy)}`$, whereas its physical
squared norm off the axis uses $`(\Im z)^k`$. Their ratio for
squared norms is $`\cos^k(2y)`$. Conjugation or reversing the
primary eigenframe reflects $`y`$ and leaves the integrated
inequality unchanged. The finite patch contributes $`\mathrm{vol}(K)`$,
the right rotation fibers have mass one, and (1) bounds the covering
multiplicity by $`w_K`$. Dividing by the physical quotient volume
[PN2](direct-probability-norm-budget.md) proves (2).

In particular if $`g(s+T)=e^{i\phi}g(s)`$ and $`g_n`$ are its
coefficients at $`\xi_n=(2\pi n+\phi)/T`$, the integral in (2) is
```math
 \sum_{n\in\mathbb Z}|g_n|^2
 \int_{-a}^a\cos^{k-2}(2y)e^{-2\xi_n y}\,dy .
```
Parseval at height $`y`$ and positivity justify the identity.
The spectral weights in this one-variable formula depend only on
the strip and frequency. All transverse and level factors remain
visible in $`C_k`$.

## A bound for the one nonzero singular value

Choose a binary character direction $`x=e_\nu`$ of norm one, put
$`b=b_x`$ in the same analytic trivialization, and choose
$`a<a'<\pi/4`$. Impose the [complex jet conditions](spectral-tail-on-the-localized-torus.md)
through the zeros of $`b`$ up to height $`a'`$ on the output space.
It still contains $`Sx=b\mathcal E`$. In the primary coordinate the
compensating character is $`e^{i\omega s}`$, $`|\omega|=2|r_{\rm freq}|`$.
For every member $`G`$ of this projected space the quotient
$`g(z)e^{i\omega z}/b(z)`$ is analytic and $`T`$-periodic on the
closed smaller strip. Its circle mean $`P_G`$ is independent of height.
Cauchy–Schwarz at each height gives
```math
 \mathop{\mathrm{av}}_s |g(s+iy)|^2
 \ \ge\ |P_G|^2 e^{2\omega y}
       \left(\mathop{\mathrm{av}}_s |b(s+iy)|^{-2}\right)^{-1}.
```
At a height containing a zero the right side is defined as zero.
There are finitely many such heights, and at the others the reciprocal
mean is finite and positive. Set
```math
 \mathcal D_x=\int_{-a}^{a}\cos(2y)e^{2\omega y}
       \left(\mathop{\mathrm{av}}_s |b(s+iy)|^{-2}\right)^{-1}dy .
```
Since $`b`$ is nonzero on some open part of the branch,
$`\mathcal D_x>0`$. Write $`R_{x,a}`$ for the Riesz vector of
$`G\mapsto P_G`$ on the projected space. Equations (2) and TP9 give
```math
 \|R_{x,a}\|^2\le (C_3\mathcal D_x)^{-1},\qquad
 hL\|T_{\rm m}\|^2\ge
 \mathcal L_x:=hL D^{-2} P_U^2 C_3\mathcal D_x .                 \tag{3}
```
Indeed $`P_{Sx}=P_U`$ and $`\|T_{\rm m}\|=D^{-1}\|S\|`$.
The modified rank-one dual has exactly this Riesz norm as its only
nonzero singular value. Formula (3) uses only binary data on the
circle, its finite level, and the arithmetic volume.

## The size of this particular lower estimate

The harmonic mean at each height is at most
$`\mathop{\mathrm{av}}_s|b(s+iy)|^2`$. Also $`A_3\le A_1`$ and
$`\cos(2y)\le 1/\cos(2y)`$. Thus the weight-one case of (2),
at the very same level and cylinder, implies
```math
 C_3\mathcal D_x\le e^{2|\omega|a}\|b_x\|_{\rm prob}^2.           \tag{4}
```
This statement applies for every radius allowed in (1).
At bounded Salem measure the adjacent frequency satisfies
$`|\omega|=o(d)`$ by the primitive-unit estimate in
[TP2–4](norm-one-toric-lower-bound.md). Combining [AC3](all-binary-genus-covariance.md)
with [UL6](uniform-hilbert-packet-damping.md) gives uniformly
$`hL\|b_x\|^2\le 2^{-d}D^{-1+o(1)}`$. Here $`D_E\ge D^2`$,
the dyadic prime count is $`o(d)`$, and the sparse Euler product
is subexponential at each fixed positive distance from one.
Taking that distance to zero after the degree limsup gives the
displayed exponent since $`\log D\gg d`$. Translation and the
determinant-unit identification of the two fibers preserve this norm.
Consequently
```math
 \mathcal L_x\le 2^{-d}D^{-3+o(1)}P_U^2.                         \tag{5}
```
[PU11](upper-bound-on-the-localized-genus-period.md) gives
$`P_U\le D^{o(1)}`$ uniformly on this family, including all
contributing finite characters. Thus the degree-normalized limsup
of $`\mathcal L_x^{1/d}`$ is at most $`1/(2\cdot 58.6^3)`$, strictly
below the required $`1/16`$. This rules out obtaining the required
size from (3) even with the exact period. The actual leading eigenvalue
still depends on the global projected Petersson norm.

## A fixed sequence space and an exponential frequency tail

One can keep the phases in (2). On the projected output space let
$`g_n`$ be the coefficients above. Put
```math
 I_n=\int_{-a}^a\cos(2y)e^{-2\xi_n y}\,dy,\qquad
 JG=(\sqrt{C_3 I_n}\,g_n)_{n\in\mathbb Z}.
```
Equation (2) gives a contraction from the actual Petersson space to
the same Hilbert space $`\ell^2(\mathbb Z)`$ in every degree.
Choose any height $`|y_0|<a`$ avoiding binary zeros. Define
```math
 H(s)=e^{i\omega(s+iy_0)}/b(s+iy_0),\qquad
 c_n=\mathop{\mathrm{av}}_s e^{i\xi_n s}H(s),\qquad
 v_n=\frac{e^{-\xi_n y_0}\overline{c_n}}{\sqrt{C_3 I_n}} .
```
The opposing boundary phases give
$`\sum_n|c_n|^2=\mathop{\mathrm{av}}_s|H|^2`$. Pairing the two
Fourier expansions on this safe contour gives $`P_G=\langle JG,v\rangle`$
with inner products linear in the first slot. In particular
```math
 R_{x,a}=J^*v,\qquad A=JJ^*,\qquad 0\preceq A\preceq I,\qquad
 \|R_{x,a}\|^2=\langle Av,v\rangle.                              \tag{6}
```
The scalar on the left is the positive eigenvalue of the replacement
dual squared. The matrix on the right retains the projected
Petersson inner products of the Fourier coefficient functionals.

Let $`P_B`$ on this sequence space keep $`|\xi_n|\le B`$, and
fix $`|y_0|<a_1<a`$. For either sign of $`\xi_n`$, integrate
$`I_n`$ on the opposite-sign interval of length $`a-a_1`$
next to the strip boundary. This gives
$`I_n\ge (a-a_1)\cos(2a)\exp(2a_1|\xi_n|)`$. Consequently
```math
 \left|\|R_{x,a}\|-
    \sqrt{\langle (P_B A P_B)v,v\rangle}\right|
 \ \le\ \|(1-P_B)v\|
 \ \le
 \sqrt{\frac{\mathop{\mathrm{av}}_s|H|^2}
             {C_3(a-a_1)\cos(2a)}}\, e^{-(a_1-|y_0|)B}.           \tag{7}
```
The first inequality follows from contractivity of $`J^*`$ and the
triangle inequality. The second follows by summing $`|v_n|^2`$.
In particular $`v\in\ell^2`$, as used in (6). The retained block
has at most $`1+\lfloor TB/\pi\rfloor`$ indices. For any fixed
$`a<\pi/4`$ one may choose a safe $`|y_0|<a/4`$ and $`a_1=a/2`$.
The exponential rate in (7) is then at least $`a/4`$ in every degree.
The prefactor, the period $`T`$, and the low-frequency Petersson
matrix are arithmetic quantities. For the genus estimate the absolute
error must be compared with $`4^d\sqrt{hL}\,P_U/D`$.

An independent reader checked the lattice return calculation, both
weight constants, the Haar and central sign factors, and the positive
operator and frequency estimates (6)–(7).
