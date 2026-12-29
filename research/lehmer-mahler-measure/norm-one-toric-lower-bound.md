# A quantitative norm-one toric coefficient and the actual product dual

This note continues the [literal holomorphic toric calculation](holomorphic-toric-genus-coefficient.md)
for the even-degree quaternion source split at every finite place.
Along a hypothetical Salem sequence tending to one, it proves a
quantitative positive coefficient on the specified compact unit/sign
fiber of the norm-one torus. It also constructs a bounded toric
functional on the actual binary-times-genus image, without dividing
by binary theta values. Quantitative estimates for the binary-weighted
correlation and the norm of that functional remain open; no
genus-product lower bound or Salem gap is claimed.

Write

```math
[F:\mathbb Q]=d,\qquad [E:\mathbb Q]=2d,\qquad
D=D_F,\qquad R_E=N_F(\mathfrak d_{E/F}),\qquad D_E=D^2R_E,
\qquad L=\log\beta,\qquad h=|C_E|.
```

Here $`d\ge2`$ is even, and the actual quaternion algebra is totally
definite and split at all finite places. Put

```math
A=T(F)\backslash T(\mathbb A_F),\qquad
G=E^\times\mathbb A_F^\times\backslash\mathbb A_E^\times,
\qquad j:A\longrightarrow G.
```

Measures denoted probability have total mass one. The Tate-induced
measure on $`G`$ in the preceding toric calculation instead has total
mass $`2L_F(1,\eta_{E/F})`$. Retain the
[actual compact-fiber reduction](all-binary-compact-fiber.md):
$`k=\mathop{\mathrm{diag}}(u,1)`$, with finite $`u_v\in O_v^\times`$
and real $`u_\sigma\in\{1,-1\}`$. These signs are specified by the
source; none is chosen to improve a norm.

## 1. The exact Hecke functions and their growing real shifts

First use the adjacent character $`\lambda=\lambda_1`$ constructed
in HZ6–8. It is trivial on $`\mathbb A_F^\times`$, unramified at
every finite place, has definite angular exponent two, and has
primary frequency $`\pi/L\le r\le3\pi/L`$. Set
$`L_j(s)=L_E(s,\lambda^j)`$ for $`j=1,2`$. Neither character is
a norm character, because its definite angular exponents are nonzero.

The completed functions are

```math
\Lambda_j(s)=D_E^{s/2}
 \Gamma_{\mathbb R}(s+\epsilon_j+ijr)
 \Gamma_{\mathbb R}(s+\epsilon_j-ijr)
 \Gamma_{\mathbb C}(s+j)^{d-1}L_j(s),
\qquad \epsilon_j\equiv j\epsilon\pmod2,
\tag{HL1}
```

where

```math
\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2),\qquad
\Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s)
 =\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1).
```

Thus there are exactly $`2d`$ real gamma factors, with real shifts
in $`\{0,1,2,3\}`$. Only two have a nonzero imaginary shift,
namely $`\pm jr`$. The dual shifts are conjugates. The completed
functions are entire of order at most one and satisfy their
unitary Hecke functional equations. These are the same classical
analytic inputs as the [uniform edge argument](uniform-tempered-edge-lower-bound.md);
here the actual infinity types have been retained. All finite
parameters have modulus one, and the arithmetic conductor in
both completed functions is exactly $`D_E`$.

Fix $`0<\delta\le1/8`$. For $`a\in\{0,1,2,3\}`$ and real $`u`$,

```math
\left|
\frac{\Gamma_{\mathbb R}(1+\delta+a+iu)}
     {\Gamma_{\mathbb R}(-\delta+a+iu)}
\right|
\le C(1+|u|)^{1/2+\delta},
\tag{HL2}
```

with an absolute constant independent of $`\delta`$. On a bounded
$`u`$ interval, the numerator is continuous and has no pole, and
the reciprocal gamma function is entire and bounded on the
relevant compact set. Outside that interval, uniform Stirling
ratios on these fixed real-part intervals give the estimate.

In the functional equation at $`-\delta+it`$, complex conjugation
of the dual numerator makes its imaginary argument $`t+b`$ equal
to that of the denominator for each shift $`a+ib`$. No
$`\exp(C|r|)`$ factor is introduced. Since
$`1+|t+b|\le(1+|t|)(1+|b|)`$, the complete gamma ratio satisfies

```math
\left|\frac{G_j(1+\delta-it,\mathrm{dual})}
                 {G_j(-\delta+it)}\right|
\le C^{2d}(1+|t|)^{2d(1/2+\delta)}
                 (1+2r)^{2(1/2+\delta)}.
\tag{HL3}
```

The last exponent is independent of $`d`$. Charging that growing
shift to all $`2d`$ factors would lose this fact.

Let $`Z_\delta=\zeta_E(1+\delta)`$. The
[sparse-prime Euler estimate LF7](relative-lvalue-damping.md#3-an-euler-product-with-subexponential-growth)
and $`\zeta_E(s)\le\zeta_F(s)^2`$ for real $`s>1`$ imply

```math
\log Z_\delta=o_\delta(d).
\tag{HL4}
```

The boundary estimates are therefore

```math
\begin{aligned}
|L_j(1+\delta+it)|&\le Z_\delta,
\\ |L_j(-\delta+it)|&\le Z_\delta D_E^{1/2+\delta}
 C^{2d}(1+|t|)^{2d(1/2+\delta)}
                 (1+2r)^{2(1/2+\delta)}.
\end{aligned}
\tag{HL5}
```

The same estimates, without the shifted factors, apply to
$`\zeta_E`$ after removing its pole as below.

## 2. Uniform bounds near one and the explicit lower estimate

Apply the subharmonic Poisson inequality on the strip
$`[-\delta,1+\delta]`$. If $`|s-1|\le\delta/2`$, the left
boundary has total harmonic measure

```math
\vartheta=\frac{1+\delta-\mathop{\mathrm{Re}}s}{1+2\delta}
 \le\frac{3\delta}{2}
```

and density

```math
\frac{\sin(\pi\vartheta)}
 {2(1+2\delta)
  \bigl(\cosh(\pi u/(1+2\delta))+\cos(\pi\vartheta)\bigr)}.
```

In this range it is at most $`C_0\vartheta e^{-c_0|u|}`$.
Its integral against $`\log(1+|\mathop{\mathrm{Im}}s+u|)`$
is $`O(\vartheta)`$, uniformly on the disk. The shifted term
in HL5 is constant along that boundary. Consequently

```math
\sup_{|s-1|\le\delta/2}\log|L_j(s)|
\le\log Z_\delta+
 C_1\delta\bigl(\log D_E+d+\log(2+r)\bigr).
\tag{HL6}
```

The constant is independent of the field, degree, frequency,
and finite-class extension of the character. Order-one Hecke
growth justifies the strip limit, for example by damping with
$`\exp(\varepsilon s^2)`$ and then taking $`\varepsilon`$ to zero.
Zeros cause no difficulty for the subharmonic log modulus.

For the zeta function use
$`(s-1)\zeta_E(s)/(s+1)`$. It is holomorphic on the strip;
the rational factor has absolute value at most one on the
right boundary and at most two on the left. Multiplication
back on the disk costs at most three. Thus HL6, with an
absolute additive constant, also bounds
$`(s-1)\zeta_E(s)`$.

Cauchy's formula on radius-$`\delta/4`$ disks about real
$`s\in[1,1+\delta/4]`$ bounds $`L_1'(s)`$ by
$`4/\delta`$ times the HL6 exponential. These disks lie inside
$`|s-1|\le\delta/2`$.

The [adjacent-frequency argument](holomorphic-toric-genus-coefficient.md)
gives $`r\le3\pi Q_d`$, with
$`Q_d=4(\log(2d)/\log\log(2d))^3`$. Hence
$`\log(2+r)=O(\log\log d)=o(d)`$. The discriminant bound already
used in LF,
$`D\ge58.6^d e^{-70}`$, together with $`D_E\ge D^2`$,
gives $`d\le\log D_E`$ eventually. A common bound
$`V\ge\max(1,4/\delta)`$ for $`L_1,L_2,(s-1)\zeta_E`$
and $`L_1'`$ on the stated domains therefore satisfies

```math
V\le D_E^{C_2\delta}\exp(o_\delta(d)).
\tag{HL7}
```

Only the eventual estimate along the hypothetical near-one
sequence is needed.

Since $`\lambda^2`$ is nontrivial, HZ's positive Euler product gives

```math
1\le\zeta_E(1+\alpha)^3
       |L_1(1+\alpha)|^4|L_2(1+\alpha)|
```

for $`\alpha>0`$. For $`0<\alpha\le\delta/4`$, this implies
$`|L_1(1+\alpha)|\ge\alpha^{3/4}V^{-1}`$.
Take $`\alpha=2^{-8}V^{-8}`$. The choice $`V\ge4/\delta`$
ensures $`\alpha\le\delta/4`$, and
$`\alpha V=\tfrac14\alpha^{3/4}V^{-1}`$.
The derivative bound yields

```math
|L_1(1)|\ge\frac34\alpha^{3/4}V^{-1}
          =\frac3{256}V^{-7}.
\tag{HL8}
```

Given fixed $`\varepsilon>0`$, choose $`\delta`$ with
$`7C_2\delta\le\varepsilon`$. HZ fixes the positive sign, so

```math
L_E(1,\lambda_1)\ge
D_E^{-\varepsilon}\exp(-o_\varepsilon(d))>0.
\tag{HL9}
```

This is uniform over the compact-character extensions in HZ.
There is no appeal to a field-independent zero-free region:
the positive $`3`$–$`4`$–$`1`$ product and the derivative
estimate prove HL8 directly. Nontriviality of $`\lambda^2`$
prevents an extra pole. The argument would not give the same
conclusion for a real quadratic character.

Substituting in the exact HZ coefficient, using
$`R_E=\exp(o(d))`$, $`\zeta_F(2)=\exp(o(d))`$,
the adjacent real weight, and the finite corrections $`C_v\ge1`$,
gives, after renaming the arbitrarily small exponent,

```math
P_1\ge D^{-1/2-\varepsilon}
       \left(\frac{\pi}{4}\right)^d
       \exp(-o_\varepsilon(d)).
\tag{HL10}
```

For the probability measure, the fixed-shift version of UL2
applied to $`\eta_{E/F}`$, with arithmetic conductor $`DR_E`$,
gives $`L_F(1,\eta_{E/F})\le D^\varepsilon\exp(o_\varepsilon(d))`$.
This upper estimate needs no zero-free region. Thus

```math
\frac{|P_1|}{2L_F(1,\eta_{E/F})}
\ge D^{-1/2-\varepsilon}
       \left(\frac{\pi}{4}\right)^d
       \exp(-o_\varepsilon(d)).
\tag{HL11}
```

The loss $`D^{-\varepsilon}`$ is not
$`\exp(-o(d))`$ when $`\log D/d`$ is unbounded.
Nor does probability normalization remove the $`D^{-2}`$
scalar in the actual genus-product norm.

## 3. Positivity for the literal local order test

Fix a finite place, write $`q=Nv`$, $`\varpi=\varpi_F`$,
and allow $`E_v`$ to be a quadratic field or the split algebra.
Set

```math
R_m=O_F+\varpi^mO_E,\qquad
I_m(\Lambda)=\int_{R_m\cap E_v^\times}
               \Lambda(x)|x|_E\,d^\times x.
```

Use exactly HZ's multiplicative Haar. Let $`\Lambda`$ be any
unitary character of $`E_v^\times`$ trivial on $`F_v^\times`$,
including a ramified character. Then

```math
I_m(\Lambda)=
\sum_{j=0}^{m-1}q^{-2j}
 \int_{R_{m-j}^\times}\Lambda(u)\,d^\times u
 +q^{-2m}I_0(\Lambda)\ge0.
\tag{TP1}
```

Indeed,

```math
R_m\setminus\varpi^mO_E
 =\coprod_{0\le j\lt m}\varpi^jR_{m-j}^\times.
```

For $`x=a+\varpi^my`$ outside $`\varpi^mO_E`$, the base-field
term $`a`$ has valuation $`j<m`$. Hence
$`\varpi^{-j}x\in O_F^\times+\varpi^{m-j}O_E=R_{m-j}^\times`$.
In the split case both coordinates have valuation $`j`$;
in a ramified field $`v_E(x)=2j`$. Each unit has
$`|u|_E=1`$, and $`\Lambda(\varpi)=1`$, proving the formula.
Each compact-group integral is its positive Haar mass if the
character is trivial there, and zero otherwise.

If $`\Lambda`$ is nontrivial on $`O_E^\times`$, unit integration
on every valuation shell gives $`I_0=0`$. Otherwise

```math
I_0(\Lambda)=\mu_E L_{E_v}(1,\Lambda)>0,
\qquad \mu_E=\mathop{\mathrm{vol}}(O_E^\times,d^\times x).
```

For the split algebra, the two parameters are inverse unit complex
numbers. For an unramified field, $`\Lambda(\varpi_E)=1`$;
for a ramified field it is $`1`$ or $`-1`$. Central and unit
triviality give these assertions, and each Euler factor is positive.
This proves TP1 in every residue characteristic.

The actual HZ order is locally
$`O_F+4O_F\sqrt{\tau}=O_F+\varpi^mO_E`$, with its actual conductor,
and its test has the positive extra scalar $`c_F^{-1}`$.
The argument therefore uses that literal order, not a maximal-order
replacement.

## 4. Quadratic norm twists and the specified real signs

Let $`M_\sigma=\mathop{\mathrm{diag}}(\sqrt{|\tau_\sigma|},1)`$.
For the actual $`k_\sigma=\mathop{\mathrm{diag}}(u_\sigma,1)`$,
use

```math
\Phi_{Mk}(v)=|\det M|\Phi_2(vMk_\sigma),\qquad
\Phi_2(u,v)=-\pi^2(u+iv)^2e^{-\pi(u^2+v^2)}.
```

The Godement section is the actual right translate by $`Mk_\sigma`$.
At the primary split place HZ's calculation gives

```math
Z_{\rm split}(\epsilon,r;u_0)=
\begin{cases}
2\sqrt{\tau}\,u_0\pi r/\cosh(\pi r/2),&\epsilon=0,
\\ 2\sqrt{\tau}\,\pi r/\sinh(\pi r/2),&\epsilon=1.
\end{cases}
\tag{TP2}
```

In eigen-coordinates its polynomial is

```math
\sqrt{\tau}\left[\pi^2xy-\frac{iu_0\pi^2}{2}(x^2-y^2)\right]
                    e^{-\pi(x^2+y^2)/2}.
```

At a definite place the polynomial is
$`\sqrt{|\tau|}\pi^2\bar z^2`$ when $`u_\sigma=1`$,
and $`\sqrt{|\tau|}\pi^2z^2`$ when $`u_\sigma=-1`$,
times the same Gaussian. The required angular exponent is
$`2u_\sigma`$, and the transform remains
$`2\pi\sqrt{|\tau_\sigma|}`$. These formulas retain all phases.

There is an everywhere finite-unramified global unitary character
$`\lambda`$, trivial on $`\mathbb A_F^\times`$, with those
definite angles and

```math
\frac{\pi}{L}\le u_0r\le\frac{3\pi}{L}.
\tag{TP3}
```

To construct it, repeat the compact extension in HZ with
$`\Theta=\sum_{\sigma\ {\rm definite}}u_\sigma
\arg\sigma(\beta)`$ reduced to $`[-\pi,\pi]`$,
$`\epsilon\equiv\sum u_\sigma\equiv d-1\pmod2`$,
and $`r=(2\pi n-\Theta)/L`$ with $`n=u_0`$.
Before Hilbert–90 pullback the definite angles are $`u_\sigma`$.
The character on $`A`$ is trivial on $`\{\pm\beta^n\}`$
and $`K_T`$, so the same compact extension applies.
In this even-degree setting $`\epsilon=1`$.

For every quadratic Hecke character $`\omega`$ of $`F`$, put
$`\Lambda=\lambda(\omega\circ N_{E/F})`$.
It is still unitary and central-trivial. At definite places a
complex norm is positive, so its angular exponents are unchanged.
Only the primary parity can change; $`r`$ does not.
TP2–3 make both possible real transforms positive, and TP1
makes every finite transform nonnegative.

Consequently, with HZ's Tate-induced measure,

```math
P_G(\Lambda;k)=
\int_G E_0(1,\iota(x)Mk)\Lambda(x)\,d^\times x\ge0.
```

For the untwisted character it is strictly positive and equals

```math
P_G(\lambda;k)=
\frac{\pi^{d-1}}{4^d\sqrt D\,\zeta_F(2)}
w_\epsilon(|r|)L_E(1,\lambda)\prod_vC_v,
\qquad C_v\ge1,
\tag{TP4}
```

where $`w_0(t)=\pi t/\cosh(\pi t/2)`$ and
$`w_1(t)=\pi t/\sinh(\pi t/2)`$. The corrections are the exact
unramified order factors of HZ.

Finite $`k`$ fixes $`E_0`$: the
[literal split section](split-quaternion-rankin-section.md)
on a compact matrix is $`q^{-2\max(2v(2)-v(c),0)}`$,
and right multiplication by $`\mathop{\mathrm{diag}}(u,1)`$
with $`u\in O_v^\times`$ preserves $`v(c)`$.
Iwasawa decomposition proves invariance on every group argument.
This assertion is about $`E_0`$, not the binary form.

There is no limiting-sign gap for ramified twists. Their unramified
split Euler parameters are conjugate inverses, their unramified
field parameters are as in TP1, and ramified factors are one.
Thus the finite Euler factors are positive for real $`s>1`$.
The square $`\Lambda^2`$ still has nonzero definite angles
$`\pm4`$. The positive $`3`$–$`4`$–$`1`$ argument, omitting
the finite set where $`\Lambda`$ ramifies, proves
$`L_E(1,\Lambda)>0`$; the omitted factors are nonzero at one.
Every nonzero local integral is a positive multiple of its
local $`L`$-factor. The single-series Hecke unfolding from HZ
then gives nonnegativity; a zero local integral gives zero.
No uniform lower estimate for these ramified twists is needed.

## 5. Norm-one projection through an actually finite quotient

The image $`jA`$ is closed, $`Q=G/jA`$ is compact of exponent
two, and norm induces an embedding

```math
Q\longrightarrow C_F/C_F^2,\qquad
C_F=F^\times\backslash\mathbb A_F^\times.
\tag{TP5}
```

Indeed the Hilbert–90 isomorphism $`H:G\to A`$ in AB has both
composites $`Hj`$ and $`jH`$ equal to squaring. For the norm
kernel, if $`N(y)=ra^2`$ with $`r\in F^\times`$ and
$`a\in\mathbb A_F^\times`$, then $`r`$ is a local norm everywhere.
The cyclic Hasse norm theorem used in the
[actual theta realization](compatible-theta-rankin-realization.md)
supplies $`z\in E^\times`$ with $`N(z)=r`$.
Then $`y/(za)`$ has norm one. This proves that the kernel is
exactly $`jA`$. The square subgroup of $`C_F`$ is closed:
split off its positive real norm factor and use compactness of
the norm-one idele class group. Thus $`C_F/C_F^2`$ is compact
Hausdorff, and the compact injection is topological.

Every continuous character $`\kappa`$ of $`Q`$ extends by the
compact-character extension in AB to $`C_F/C_F^2`$. Hence it
is the restriction of a quadratic Hecke character $`\omega`$:

```math
\kappa(x)=\omega(Nx).
\tag{TP6}
```

Count each character of $`Q`$ once; its extensions need not be
unique. No finiteness of $`Q`$ or of $`\ker j`$ is asserted.

The function
$`f(x)=E_0(1,\iota(x)Mk)\lambda(x)`$ is continuous on compact
$`G`$. Its Eisenstein point value exists by HZ and the
[fixed-weight continuation](global-rankin-probability-normalization.md).
It is fixed by some finite open compact subgroup
$`K\subset\mathbb A_{E,f}^\times`$, chosen so that
$`\iota(K)`$ fixes the literal section and $`\lambda(K)=1`$.
Average $`f`$ over $`jA`$ with probability Haar.

The resulting function on $`Q`$ is invariant under the image
of $`K`$, and that image is open. To see this, the connected
image of $`E_\infty^{\times,0}`$ in the exponent-two group
$`Q`$ is trivial. Thus $`jAK`$ contains the image of
$`E_\infty^{\times,0}K`$, which is open in the idele quotient
$`G`$. The quotient by its image in $`Q`$ is finite by
compactness. Denote this finite quotient by $`Q_0`$.

Probability disintegration and finite Fourier inversion now give
the exact sum

```math
\int_A E_0(1,\iota(t)Mk)\lambda(t)\,d{\rm prob}(t)
=\sum_{\kappa\in\widehat Q_0}
     \int_G f(x)\kappa(x)\,d{\rm prob}(x).
\tag{TP7}
```

Characters outside $`\widehat Q_0`$ have zero coefficient.
Probability Haar on $`A`$ pushes to probability Haar on
$`jA`$, even if the kernel is infinite. There is no
kernel-cardinality divisor and no $`|Q_0|^{-1}`$ in this sum.

All terms are nonnegative by TP4–6. The trivial-character term
is TP4 divided by the exact total torus mass. Therefore

```math
\begin{aligned}
P_A(k)&:=\int_A E_0(1,\iota(t)Mk)\lambda(t)\,d{\rm prob}(t)
\\ &\ge
\frac{\pi^{d-1}}
 {2\cdot4^d\sqrt D\,\zeta_F(2)L_F(1,\eta_{E/F})}
 w_\epsilon(|r|)L_E(1,\lambda)\prod_vC_v>0.
\end{aligned}
\tag{TP8}
```

Write $`M=zM_s`$, with $`M_s\in{\rm SL}_2`$ at every real
place and $`z`$ positive central. Since $`E_0`$ is
central-trivial, this is the actual specified $`k`$ fiber with
the permitted common right translate $`M_s`$. The character
and frequency were chosen after its signs were known; this
changes the functional, not the form or its norm.

The sign changes replace definite angles $`2j`$ by
$`\pm2j`$ and possibly interchange the two primary shifts.
The gamma factors in HL1–7 therefore have exactly the same
bounds with $`|r|`$ in place of $`r`$. Applying HL9–11 to
the untwisted term in TP8 proves, for every fixed
$`\varepsilon>0`$,

```math
P_A(k)\ge D^{-1/2-\varepsilon}
 \left(\frac{\pi}{4}\right)^d\exp(-o_\varepsilon(d)).
```

This is a quantitative coefficient on the specified norm-one
fiber, not a maximum or average over determinant fibers.

## 6. A bounded toric dual for the actual multiplication image

Translate both AB factors on the right by $`M_s`$. For the
probability-orthonormal character basis $`e_\nu`$ of
$`X=\ell^2(C_E,1/h)`$, put

```math
b_\nu(g)=\Xi_{\nu,0}(gM_sk),\qquad
\mathcal E(g)=E_0(1,gM_sk),\qquad
Sc=\sum_\nu c_\nu b_\nu\mathcal E.
```

Since $`M_s`$ and $`k`$ commute, $`\|S\|`$ is AB's
specified-fiber norm, and
$`\|T_{\rm m}\|^2=D^{-2}\|S\|^2`$. On $`A`$ restrict
to $`g=\iota(t)`$.

Let $`Y_0`$ be the actual finite-dimensional cusp space at a
common finite level, with the mixed lowest/highest real
$`K`$-types fixed by $`k`$: weight $`+3`$ when
$`u_\sigma=1`$, and weight $`-3`$ when $`u_\sigma=-1`$.
It contains the unshifted $`k`$-fiber products. Use
$`Y=R(M_s)Y_0`$, which contains $`S(X)`$ with the same
probability norm. Right translation need not preserve the
standard lowest $`K`$-type.

Let $`K_t\in Y`$ be its evaluation Riesz vector,
$`H(\iota(t))=\langle H,K_t\rangle`$, with inner products
linear in the first slot. Evaluation uses the same adelic
weight trivialization at every $`t`$, equivalently evaluation
of $`Y_0`$ at $`\iota(t)M_s`$. Define

```math
\begin{aligned}
\ell_\nu(H)&=\int_A H(\iota(t))
       \overline{b_\nu(\iota(t))}\lambda(t)\,d{\rm prob}(t),
\\ R_\nu&=\int_A b_\nu(\iota(t))\overline{\lambda(t)}
                       K_t\,d{\rm prob}(t).
\end{aligned}
\tag{TP9}
```

Compactness and finite dimension justify the integrals and
$`\ell_\nu(H)=\langle H,R_\nu\rangle`$. No inverse binary
value is used, including at common zeros. In definite angular
coordinates, weights $`3u_\sigma`$, conjugate
$`-u_\sigma`$, and compensating angle $`2u_\sigma`$
match under $`\iota(t)M_s=M_sk_{-\theta}`$.
The mixed holomorphic and antiholomorphic types are retained.

Put

```math
\mathcal N=\sum_\nu\|R_\nu\|^2,\qquad
\mathcal B=\mathop{\mathrm{tr}}
   \bigl(\ell_\nu(Se_\mu)\bigr)_{\nu,\mu}
=\int_A\mathcal E(\iota(t))\lambda(t)
             \sum_\nu|b_\nu(\iota(t))|^2\,d{\rm prob}(t).
\tag{TP10}
```

Cauchy–Schwarz on the two $`h`$-tuples gives

```math
|\mathcal B|^2
\le\left(\sum_\nu\|Se_\nu\|^2\right)\mathcal N
\le h\|S\|^2\mathcal N.
```

Thus, if $`\mathcal B\ne0`$,

```math
hL\|T_{\rm m}\|^2
\ge LD^{-2}\frac{|\mathcal B|^2}{\mathcal N}.
\tag{TP11}
```

An exact sufficient dual budget for the current even-degree
Salem target is

```math
\mathcal N\le LD^{-2}16^d\exp(o(d))|\mathcal B|^2,
\qquad \mathcal B\ne0.
\tag{TP12}
```

This tests the actual multiplication image. It does not replace
it by a determinant-averaged product or a coefficient functional.

Choose any explicit basis $`P_1,\ldots,P_m`$ of $`Y_0`$ and
transport it to $`Y`$. Its full probability Petersson Gram
and toric data are

```math
\mathsf G_{ij}=\langle P_i,P_j\rangle,\qquad
z_{\nu,i}=\ell_\nu(P_i),\qquad
\mathcal N=\sum_\nu z_\nu^*\mathsf G^{-1}z_\nu.
```

Equivalently solve
$`\langle P_i,K_t\rangle=P_i(\iota(t))`$ for the kernel.
These are actual integrals and finite linear algebra on the
specified global cusp space. No cusp-window or entrywise-positive
matrix is substituted for its Gram. A controlled reproducing or
Poincare kernel for that same space could supply the data;
TP9–12 themselves require no unproved fixed-weight convergence
or degree-uniform Bergman estimate. All component volumes,
finite levels and torus restrictions remain in $`\mathsf G`$
and $`\mathcal N`$. Their construction is not a norm bound.

Finally let
$`K_{\rm bin}(t)=\sum_\nu|b_\nu(\iota(t))|^2`$ and
$`m_{\rm bin}=\int_AK_{\rm bin}\,d{\rm prob}`$. Then

```math
\mathcal B=m_{\rm bin}P_A(k)
+\int_A\mathcal E(\iota(t))\lambda(t)
       \bigl(K_{\rm bin}(t)-m_{\rm bin}\bigr)\,d{\rm prob}(t).
\tag{TP13}
```

For example, if $`m_{\rm bin}>0`$ and a proved error bound
is at most $`\vartheta m_{\rm bin}P_A(k)`$ with
$`0\le\vartheta<1`$, then
$`|\mathcal B|\ge(1-\vartheta)m_{\rm bin}P_A(k)>0`$.
TP8 alone does not give that error bound. Although
$`K_{\rm bin}`$ is pointwise nonnegative, its Fourier
coefficients can have phases, so inserting it does not preserve
the quadratic-twist positivity argument. Independently translating
the binary factor to average those phases generally leaves the
fixed source image.

The [source-specific modular dual certificate](source-specific-modular-dual-certificate.md)
records the complementary coefficient-Gram criterion and the exact
scope of the Viazovska interpolation and modular-sign inputs.
Here the two outstanding quantitative obligations are the actual
correlation in TP13 and the full dual-norm budget TP12.

## Written-proof review and source scope

The complete HL1–11 supporting argument was read by its author,
the coordinating reviewer and the five-flow reviewer. They reopened
the actual HZ, VF, LF7/LF7a and UL strip/derivative interfaces.
The growing gamma shifts, derivative choice, discriminant powers
and probability-torus conversion were checked explicitly.
The classical Hecke continuation, growth and functional equation
are the existing UL/HZ inputs; no new fixed-field zero-free theorem
or unperformed external proof audit is claimed.

The complete TP1–13 supporting argument was independently read
against HZ, AB and GS, including the literal finite shells,
actual signs, compact quotient, probability projection and global
Gram. Its mixed-type clarification and the explicit positivity
hypotheses in the TP13 example retain that scope. The previous
note records the precise primary Yang and Voutier passages read;
this continuation does not import a Motohashi remainder or a
field-uniform kernel theorem.

The author and coordinating reviewer read the complete saved conversion,
its final mechanical corrections and both navigation diffs, and checked
all nine local proof targets. Scoped Markdown checks and repair
idempotence pass. No quantitative binary-weighted lower bound or formal
verification is claimed.
