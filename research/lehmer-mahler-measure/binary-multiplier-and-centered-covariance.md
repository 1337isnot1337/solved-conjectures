# Binary multiplication and the centered quaternion covariance

**Reviewed research, 2026-12-01.** For each actual binary packet
character, the centered quaternion-class covariance satisfies
$`h_EL\lambda_{\rm c}\le(3/80)^d\exp(o(d))`$. In the
even-degree, everywhere-finite-split quaternion construction,
the sufficient $`16^{-d}`$ full-covariance target therefore
reduces to the same target for the genus mean. That mean lower
bound remains unproved.

The proof first computes the probability normalization of the
centered auxiliary theta map, then bounds multiplication by the
literal binary theta form on every finite component. It treats
the original $`B_0=(-3,-1)_{\mathbb Q}\otimes F`$ and the
[even-degree finite-split choice](quaternion-ramification-source-choice.md#1-the-two-global-choices-and-their-actual-sources).
It does not transfer the estimate to the new odd-degree source
or to arbitrary simultaneous binary-class superpositions.
All asymptotics concern bounded-Mahler Salem families.

Write $`D=D_F`$, $`d=[F:\mathbb Q]`$,
$`R_E=N\mathfrak d_{E/F}`$, $`R_B=N\mathop{\rm disc}_{\rm red}B`$,
$`h=h_E`$, $`L=\log\beta`$ and $`\tau=\chi\nu`$ as in
[RN1--4](odd-hilbert-rallis-norm.md#1-characters-vectors-and-the-bound).
Keep the actual CT vector, probability measures and finite components.
No normalized Whittaker newform replaces the binary form.

## 1. The centered auxiliary map and its probability adjoint

Use the [proper genus weights](quaternion-class-covariance.md)
$`\pi_i=(m_Hw_i)^{-1}`$, where
$`H=\mathop{\rm SO}(B,\mathop{\rm Nrd})`$,
$`m_H=\sum_iw_i^{-1}`$ and $`P=2O_B`$.
The class norm is the probability norm
$`\|\xi\|_\pi^2=\sum_i\pi_i|\xi_i|^2`$.
Put $`\mathscr C_0=\{\xi:\sum_i\pi_i\xi_i=0\}`$ and define

```math
Q_B:\mathscr C_0\longrightarrow\mathcal U_B,\qquad
Q_B\xi=\sum_i\pi_i\xi_i\Theta_{i,0}.
\tag{CQ1}
```

The target has the full scalar weight-two SL2 probability norm.
It is the actual finite cyclic scalar image for the single seed
$`1_{\widehat P}`$, or a larger actual fixing space with the
orthogonal complement annihilated. QV's zero-vector argument
proves cuspidality at every cusp.

For a cusp form $`f`$, the full theta integral at class $`i`$ is
$`\langle f,\Theta_{i,0}\rangle_{\rm prob}`$, with inner products
linear in their first slot. Its class mean is
$`\langle f,\Theta_{{\rm gen},0}\rangle_{\rm prob}`$.
The genus theta is the coherent weight-two Eisenstein value by
the [actual SO/O Siegel--Weil construction](compatible-theta-rankin-realization.md#3-the-actual-quaternion-genus-eisenstein-section).
This pairing is zero: in the convergence region, unfolding
leaves the zero unipotent coefficient of the cusp form; analytic
continuation preserves zero. Cusp decay makes the pairing
convergent, and the fixed weight-two section has no weight-zero
residue there. Thus the full theta integral is already centered:

```math
(Q_B^*f)_i
=\int_{[\mathrm{SL}_2]}f(g)
       \overline{\Theta(g,h_i)}\,dg_{\rm prob}.
\tag{CQ2}
```

No class count or extra $`m_H`$ occurs in this probability
adjoint.

Its class norm is exactly the full SO4 probability norm:
the auxiliary real group is compact, the vector is right
$`K_H`$-invariant, and the stabilizer weights are $`w_i`$.
The [ordered-pair determinant argument](anisotropic-ternary-doubling.md#2-nontrivial-determinant-characters-vanish)
also applies here. Every rational span of at most two vectors
is nondegenerate in this totally definite rank-four space.
Its complement has dimension at least two. A reflection in
that complement supplies local determinant minus one, so each
nontrivial determinant-character contribution vanishes in the
unfolded pair integral. The full O4 and SO4 probability norms
coincide before finite components are disintegrated.

The rational norm space is anisotropic. In the already-reviewed
GQT normalization, $`n=2,m=4,r=0,\epsilon_0=1`$,
$`3<4\le6`$ and $`s_{m,n}=1/2`$. The signed determinant is
square, so the standard degree-three function is untwisted and
evaluated at one. The prefactor is one:
$`\tau(O_4)=c_{m,n}=1`$.

## 2. The raw real integral and exact probability scale

In polar-orthonormal coordinates the actual Gaussian is
$`e^{-\pi|x|^2}`$. Its self-dual squared norm is $`1/4`$,
and its normalized Cartan coefficient is $`(\cosh t)^{-2}`$.
The conjugate holomorphic weight-two source has the same
coefficient. With the physical radial measure,

```math
j_{\infty,B}
=\frac14\,4\pi\int_0^\infty
       \sinh(2t)(\cosh t)^{-4}\,dt
=\pi.
\tag{CQ3}
```

Thus $`J_\infty=\pi^d`$. The actual finite indicator scale is
[QP1](quaternion-auxiliary-rallis-interface.md#1-exact-lattice-scales-and-the-full-holomorphic-adjoint):

```math
a_B=\|1_{\widehat P}\|_{\rm sd}^2
       =16^{-d}D^{-2}R_B^{-1}.
\tag{CQ4}
```

Neither formula includes a source probability conversion.
Changing the finite additive character does not delete $`D`$
from this actual indicator norm.

Use [CW's cyclic evaluation](cyclic-riesz-energy-frame.md#1-the-actual-cyclic-invariant-source)
with unit seed $`e_B=1_{\widehat P}/\sqrt{a_B}`$.
Let $`R_{C,B}`$ be the actual finite coefficient operator and
$`A_B`$ its scalar evaluation, including CW's conjugation $`J`$.
Write $`\widetilde A_B`$ for its positive linear operator on
the holomorphic scalar realization after unitary-conjugate
identification. All multiplicities and kernels remain.

Distinguish the unit seed from the actual indicator:
$`\Lambda_{\rm actual}=\sqrt{a_B}\Lambda_{\rm unit}`$ for
product source Haar. The classical physical lift including this
external factor is
$`\Omega_{\rm actual}(E^*Jf)=2\sqrt{a_B}\Lambda_{\rm unit}(Jf)
=2\Lambda_{\rm actual}(Jf)`$.
The physical source inner product is twice its product-Haar
inner product. The actual-indicator Rallis formula gives

```math
\begin{aligned}
\|\Omega_{\rm actual}(E^*Jf)\|^2
 &=2\pi^da_B\langle A_BJf,Jf\rangle_{\rm phys}
\\ &=4\pi^da_BV_{\rm src}
       \langle\widetilde A_Bf,f\rangle_{\rm prob},
\\ \|\Lambda_{\rm actual}(Jf)\|^2
 &=\pi^da_B\langle\widetilde A_Bf,f\rangle_{\rm prod}.
\end{aligned}
```

On the other hand CQ2 is $`\Lambda_{\rm actual}/V_{\rm src}`$,
up to unitary conjugation. The first left side is therefore
$`4V_{\rm src}^2\|Q_B^*f\|_\pi^2`$.
Using the [actual source volume](direct-probability-norm-budget.md#1-the-full-finite-compact-source-volume),
polarization proves

```math
Q_BQ_B^*
=\frac{\pi^da_B}{V_{\rm src}}\widetilde A_B
=\left(\frac{\pi^2}{16}\right)^d
  \frac{D^{-7/2}R_B^{-1}}{\zeta_F(2)}\widetilde A_B,
\qquad V_{\rm src}=\frac{D^{3/2}\zeta_F(2)}{\pi^d}.
\tag{CQ5}
```

Both operators vanish on the complement if the scalar domain
was enlarged. In particular $`V_{\rm src}`$ is in the denominator.

## 3. Actual finite scalar factors

Even-rank additive-character transport conjugates the normalized
scalar convolution to its relative-character counterpart.
At dyadic places the exact
[unitary dilation](dyadic-dilation-scalar-bound.md)
$`\mathop{\rm diag}(2,1/2)`$ sends the unit normalization of
$`1_{2O_B}`$ to that of $`1_{O_B}`$, without changing the
ambient scalar operator norm.

At a split quaternion place the relative maximal-order indicator
is the self-dual integral hyperbolic rank-four Gaussian.
Its scalar convolution is the adapted spherical projection
times the raw good factor. The saved tree recurrence, now with
$`t=q^{-1}`$, gives

```math
Z_v=\frac{(1-q^{-2})(1+q^{-1})}
          {(1-\alpha^2q^{-1})(1-\alpha^{-2}q^{-1})}
    =\frac{L_v(1,\pi,\mathrm{std})}{\zeta_v(2)^2}.
\tag{CQ6}
```

This includes dyadic split places after dilation. It does not
make the original vector spherical for the unadapted compact.
For $`B_0`$, division places are odd and lie above three.
Their maximal-order polar exponents are $`(0,0,1,1)`$.
[TS6--7](quaternary-tempered-scalar-bound.md#3-the-rank-four-matrix-envelope)
applies to a unit vector in that full coset space and bounds the
raw scalar operator by $`16(1+1)^2=64`$.
The actual weight-two source is finite tempered by the
[TS source-matching proof](quaternary-tempered-scalar-bound.md#2-a-source-matched-gl2-lift-and-finite-temperedness).
There are $`o(d)`$ division places; the even-degree choice has none.

Cancel bad normalizing factors before estimating. Let $`S_B`$
be the division set and put
$`\Lambda_B=\sup_\pi|L_{\rm fin}^{S_B}(1,\pi,\mathrm{std})|`$
over the contributing nonzero actual theta blocks.
GQT holomorphy applies to those blocks. The good factors are
adjoint factors of a compatible GL2 lift and are independent
of a quadratic determinant twist. The scalar estimate is

```math
\|\widetilde A_B\|\le\Lambda_B\exp(o(d)),\qquad
\|Q_B\|^2
 \le\left(\frac{\pi^2}{16}\right)^d
          D^{-7/2}R_B^{-1}\Lambda_B\exp(o(d)).
\tag{CQ7--CQ8}
```

The genus mean is not in this centered cusp domain. Its product
with the binary form is not bounded by CQ8.

## 4. The actual adapted binary line fixer

At a finite place write $`e=v(2)`$ and
$`\delta=v(\mathfrak d_{E/F})`$.
Choose $`\psi_0`$ of conductor $`O`$ with the original trace
character $`\psi(x)=\psi_0(d_vx)`$.
Use the [GS8 conjugation](compatible-theta-rankin-realization.md#4-full-good-place-compact-invariance)
$`b_v=\mathop{\rm diag}(d_v^{-1},1)`$.
This identifies finite actions and fixers; it does not replace
the global additive character.

The relative polar dual of [CT's period lattice](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector)
$`\mathfrak m=4\mathfrak R_{E/F}`$ is
$`\mathfrak m^\#=\mathfrak D_{E/F}^{-1}
\overline{\mathfrak m}^{-1}`$.
The Fourier transform of the actual CT function is supported
there. Its norm values have valuation at least $`-n_v`$, where

```math
n_v=
\begin{cases}
0,&v\nmid2,\ \delta=0,
\\4e,&e>0,\ \delta=0,
\\4e+\delta+1,&\delta>0.
\end{cases}
\tag{SU1}
```

In an unramified or split algebra the dual is $`4^{-1}O_E`$.
In a ramified quadratic field the relative different is
$`\mathfrak P_E^\delta`$ and $`\mathfrak m=4\mathfrak P_E`$,
giving minimum norm valuation $`-4e-\delta-1`$, including
dyadic ramification.

Upper unipotents $`n(O)`$ fix CT's function because its support
has integral norm. Fourier conjugation shows that lower
unipotents with parameter in $`\pi^{n_v}O`$ also fix it.
For a diagonal unit $`a`$, the even-rank Weil formula gives

```math
\omega(m(a))\Phi
 =\eta_{E/F}(a)\lambda_v(a)\Phi
 =\delta_0(a)\Phi,\qquad \delta_0=\chi_{-1,F}.
```

CT3 and norm functoriality make the locally rescaled extension
$`\lambda_v`$ have the same restriction to $`F_v^\times`$ as
$`\psi_c`$; GS1 gives the final equality.
When $`n_v>0`$, Gauss decomposition therefore fixes the line
under $`K_0(\pi^{n_v})`$, with quadratic character
$`\delta_0(a)`$ on its upper-left entry. When $`n_v=0`$,
the upper and lower integral unipotents generate and fix
$`\mathrm{SL}_2(O)`$ pointwise.

Put $`K_\ell=\prod_v b_vK_0(\pi^{n_v})b_v^{-1}`$, taking the
full maximal compact at depth zero, and set
$`\kappa=\mathop{\rm vol}(K_\ell)`$ in maximal-compact mass one.
The actual $`F_\tau`$ has the same quadratic line covariance.
Since $`[\mathrm{SL}_2(O):K_0(\pi^n)]=q^n(1+q^{-1})`$ for
$`n\ge1`$,

```math
\kappa^{-1}
\le16^dR_E^2\prod_{v\mid2\mathfrak d_{E/F}}(1+q_v^{-1})
=16^d\exp(o(d)).
\tag{SU2}
```

The extra ramified radical is at most $`R_E`$.
[LF6--7 and RC3](relative-lvalue-damping.md) give the final
asymptotic, including $`s_2=o(d)`$.
There is no absolute-different power in this index.

## 5. Positive-frequency packing without a shape constant

For every nonzero fractional ideal $`\mathfrak c`$, positive
$`y_j`$, and $`t>0`$,

```math
\sum_{\substack{\xi\in\mathfrak c\\\xi\gg0}}
   e^{-t\sum_jy_j\sigma_j(\xi)}
\le\frac{(2/t)^d}{N(\mathfrak c)\prod_jy_j}.
\tag{SU3}
```

Set $`a=(N(\mathfrak c)\prod_jy_j)^{1/d}`$ and
$`u_j=y_j\sigma_j(\xi)/a`$.
Two distinct ideal elements cannot occupy the same half-open
unit cube in these coordinates: the product of their coordinate
differences would be less than one, whereas
$`|N(\xi-\xi')|/N(\mathfrak c)\ge1`$.
There is at most one element per cube indexed by
$`k\in\mathbb Z_{\ge0}^d`$.
Also $`\prod_ju_j=N(\xi)/N(\mathfrak c)\ge1`$, so
$`\sum_ju_j\ge d`$, and the cube gives
$`\sum_ju_j\ge\sum_jk_j`$. Hence

```math
\begin{aligned}
\sum_\xi e^{-ta\sum_ju_j}
&\le e^{-tad/2}\sum_{k\in\mathbb Z_{\ge0}^d}
                         e^{-ta\sum_jk_j/2}
\\&=(e^{ta/2}-1)^{-d}\le(2/(ta))^d.
\end{aligned}
```

This proves SU3 using the product formula, with no balanced
ideal basis or regulator estimate.

## 6. A real group neighborhood with its angle arc

At each real place let $`U`$ be the Iwasawa set
$`n(x)a(y)k(\theta)`$ with $`|x+iy-i|<1/4`$ and
$`|\theta|<1/4`$. The compact Haar is
$`d\theta/(2\pi)`$. For a holomorphic weight-one function and
its lift $`F(n(x)a(y)k(\theta))=\sqrt y\,e^{-i\theta}f(x+iy)`$,
the disk mean-value inequality gives

```math
|F(1)|^2\le80\int_U|F(g)|^2\,dg_{\rm phys}.
\tag{SU4}
```

Indeed the disk coefficient is $`1/(\pi(1/4)^2)`$, replacing
$`dx\,dy`$ by $`dx\,dy/y`$ costs $`y\le5/4`$, and the
angular arc has mass $`1/(4\pi)`$. Their product is $`80`$.
Iteration gives $`80^d`$ after every left real translate.
Retaining the angle is essential: this does not assert a
uniform injectivity radius on the symmetric-space base.

For $`u_1,u_2\in U`$, direct multiplication gives
$`\mathop{\rm tr}(u_2u_1^{-1})=A\cos\theta\pm B\sin\theta`$,
where
$`A=\sqrt{y_2/y_1}+\sqrt{y_1/y_2}`$,
$`B=(x_2-x_1)/\sqrt{y_1y_2}`$ and
$`\theta=\theta_2-\theta_1`$.
The disk bounds give $`A-2\le1/9`$, $`|B|\le2/3`$ and
$`|\theta|<1/2`$. Thus

```math
|\mathop{\rm tr}(u_2u_1^{-1})-2|
<\frac19+\frac14+\frac13=\frac{25}{36}<1.
\tag{SU5}
```

Also $`d_{\mathbb H}(i,ui)<\log(4/3)`$, by
$`\cosh d_{\mathbb H}(i,z)=1+|z-i|^2/(2\mathop{\rm Im}z)`$.

## 7. Integral traces and the cusp alternative

Fix any finite component $`g_f`$ and put
$`\Gamma=\mathrm{SL}_2(F)\cap g_fK_\ell g_f^{-1}`$.
The containing maximal compact stabilizes an adelic lattice.
Its intersection with $`F^2`$ is a projective rank-two
$`O_F`$-lattice $`M`$ with those localizations.
Every element of $`\Gamma`$ preserves $`M`$, so its trace
is integral.

If $`gU^d`$ does not embed in $`\Gamma\backslash G_\infty`$,
choose $`\gamma\ne1`$ with $`\gamma gu_1=gu_2`$.
SU5 bounds every conjugate of $`\mathop{\rm tr}\gamma-2`$
strictly below one in absolute value. Its integral norm
forces trace two, so $`\gamma`$ is a nonidentity rational
unipotent.

Send its rational fixed line to infinity by $`\mathrm{SL}_2(F)`$.
The lattice splits as $`I e_1\oplus J e_2`$: the quotient
by the line is projective over $`O_F`$, so the exact sequence
splits. Choose the $`F`$-basis of determinant one and put
$`\mathfrak a=IJ^{-1}`$.
Preserving matrices have integral diagonal entries, upper-right
entry in $`\mathfrak a`$ and lower-left entry in
$`\mathfrak a^{-1}`$.
Write the chosen unipotent as $`n(b)`$, $`b\in\mathfrak a`$,
and the real point as $`n(x_0)a(y_0)k_0`$.
Conjugation gives $`k_0^{-1}n(\sigma(b)/y_0)k_0`$.
The triangle inequality and SU5's distance bound give

```math
\frac{|\sigma_j(b)|}{y_{0,j}}
<2\sinh(\log(4/3))=\frac7{12},\qquad
Y_0=\prod_jy_{0,j}>(12/7)^dN(\mathfrak a).
\tag{SU6}
```

The last step uses $`|N(b)|\ge N(\mathfrak a)`$.
This proves the needed high-cusp alternative directly.

## 8. The cusp band's possible multiplicity

Take all horizontal coordinates, the full compact group, and
$`2y_{0,j}/3<y_j<5y_{0,j}/6`$.
Its product height exceeds $`(8/7)^dN(\mathfrak a)`$.
If a matrix has lower-left entry $`c\ne0`$, then

```math
\prod_j\mathop{\rm Im}(\gamma z)_j
\le\frac1{|N(c)|^2\prod_jy_j}
\le\frac{N(\mathfrak a)^2}{\prod_jy_j}.
```

Thus a nonparabolic element cannot identify two band points.
A parabolic element has diagonal unit $`u`$ and changes
$`y_j`$ to $`\sigma_j(u)^2y_j`$.
Two band heights force every $`\sigma_j(u)^2`$ between
$`4/5`$ and $`5/4`$.
The integral norm of $`u^2-1`$ then forces $`u^2=1`$.
Only translations and at most one rational sign remain.

The translation subgroup is $`n(\mathfrak b)`$ for a
fractional ideal $`\mathfrak b\subset\mathfrak a`$.
Indeed locally the compact in an $`M`$-basis is a
$`\mathrm{GL}_2(O)`$-conjugate of $`K_0(\pi^n)`$.
A cusp unipotent is $`1+tN`$ with $`N`$ integral primitive
nilpotent. Its condition is precisely
$`tN_{21}\in\pi^nO`$, with $`t\in O`$.
The allowed parameters form a local ideal, and these assemble.

The translation character has order at most two by SU1.
The classical function is therefore periodic under
$`\Lambda=2\mathfrak b`$.
A full $`\Lambda`$ parallelepiped has translation degree at
most $`[\mathfrak b:2\mathfrak b]=2^d`$.
Including the possible rational sign, the entire band times
the compact group has covering degree at most

```math
2^{d+1}.
\tag{SU7}
```

This counts the actual units, translations and central sign;
there are no independent rational signs at each real embedding.

## 9. Cusp evaluation and the full probability supremum

The cusp expansion for the actual period lattice is
$`f(z)=\sum_{\xi\gg0}a_\xi e^{2\pi i\mathop{\rm Tr}(\xi z)}`$,
with $`\xi\in\mathfrak c=\mathfrak D_F^{-1}\Lambda^{-1}`$.
Holomorphy and cusp decay give strictly totally positive
nonzero frequencies. Here
$`\mathop{\rm vol}(\Lambda)=\sqrt D\,N(\Lambda)`$ and
$`N(\mathfrak c)=D^{-1}N(\Lambda)^{-1}`$.

Let $`I_{\rm band}`$ be the integral of
$`\prod_jy_j\,|f(z)|^2`$ against
$`\prod_jdx_j\,dy_j/y_j^2`$ over the full parallelepiped and
the height band. Parseval and Cauchy--Schwarz give

```math
\begin{aligned}
Y_0|f(z_0)|^2
&\le\frac{Y_0I_{\rm band}}{\mathop{\rm vol}(\Lambda)}
 [\log(5/4)]^{-d}
 \sum_{\substack{\xi\in\mathfrak c\\\xi\gg0}}
       e^{-(2\pi/3)\sum_jy_{0,j}\sigma_j(\xi)}
\\&\le\sqrt D
       \left(\frac3{\pi\log(5/4)}\right)^d I_{\rm band}.
\end{aligned}
\tag{SU8}
```

Each height integral is at least
$`\log(5/4)e^{-(5/6)4\pi y_{0,j}\sigma_j(\xi)}`$;
the second line is SU3.
By SU7 the band integral is at most $`2^{d+1}`$ times the
complete component norm. Since $`\log(5/4)>2/9`$ and
$`\pi>3`$, the resulting coefficient is less than
$`2\cdot9^d\sqrt D<80^d\sqrt D`$.
In the embedded-neighborhood case SU4 gives $`80^d`$ already.

Finite-coset disintegration gives

```math
\int_{\Gamma_{g_f}\backslash G_\infty}
            |F(g_\infty,g_f)|^2\,dg_\infty
\le\frac{V_{\rm src}}{\kappa}\|F\|_{\rm prob}^2.
```

The coset $`g_fK_\ell`$ has mass $`\kappa`$, and the absolute
square is invariant under its line character.
This needs no assertion that there is only one finite component.
The two alternatives therefore prove

```math
\boxed{\quad
\|F_\tau\|_\infty^2
\le80^d\sqrt D\,\frac{V_{\rm src}}{\kappa}
                  \|F_\tau\|_{\rm prob}^2 .
\quad}
\tag{SU9}
```

The supremum is the invariant absolute value on the full
adelic source, with its original trace character.

## 10. The binary norm and a centered multiplication bound

RN4 and SU2, with $`\sqrt{D_E}=D\sqrt{R_E}`$, now give

```math
\|F_\tau\|_\infty^2
\le\left(\frac{640}{\pi}\right)^d
       \frac{D}{hL}L_{E,\mathrm{fin}}(1,\mu_\nu)\exp(o(d)).
\tag{SU10}
```

Before absorption, the extra factors are
$`2^{s_2+1}/\pi`$, $`R_E^{3/2}`$ and
$`\prod_{v\mid2\mathfrak d_{E/F}}(1+q_v^{-1})`$.
These are exactly the saved RN, LF and RC quantities.

On the centered class space, the covariance map is
$`T_0=M_{F_\tau}Q_B`$ with every scalar finite component
retained. Multiplication has squared norm at most SU10.
If $`\lambda_{\rm c}=\|T_0\|^2`$, setting it to zero for a
zero centered image, CQ8 gives

```math
hL\lambda_{\rm c}
\le(40\pi)^dD^{-5/2}R_B^{-1}
       \Lambda_B L_{E,\mathrm{fin}}(1,\mu_\nu)\exp(o(d)).
\tag{SU11}
```

This bounds a specified centered subspace, not the genus product.

## 11. Uniform edge-value upper bounds and the exponential margin

The [UL2 upper-bound argument](uniform-tempered-edge-lower-bound.md#2-uniform-near-one-upper-and-derivative-bounds),
without its nonvanishing argument, gives for every fixed
$`\epsilon>0`$

```math
\Lambda_B L_{E,\mathrm{fin}}(1,\mu_\nu)
          \le D^\epsilon\exp(o_\epsilon(d)).
\tag{SU12}
```

Here the hypotheses are source matched as follows.
RN1--2 supplies nontrivial finite-order $`\mu_\nu`$, conductor
dividing $`4O_E`$, bounded gamma shifts, and arithmetic
conductor at most $`D_E16^d=D^2R_E16^d`$.
Its completion is entire and finite tempered.
Also $`\zeta_E(1+s)\le\zeta_F(1+s)^2=\exp(o_s(d))`$.

Each CQ block is the actual finite-tempered weight-two source.
The standard function is its compatible GL2 adjoint.
The [AL1--5 analytic argument](adjoint-value-discriminant-damping.md#1-the-actual-completed-function-and-its-analytic-hypotheses)
gives an entire completion and gamma shifts in $`\{0,1,2\}`$.
Outside the division set, CQ's character transport and dilation
make the scalar image spherical for a conjugate maximal compact.
The [PC4--6 argument](relative-projective-conductor.md#2-a-local-determinant-twist-and-the-projective-conductor)
therefore makes the adjoint conductor zero there, without an
uncontrolled global determinant twist.
At an original odd division place the polar exponents
$`(0,0,1,1)`$ give PC2 depth three and PC6 adjoint conductor
at most $`24`$. The arithmetic conductor is at most
$`D^3R_B^{24}`$, with $`R_B\le3^d`$; for the even-degree
choice the finite conductor is one.
Deleting division Euler factors costs at most $`2^{3|S_B|}`$,
which is subexponential. All bounds are uniform over the actual
blocks and binary packet characters.

The [saved unconditional discriminant bound](relative-lvalue-damping.md#5-relative-conductor-and-exponential-damping)
$`D\ge58.6^d e^{-70}`$ puts these conductors, including UL1's
degree factor, below $`D^C\exp(o(d))`$ for an absolute $`C`$.
Apply UL2 with an arbitrarily small fixed strip width and combine
the two bounds. This proves SU12 without making that width vary
with degree.

Taking $`\epsilon=1/2`$ in SU11--12 and using $`R_B\ge1`$ gives

```math
hL\lambda_{\rm c}
\le\left(\frac{40\pi}{58.6^2}\right)^d\exp(o(d))
\le(3/80)^d\exp(o(d)).
\tag{SU13}
```

The comparison is rational:
$`\pi<22/7`$ gives
$`40\pi/58.6^2<22000/600943<3/80`$ because
$`1760000<1802829`$.
The fixed $`e^{140}`$ is absorbed in the small-o term.

## 12. The full covariance still requires the genus mean

The class probability space is the orthogonal sum of its unit
constant vector and its centered subspace. Consequently

```math
TT^*=|Z_{\rm gen}\rangle\langle Z_{\rm gen}|+T_0T_0^*,\qquad
S_{\rm gen}\le\lambda_{\max}(TT^*)\le S_{\rm gen}+\lambda_{\rm c},
\tag{SU14}
```

where $`S_{\rm gen}=\|F_\tau\Theta_{{\rm gen},0}\|_{\rm prob}^2`$.
In the first-slot-linear convention the rank-one operator sends
$`f`$ to $`\langle f,Z_{\rm gen}\rangle Z_{\rm gen}`$.
There is no mean-centered cross term in $`TT^*`$ because the
domain decomposition is orthogonal.

For the even-degree source, the sufficient full-covariance target
is equivalent, at its stated exponential precision, to

```math
hL S_{\rm gen}\ge16^{-d}\exp(-o(d)).
\tag{SU15}
```

Indeed SU13 divided by any
$`16^{-d}\exp(-o(d))`$ lower target is bounded by
$`(3/5)^d\exp(o(d))\to0`$. Conversely the largest covariance
eigenvalue is at least $`S_{\rm gen}`$.
The same centered upper bound holds for $`B_0`$, whose earlier
sufficient target has a different base.

SU15 is unproved. The conclusion is uniform over individual
packet characters, but it does not bound an operator permitting
arbitrary simultaneous binary-class superpositions.
It supplies no Salem gap or full reciprocal-signature result.

## Written-proof and source review

The author derived and read the complete CQ1--8 proof at
SHA-256 `8cab5512a19b1eee71cfd9da7e486791089d2a478a5ce37a213a935fb03cd721`
and SU1--15 proof at
`bd9e15f4fdf8c8dbd7187f34865738b9f3624bb329a373974b155271549949f2`.
The coordinating and five-flow reviewers each independently read
and passed both complete proofs. Their used passages of CW,
the quaternary GQT application, QP, GS, QV, TS, CT, RN, PN,
PC, AL and UL were reopened.
The unit/actual indicator, probability conversion, cusp covering,
finite components, conductors and rational margin were checked.

The GQT, Gelbart--Jacquet, finite-temperedness, conductor and
Odlyzko inputs retain the exact source-review scopes of the
linked dependency notes; this is not a new audit of their full
external proofs. The group-angle and cusp estimates are written
directly, without importing a fixed-field supnorm theorem.
No floating-point computation is used as proof evidence.
The author, coordinating and five-flow reviewers each read and
passed the complete saved proof and both navigation diffs.
All local targets, scoped Markdown checks and repair idempotence
passed. The fixed-character, centered-subspace and source-choice
limits remain explicit. No formal verification is claimed.
