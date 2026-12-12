# The actual genus theta, a uniform height region, and the coupled period target

This continuation retains the original [MP source and packet](auxiliary-packet-disjoint-tubes.md).
It identifies its auxiliary genus theta exactly, proves a uniform
region where that scalar theta is close to one, and cancels the
class-number and geometric factors before stating the remaining
lower bound. The latter bound is unproved. All cycle statements
here remain restricted to the Salem signature.

Write
```math
 \begin{gathered}
 A=F(\sqrt{-3}),\quad P=2O_A,\quad [F:\mathbb Q]=d,\quad
 T_A=\mathop{\mathrm{Res}}^1_{A/F}\mathbf G_m,
 \\ C_A=T_A(F)\backslash T_A(\mathbb A_f)/K_A,\quad
 h_A=|C_A|,\quad w_A=|\mu(A)|,
 \\ P_i=A\cap t_i\widehat P,\quad
 \theta_{\rm av,0}=h_A^{-1}\sum_{i\in C_A}\theta_{P_i,0}.
 \end{gathered}
```
The compact real torus and every finite maximal norm-one compact
have mass one. As in MP, each class has stabilizer of order
$`w_A`$, the quotient has volume $`h_A/w_A`$, and the
average displayed above is its probability integral.

## 1. Exact coefficients of the probability genus theta

For a totally positive $`\eta\in O_F`$, let
```math
 a_A((\eta))=\#\{J\subset O_A:\ N_{A/F}J=(\eta)\}.
```
If $`n=v(\eta)`$, its local ideal-count factors are
$`n+1`$ at a split place, one or zero according as $`n`$
is even or odd at an unramified quadratic field place, and one
at a ramified place. Retain the actual global norm condition
$`\eta\in N_{A/F}(A^\times)`$. Then
```math
 \theta_{\rm av,0}(\tau)
 =1+\frac{w_A}{h_A}
   \sum_{\substack{\eta\in O_F,\ \eta\gg0
                    \\ \eta\in N_{A/F}(A^\times)}}
       a_A((\eta))e^{2\pi i\mathop{\mathrm{Tr}}_{F/\mathbb Q}(4\eta\tau)}.
 \tag{GC1}
```

Here is the orbit calculation with its measure factor. If some
$`x\in P_i`$ has norm $`4\eta`$, then $`x/2`$ is an
actual global element of norm $`\eta`$. Conversely fix such
an element $`y_0`$. All global elements of this norm form the
single free $`T_A(F)`$-orbit of $`y_0`$. Unfolding that orbit
in the probability integral gives its coefficient as
```math
 \frac{w_A}{h_A}
  \int_{T_A(\mathbb A_f)}1_{\widehat O_A}(t^{-1}y_0)\,dt.
 \tag{GC2}
```
The real integral has mass one and the Gaussian depends only
on the fixed norm. There is no nontrivial stabilizer of $`y_0`$.

At a nonsplit finite place all norm-one elements are units.
The local integral is one whenever the global norm exists and
$`v(\eta)\ge0`$; the unramified field case also forces even
valuation. At a split place write $`y_0=(a,b)`$ and
$`t=(u,u^{-1})`$. Integrality requires
$`-v(b)\le v(u)\le v(a)`$, giving $`n+1`$ unit cosets,
each of mass one. Multiplication of these local integrals proves
GC1. All but finitely many factors equal one.

The constant is exactly one. The coefficient at Hilbert index
four is $`w_A/h_A`$, since $`\eta=1`$ is a global norm and
$`a_A((1))=1`$. Ideal-norm counts alone cannot replace the
global norm condition: that would discard ramified-unit and
genus restrictions.

There is also an exact Eisenstein description. For the literal
real Gaussian times $`1_{\widehat P}`$, write $`\varphi`$
for the unnormalized Schwartz vector, so $`\varphi(0)=1`$.
[Nelson, arXiv:1601.02529v3, Section 5.12](https://arxiv.org/pdf/1601.02529v3)
with the Eisenstein map of Section 5.6 gives
```math
 \theta_{\varphi,1}(g)=\frac12\mathop{\mathrm{Eis}}(J_{\eta_A}\varphi)(g),
 \qquad (J_{\eta_A}\varphi)(g)=(\omega(g)\varphi)(0).
 \tag{GC3}
```
The torus measure in this identity is probability measure.
Its holomorphic realization is GC1, with constant one; the
Eisenstein series before multiplication by one half has constant
two. No additional class-number or $`L(1,\eta_A)`$ multiplier
is inserted. This identity supplies a normalization, not the
quantitative lower correlation sought below.

## 2. A field-uniform region where this theta cannot cancel

Put $`\tau_j=x_j+iy_j`$, with $`y_j>0`$, and let
$`Y=(\prod_jy_j)^{1/d}`$. For nonzero $`z\in P_i`$,
write $`N_{A/F}(z)=4\eta`$. The element $`\eta`$ is
totally positive and integral. Weighted arithmetic-geometric
mean and its positive integer norm give
```math
 \sum_jy_j|\sigma_j(z)|^2
 =4\sum_jy_j\sigma_j(\eta)
 \ge4dY N_{F/\mathbb Q}(\eta)^{1/d}\ge4dY.
 \tag{GC4}
```
This also applies to every nonzero difference of lattice points.
After multiplying the $`j`$-th complex coordinate by
$`\sqrt{y_j}`$, the real lattice has dimension $`2d`$ and
minimum at least $`\delta=2\sqrt{dY}`$.

Let $`N_i(r)`$ count nonzero points of length at most
$`\delta r`$. It is zero for $`r<1`$. Disjoint open balls
of radius $`\delta/2`$ around the counted points lie in the
ball of radius $`\delta(r+1/2)`$. Volume comparison gives
```math
                         N_i(r)\le(1+2r)^{2d}\quad(r\ge1).
```
Set $`a=8\pi Y`$. Absolute values and the layer-cake formula
now show
```math
 |\theta_{P_i,0}(\tau)-1|
 \le\int_1^\infty 2ad r e^{-ad r^2}(1+2r)^{2d}\,dr.
 \tag{GC5}
```
For $`a>2/3`$, put $`\lambda=2a-4/3>0`$. With
$`r=1+u`$, concavity gives
$`\log(1+2r)\le\log3+2u/3`$, while $`r^2\ge1+2u`$.
Integrating the resulting exponential majorant proves
```math
 |\theta_{P_i,0}-1|
 \le(9e^{-a})^d
       \left(\frac{2a}{\lambda}+\frac{2a}{d\lambda^2}\right).
```
If $`Y\ge1/8`$, then $`a\ge\pi>3`$. Both bracket terms
decrease with $`a`$ in this range. Their sum is at most its
value at $`a=3,d=1`$, namely $`153/98<8/5`$. Consequently
```math
 \begin{gathered}
 |\theta_{P_i,0}(\tau)-1|\le\varepsilon_d,
 \qquad |\theta_{\rm av,0}(\tau)-1|\le\varepsilon_d,
 \\ \varepsilon_d=\frac85(9e^{-\pi})^d,
 \qquad Y\ge\frac18.
 \end{gathered}
 \tag{GC6}
```
The second estimate uses probability averaging. Since $`\pi>3`$
and the exponential Taylor sum through degree eight gives
$`e^3>20`$, we have $`9e^{-\pi}<9/20`$. Thus
$`\varepsilon_d<18/25`$ for every $`d\ge1`$ and
$`|\theta_{\rm av,0}|>7/25`$ on this region.
The constants are independent of the field, discriminant, class
and real parts. Only the product of the heights is constrained;
the individual heights need not be bounded below.

## 3. The exact source-mass comparison that this supplies

Let $`f=H(\Phi)`$, $`\sigma=\|\Phi\|`$, and retain
the physical normalization of [OP10–OP12](one-period-inverse-energy.md#3-scalar-evaluation-and-the-inverse-identity).
On the original scalar component the unitary weight-one and
weight-two functions are
```math
 F_1(\tau)=\left(\prod_jy_j\right)^{1/2}f(\tau),\qquad
 Z(\tau)=\left(\prod_jy_j\right)
           f(\tau)\theta_{\rm av,0}(\tau)/\sigma.
```
For $`Y\ge Y_0\ge1/8`$, GC6 gives
```math
 |Z(\tau)|^2\ge
 Y_0^d(1-\varepsilon_d)^2|F_1(\tau)|^2/\sigma^2.
 \tag{GC7}
```
It may be integrated against the actual common Haar measure on
that region. To obtain a global lower norm one still needs its
actual quotient multiplicity and enough mass of this particular
binary function in the region. No such mass proportion is proved.

Arbitrary modular translates do not retain the zero auxiliary
indicator used in GC4. In the original finite modular compact
$`K`$, with probability Haar and unit literal tensor $`e`$,
the exact replacement for such an assertion is the frame identity
```math
 \int_K|\langle v,\rho(k)e\rangle|^2\,dk=\langle S_ev,v\rangle,
 \qquad S_ev=\int_K\langle v,\rho(k)e\rangle\rho(k)e\,dk.
 \tag{GC8}
```
Its kernel is the orthogonal complement of the actual cyclic
span. Positivity alone gives no uniform lower eigenvalue on
this span. In particular GC7 does not replace the physical
vector norm of the binary coefficient Riesz vector $`q`$ by a
scalar coefficient or a scalar band norm.

## 4. Cancel the packet and geometric factors before estimating

Write $`L_A=L_F(1,\eta_A)>0`$, $`R_3=N_F\mathfrak d_{A/F}`$,
and $`L=\log\beta`$. For the minimum-energy mean-period-two
source of MP, put $`N_* =\|\Omega_+(h_*)\|_{\rm prob}^2`$.
Its exact normalized overlap and energy are
```math
 \begin{gathered}
 \eta_{\rm av}=
 \frac{L^2\|q\|_{\rm phys}^2\|z_{\rm av}\|_{\rm phys}^2}{4c_+},
 \qquad c_+=2^dD_F\sqrt{R_3},
 \\ E_{{\rm av},\min}\le\|\mathcal A\|/\eta_{\rm av},\qquad
 \|\mathcal A\|\le D_F^{3\epsilon/2}K(\epsilon)^d
                         \exp(o_{B,\epsilon}(d)).
 \end{gathered}
 \tag{GC9}
```
The last bound is [DS8](dyadic-dilation-scalar-bound.md#4-product-estimate-on-the-unchanged-global-scalar-operator).
The explicit $`K(\epsilon)`$ is the one in DS8 and AL7;
it tends to one as $`\epsilon\downarrow0`$ after the
fixed-epsilon, growing-degree estimate.

Combine [AS12](maximal-order-auxiliary-source.md#4-exact-self-dual-finite-scale-and-physical-norm)
with the first line of [NT10](diagonal-auxiliary-plane-optimization.md#11-the-sharper-companion-discriminant-and-arithmetic-bound),
retaining $`R_3`$ and $`D_F`$. The AS source supplies the
factor $`4^{-d}`$ relative to NT. The actual rank bound
$`r_+\le16^d\exp(o_B(d))`$ and marked density
$`J_M\le\exp(o_B(d))`$ give
```math
 r_+\mathcal V_MN_*
 \le\frac{8\pi\rho_{\mathfrak m}}{\eta_{\rm av}}
    \left(\frac{C_HK(\epsilon)}{8\pi^3}\right)^d
    \sqrt{R_3}D_F^{-(1-3\epsilon)/2}
    \exp(o_{B,\epsilon}(d)).
 \tag{GC10}
```
Here $`C_H<820/3`$ is the unchanged binary coefficient
constant of EB. The literal source and geometric rank both
concern $`P=2O_A`$.

The [exact norm-one class formula HT3–HT4](auxiliary-norm-one-class-mass.md#2-exact-residue-and-regulator-conversion)
is
```math
 h_A=\frac{2^{1-t}w_A\sqrt{D_FR_3}}{(2\pi)^d}L_A,
 \qquad \nu_M=2w_A,
```
where $`t`$ counts finite places ramified in $`A/F`$.
Multiplying GC10 by $`\nu_M/h_A`$ cancels both
$`\sqrt{R_3}`$ and $`w_A`$ exactly:
```math
 \frac{\nu_M r_+\mathcal V_MN_*}{h_A}
 \le\frac{8\pi\rho_{\mathfrak m}2^t}{\eta_{\rm av}L_A}
    \left(\frac{C_HK(\epsilon)}{4\pi^2}\right)^d
    D_F^{-1+3\epsilon/2}\exp(o_{B,\epsilon}(d)).
 \tag{GC11}
```
Since $`t\le\#\{v:v\mid3\}=o_B(d)`$, its power of two
is subexponential. No lower bound for $`L_A`$ has been used.

## 5. The remaining coupled lower bound

Set $`\epsilon=10^{-6}`$ and
```math
 b_\epsilon=\frac{C_H}{4\pi^2\,58.6}
             K(\epsilon)58.6^{3\epsilon/2}.
```
The saved unconditional discriminant bound
$`D_F\ge58.6^d e^{-70}`$ turns GC11 into a constant times
$`\rho_{\mathfrak m}(\eta_{\rm av}L_A)^{-1}
b_\epsilon^d\exp(o(d))`$.
The exact margin [AL10](adjoint-value-discriminant-damping.md#5-an-explicit-small-epsilon-arithmetic-margin-and-the-remaining-gate)
implies $`8b_\epsilon<1`$: indeed
```math
 \frac{8b_\epsilon}
 {16\gamma_HK(\epsilon)58.6^{3\epsilon/2}}
 =\frac{4\pi}{\sqrt{3\cdot58.6}}<1,
 \qquad \gamma_H=\frac{C_H\sqrt3}{32\pi^3\sqrt{58.6}}.
```
The final inequality follows already from
$`16(22/7)^2<3(293/5)`$.

Thus a sufficient remaining target along a hypothetical Salem
sequence tending to one is
```math
                  \eta_{\rm av}L_F(1,\eta_A)
                         \ge8^{-d}\exp(-o(d)).
 \tag{GC12}
```
Such a sequence has unbounded degree by the saved fixed-degree
floor. GC12 would make GC11 tend to zero exponentially, whereas
the physical MP tube bound requires
```math
 \frac{\nu_M r_+\mathcal V_MN_*}{h_A}
       \ge\frac{4A_3(1)}{L},\qquad
 A_3(1)=2\pi\log\cosh1,\qquad 0\lt L\le1/10.
```
This proves the sufficient-condition implication, not GC12.
The class factor in GC1 and the constant term one show why the
same $`L_A`$ must be retained in the theta correlation. Neither
nonnegative auxiliary Fourier coefficients nor GC6 alone bounds
the actual product norm with its physical vector Riesz factor.
The Salem gap and the full reciprocal-signature objective remain open.

## Written-proof review

The GN coefficient and Eisenstein argument was fully read by its
three-flow author and the coordinating and tensor reviewers at
scratch SHA-256
`eb0ae5a8e8b90b7b0579442e0530cb147ba16114be4e4a3ed9e87cc21e56726f`.
The actual Nelson v3 Sections 5.6 and 5.12 were checked, including
probability Haar and the factor one half. The PB weighted packing,
layer-cake, height factors and finite-frame guard were fully read
by the same three researchers at
`ce143296a20d393097669a3202516caac4de47dab34283eb0016d269aa0f4d5a`.
The coupled arithmetic was independently recomputed by the tensor
author and coordinating reviewer at MCB draft
`b09ea0218be908e1ce51f0c4de4dda46c05f86197335cbc24e4139e9a948acd4`,
against the actual AS, NT, MP, HT and DS/AL normalizations.
The coordinating author and tensor reviewer then read the complete
integrated saved GC1–GC12 proof. The tensor reviewer reopened Nelson's
actual probability normalization and checked all seven local targets;
both passed the saved-file mathematical review. No numerical
experiment, uniform correlation estimate,
full conjecture resolution or Lean verification is claimed.
