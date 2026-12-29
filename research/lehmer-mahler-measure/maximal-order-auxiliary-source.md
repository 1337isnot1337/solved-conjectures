# The maximal-order auxiliary source and its remaining energy bound

**Reviewed research, 2026-12-01.** Keep the rational Salem space
$`W=(E,N_{E/F})\perp(A,N_{A/F})`$, with $`A=F(\sqrt{-3})`$,
and the original odd binary vector $`\Phi`$. Change the positive
auxiliary lattice to
```math
                              P=2O_A.
```
There is no binary norm-congruence cutoff. The literal finite vector
is $`\Psi_+=\phi_f\otimes1_{\widehat{2O_A}}`$. This note derives
its full-vector adjunction, actual Rallis scale, cyclic period and
remaining energy budget. Its geometric base is
$`K_M=\mathop{\mathrm{Stab}}_{SO(W)(\mathbb A_f)}
(\widehat{O_E\perp O_A})`$.

The [marked density](marked-spin-density.md#9-the-actual-subexponential-marked-density)
and [orbit rank for this literal support](maximal-auxiliary-orbit-rank.md#6-the-global-rank-theorem-and-its-construction-requirements)
give $`J_M\le\exp(o_B(d))`$ and $`r_+\le16^d\exp(o_B(d))`$.
Along a hypothetical Salem sequence tending to one, the remaining
sufficient estimate is an admissible cyclic source with
$`E_+(h)\le4^d\exp(o(d))`$. That energy estimate
is not proved here. The source and local zeta operator are new;
the cycle construction remains Salem-only.

## 1. Exact lattice covolume and a positive Poisson identity

Use [MO1](marked-spin-density.md#6-the-global-maximal-auxiliary-order):
$`D_A=D_F^2R_3`$ and
$`[O_A:O_F+I_3\sqrt{-3}]=2^d`$. Embed $`A`$ into
$`\mathbb C^d=\mathbb R^{2d}`$ with
$`q(x)=\sum_j|x_j|^2`$ and trace polar form
$`B(x,y)=2\mathop{\mathrm{Re}}\sum_jx_j\bar y_j`$.
Put $`\Lambda=2\sigma(O_A)`$. The trace determinant gives
```math
 \begin{aligned}
 \mathop{\mathrm{covol}}\sigma(O_A)&=2^{-d}\sqrt{D_A},
 \\ \mathop{\mathrm{covol}}\Lambda
      &=2^dD_F\sqrt{R_3}=:c_+,
 \\ |D_P|=\det(B|P)&=2^{4d}D_F^2R_3.
 \end{aligned}
 \tag{AS1}
```
Indeed the Euclidean Gram determinant multiplied by $`2^{2d}`$
is the trace-polar determinant, and multiplying the lattice by
two multiplies its covolume by $`2^{2d}`$. Here
$`D_P=P_B^\vee/P`$ is the full finite discriminant module for
the trace character. Also
```math
                         \tfrac12\Lambda\subset\Lambda_B^\vee,
 \tag{AS2}
```
because $`B(O_A,2O_A)=2\mathop{\mathrm{Tr}}_{A/\mathbb Q}
(x\bar y)`$ is integral. No corresponding assertion for the
unscaled maximal order is assumed.

Let $`\Theta_P`$ be the full orthonormal-coset vector of
holomorphic parallel weight one, with components
```math
 \theta_\lambda(\tau)
   =\sum_{x\in\lambda+P}
      \exp\!\left(2\pi i\sum_j\tau_j|x_j|^2\right).
```
Set
$`Y=\mathop{\mathrm{diag}}(v_1,v_1,\ldots,v_d,v_d)`$
and $`U=\mathop{\mathrm{diag}}(u_1,u_1,\ldots,u_d,u_d)`$.
Expand the squared vector norm and write
$`\ell=x-y\in\Lambda`$, $`z=(x+y)/2`$. By AS2, for each
$`\ell`$ the variable $`z`$ ranges over all
$`\Lambda_B^\vee`$. Consequently
```math
 \|\Theta_P(\tau)\|^2
  =\sum_{\ell\in\Lambda}e^{-\pi\ell^{\mathsf t}Y\ell}
       \sum_{z\in\Lambda_B^\vee}
          e^{-4\pi z^{\mathsf t}Yz+4\pi i z^{\mathsf t}U\ell}.
```
The Euclidean dual of $`\Lambda_B^\vee`$ is $`2\Lambda`$.
Poisson summation has reciprocal covolume $`2^{2d}c_+`$
and Fourier Gaussian factor
$`2^{-2d}(\det Y)^{-1/2}`$. Thus, with independent variables,
```math
 \|\Theta_P(\tau)\|^2
 =c_+\left(\prod_jv_j\right)^{-1}
   \sum_{\ell,w\in\Lambda}
       \exp\!\left[-\pi\left(
           \ell^{\mathsf t}Y\ell
           +(w-U\ell)^{\mathsf t}Y^{-1}(w-U\ell)\right)\right].
 \tag{AS3}
```
All sums converge absolutely at positive heights. Retaining
$`\ell=w=0`$ gives
```math
                     \left(\prod_jv_j\right)\|\Theta_P(\tau)\|^2
                              \ge c_+.
```
This is the [independent-variable Poisson calculation](hilbert-km-curve-adjunction.md#2-a-positive-identity-in-independent-modular-variables)
in real rank $`2d`$, with AS2 proved for this lattice.
The complete coset vector is essential.

## 2. Physical holomorphic source and its adjoint

Use the same physical full-group Hilbert Petersson measure as
[NT](diagonal-auxiliary-plane-optimization.md#9-the-complete-theta-vector-and-its-exact-lower-bound)
and [QA](quaternary-km-norm-and-volume.md#1-the-actual-new-space-and-auxiliary-adjunction).
Let $`S_1`$ be the original weight-one evaluation-dual binary
cusp space, and $`S_{2,+}`$ the honest parallel-weight-two
cusp space of the tensor type $`U_E\otimes E_P`$. The
positive rank-two Weil type is honest, so it introduces no
genuine central factor. Define
```math
                              T_+f=f\otimes\Theta_P.
```
The fixed-input cusp-decay argument in HA proves that this
maps cusp forms to cusp forms at the actual finite type.
Both norms use the full type and physical base. By AS3,
```math
                 T_+^*T_+\ge c_+I=2^dD_F\sqrt{R_3}\,I.
 \tag{AS4}
```
For every $`f\in S_1`$, the minimum-source-norm adjoint
solution is
```math
 h_f=T_+(T_+^*T_+)^{-1}f,\qquad
 T_+^*h_f=f,\qquad \|h_f\|^2\le c_+^{-1}\|f\|^2.
 \tag{AS5}
```
This changes the source from NT. Its finite coefficient
dimension, local representations and zeta matrices cannot
be identified with the old ones solely from equality of
the rational quadratic spaces.

## 3. Literal pullback and a cyclic period-two source

The real KM one-form and rational space are those of
[QA4–QA7](quaternary-km-norm-and-volume.md#2-literal-closed-one-form-pullback-and-period-two).
Restriction to the $`E`$-axis kills both auxiliary boost
coefficients and factors the kernel into the binary odd
kernel and the positive Gaussian on $`A`$. The finite
vector is a literal tensor product. Hence
```math
 \iota^*\Theta_W=\Theta_E\otimes\Theta_P,\qquad
 \int_\gamma\Omega_+(h)
       =L_*\langle T_+H_1,h\rangle_{\rm phys}.
 \tag{AS6}
```
Products are linear in the first slot; the lift and this
period are antilinear in $`h`$. Every $`h`$ with
$`T_+^*h=q=Q_\Phi`$ has period two. The original binary
leading coefficient is still $`2/L_*`$, since $`\Phi`$
has not changed.

The finite orthogonal scalar fixer is the actual fixer of
the new contracted source. It contains $`\beta`$, by
commutation of the modular and orthogonal actions. No
equality with the old NT fixer is assumed.

In the orthonormal coefficient module put
$`\Psi_+=\Phi\otimes e_0^P`$, of abstract norm
$`\|\Phi\|`$. Let $`q_+`$ be its Hilbert-index-one
Fourier Riesz vector in $`S_{2,+}`$. That functional
is bounded at each fixed input, for instance by the
physical band argument with the weight-two height integral.
For every $`f\in S_1`$,
```math
                       a_{T_+f}(\Psi_+,1)=a_f(\Phi,1).
 \tag{AS7}
```
A contribution has $`\xi+N_{A/F}(z)=1`$, with
$`\xi\gg0`$ and $`z\in2O_A`$. If $`z\ne0`$, write
$`z=2w`$. The totally positive algebraic integer
$`N(w)`$ has trace at least $`d`$, so
$`\mathop{\mathrm{Tr}}N(z)\ge4d`$. This contradicts
$`\mathop{\mathrm{Tr}}\xi>0`$ and
$`\mathop{\mathrm{Tr}}1=d`$. Thus $`z=0`$, whose
theta coefficient is one. Therefore
```math
 \begin{gathered}
 T_+^*q_+=q,\qquad q_+\in V_+=P_{C_+}S_{2,+},
 \\ C_+=\mathop{\mathrm{span}}\rho\bigl(SL_2(\widehat O_F)\bigr)\Psi_+.
 \end{gathered}
 \tag{AS8}
```
The coefficient functional kills $`C_+^\perp`$, giving
the cyclic assertion in the evaluation-dual convention.
Thus an admissible cyclic source of period two exists
without an inverse-Gram lower bound.

For the later rank and tube argument one may minimize
energy under the single period-two constraint. The
stronger equation $`T_+^*h=q`$ is not required there.
No quantitative energy estimate follows from AS8.

## 4. Exact self-dual finite scale and physical norm

Self-dual additive measure on $`P`$ has finite product
```math
 \mathop{\mathrm{vol}}\nolimits_f(\widehat P)
       =|D_P|^{-1/2}=2^{-2d}D_F^{-1}R_3^{-1/2}.
 \tag{AS9}
```
This is half the NT auxiliary mass per real place: the
old $`O_F\perp I_3`$ lattice has mass
$`2^{-d}D_F^{-1}R_3^{-1/2}`$. At a relatively unramified
dyadic place, the literal indicator's squared $`L^2`$-norm
ratio is $`q^{-e}`$, where $`e=v(2)`$. This is the volume
ratio, not its square.

The binary embedding scale remains
$`1/(M_{\mathfrak m}\sqrt{D_E})`$. Hence the squared
isometric finite embedding scalar is
```math
             a_+=\frac{1}
              {2^{2d}D_F\sqrt{R_3}\sqrt{D_E}M_{\mathfrak m}}.
 \tag{AS10}
```
The [GQT range, real integral and good denominator](quaternary-km-norm-and-volume.md#3-the-exact-rallis-range-and-character)
are unchanged: the same $`W`$ and real KM kernel give
$`\chi_W`$, the real factor $`\pi^{d-1}`$ and denominator
$`\zeta_F(2)L_F(2,\chi_W)`$.

Let $`\mathcal R_+`$ denote the actual finite global
positive quadratic form on $`S_{2,+}`$. It includes the
new source, local matrices and global multiplicities.
The same physical-to-adelic source factor $`1/2`$ and
lift factor two give
```math
 N_+(h):=\|\Omega_+(h)\|_{SO,{\rm prob}}^2
       =2\pi^{d-1}a_+\langle\mathcal R_+h,h\rangle_{\rm phys}.
 \tag{AS11}
```
The target is the entire $`SO`$ probability quotient
before marked disintegration. No local factor is assumed
separately positive, and no old Rallis spectral estimate
is transferred to $`\mathcal R_+`$.

For any cyclic $`h`$ of period two define the exact
dimensionless energy
```math
 E_+(h)=
  \frac{c_+\langle\mathcal R_+h,h\rangle_{\rm phys}}
       {\|q\|_{\rm phys}^2}.
```
The original binary Riesz bound is unchanged:
```math
 \|q\|_{\rm phys}^2\le
    \|\Phi\|^2D_F^{-1/2}C_H^d,\qquad
 \|\Phi\|^2=M_{\mathfrak m}\rho_{\mathfrak m}.
```
Substitute AS4 and AS10 in AS11:
```math
 N_+(h)\le
  4^{-d}\left(\frac{\pi}{2}\right)^{d-1}
       \frac{\rho_{\mathfrak m}C_H^d E_+(h)}
            {R_3D_F^{5/2}\sqrt{D_E}}.
 \tag{AS12}
```
There are two independent factors $`2^{-d}`$ relative
to NT: the larger Poisson lower constant and the smaller
self-dual indicator mass. The real Haar, source physical
measure and marked target mass have not been rescaled.
No comparison $`E_+(h)\le E_{\rm old}(h)`$, or any
bound for $`E_+`$, is asserted.

## 5. Base geometry, rank and the remaining allowance

Use the maximal auxiliary-order compact from
[MO7–MO9](marked-spin-density.md#9-the-actual-subexponential-marked-density).
Its actual marked density and full axis-normalizer degree satisfy
```math
 J_M=\frac{\mathcal V_M}{V_{\max}}
       \le R_E^7=\exp(o_B(d)),\qquad \nu_M\le16d^2.
```
The group need not fix $`\Psi_+`$ pointwise. Apply the
compact orbit-frame construction to its actual finite
orbit. It retains $`\beta`$-fixed evaluation and the
original probability norm in AS11. Put
```math
                   r_+=\dim\mathop{\mathrm{span}}\sigma(K_M)\Psi_+.
```
The commuting-action quotient in
[QL2](quaternary-cyclic-orbit-collar.md#2-a-single-schwartz-quotient-bounds-the-realized-orbit-rank)
bounds the realized form rank by $`r_+`$ for every
$`h\in V_+`$, with no coefficient-dimension factor.
For $`0<L_*\le1/10`$, the actual period-two tube gives
```math
                L_*\ge
          \frac{4A_3(1)}{\nu_M r_+\mathcal V_MN_+(h)}.
```
Multiply AS12 by the
[maximal-volume arithmetic envelope](diagonal-auxiliary-plane-optimization.md#11-the-sharper-companion-discriminant-and-arithmetic-bound):
```math
 \begin{gathered}
 r_+\mathcal V_MN_+(h)
   \le8\pi e^{35}\rho_{\mathfrak m}
       \bigl[r_+J_ME_+(h)\bigr]
       \left(\frac{\gamma_H}{4}\right)^d\exp(o_B(d)),
 \\ \gamma_H=\frac{C_H\sqrt3}{32\pi^3\sqrt{58.6}}.
 \end{gathered}
 \tag{AS13}
```
For the [elliptic-band coefficient constant](elliptic-hilbert-band.md#5-the-same-coefficient-source-and-the-stronger-sufficient-budget),
$`C_H<820/3`$ and $`\gamma_H<1/16`$. The new arithmetic
base is therefore strictly below $`1/64`$.

The separately proved
[MR rank theorem](maximal-auxiliary-orbit-rank.md#6-the-global-rank-theorem-and-its-construction-requirements)
applies to this literal vector and gives
$`r_+\le16^d\exp(o_B(d))`$. Consider now a hypothetical
sequence of Salem numbers tending to one. It eventually
lies below any fixed ceiling $`1<B_0\le e^{1/10}`$.
The remaining sufficient estimate along such a sequence is
```math
 \text{there exists }h\in V_+\text{ with }
       \int_\gamma\Omega_+(h)=2
       \quad\text{and}\quad
       E_+(h)\le4^d\exp(o(d)).
 \tag{AS14}
```
Together with MO7, the polynomial $`\nu_M`$ and
$`16\gamma_H<1`$, AS14 would exclude that sequence.
No energy bound uniform over every arbitrary Mahler
ceiling is required or asserted. Such a near-one sequence
has degrees tending to infinity; fixed-degree non-torsion
units have the
[saved positive floor](complete-dyadic-rallis-gap.md#7-the-bounded-degree-scope).
The period lower bound would then contradict exponential
decay of the displayed volume-times-energy bound.

AS14 is unproved. The Rallis form changed with $`P`$,
and cyclic solvability is not a quantitative inverse or
energy estimate. No norm-one cutoff or alteration of the
binary CT character was used. This note supplies the exact
source and physical-measure interface for the separately
proved density and rank statements. The all-reciprocal
goal still needs a higher-signature cycle and a bound
controlling a short unit direction.

## Written-proof review

The tensor researcher wrote and read the complete AS1–AS14
proof. The coordinating, five-flow and three-flow researchers
independently read all of it and passed the mathematical
argument, checking the independent-height Poisson sum,
literal pullback and zero-branch coefficient, self-dual
mass, physical factor two, and the two separate exponential
gains. These reviews reopened the saved HA, QA and NT
interfaces; the new density and rank enter only with
their stated source and geometry. The author, coordinating
reviewer and three-flow reviewer then read the complete
saved proof and passed its final mathematical review,
including the near-one scope and marked-density upper-bound
precision. The coordinating and three-flow reviewers also
read the joint navigation. No new external theorem, formal
verification or numerical test is claimed.
