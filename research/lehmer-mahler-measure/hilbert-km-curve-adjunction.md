# Hilbert auxiliary adjunction and an actual ternary-curve period target

**Partial research (2026-12-01).** The actual odd Salem source admits
a positive auxiliary adjunction entirely on the Hilbert modular
quotient. It preserves every compact torus period, decreases the
holomorphic source norm by $`D_F^{-1/4}`$, and produces a closed
one-form directly on the actual compact ternary curve. A separate
coefficient bound has no modular-index or lattice-shape loss.

For $`L_*\le1/10`$, the actual primitive axis has an embedded
radius-one tube. The resulting period lower bound retains only the
actual marked curve-lift operator norm as an unestimated input.
No diagonal restriction is taken, and no stable-range norm formula
is assigned to the ternary boundary case. The uniform Mahler gap
remains open.

## 1. Actual source and a common Hilbert measure

Let $`F`$ be totally real of degree $`d\ge2`$, and let $`E/F`$
be the saved Salem extension. Its primary norm form has signature
$`(1,1)`$; at every other real place it is positive definite.
Use the [actual odd finite vector CT7](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector),
its finite torus fixer $`K_T^\chi`$, and the positive primitive
unit $`\beta`$, with $`L_*=\log\beta`$. The torus Haar and component
conventions are those of [HF1--HF14](hilbert-odd-torus-coefficients.md).
Put
```math
 A_F=(F,Q_A(u)=u^2),\qquad
 W_F=(E,N_{E/F})\perp(F,u^2).
 \tag{HA1}
```
The auxiliary integral lattice is $`O_F`$. The ternary space
$`W_F`$ has signature $`(2,1)`$ at the primary place and
$`(3,0)`$ at every other real place. It is anisotropic over
$`F`$: a rational isotropic vector would be zero at a definite
embedding. Thus its arithmetic special-orthogonal quotients are
compact curves at every fixed finite level.

Take $`K_E`$ to be the full compact line fixer of $`\phi_f`$
inside $`SL_2(\widehat O_F)`$ under the binary Weil representation.
Let $`\Gamma\subset SL_2(O_F)`$ be its congruence group and
$`\eta_E`$ the actual unitary multiplier of the theta kernel.
Every upper unipotent $`T_b`$, $`b\in O_F`$, fixes $`\phi_f`$:
its relative norm is integral on its support. Hence
$`T_b\in\Gamma`$ and $`\eta_E(T_b)=1`$. The central $`-I`$
belongs to the line fixer with its compatible character.

The torus action commutes with the Weil action. The same group
and multiplier therefore work for every finite translate
$`\phi_a(x)=\phi_f(a^{-1}x)`$ in the actual positive packet.

For $`\boldsymbol\tau=(u_j+iv_j)_{j=0}^{d-1}\in\mathbb H^d`$,
write
```math
 d\mu_H=\prod_j\frac{du_j\,dv_j}{v_j^2},\qquad
 d\nu_\Gamma=c_\Gamma\,d\mu_H,\qquad c_\Gamma>0.
 \tag{HA2}
```
Use the same $`c_\Gamma`$ in both source spaces and all adjoints.
The choice $`c_\Gamma=1`$ gives physical Hilbert Petersson measure;
division by the physical quotient volume gives probability.
Both choices obey the identities below. Multiplying the common
measure by a constant multiplies every lift and every squared
source norm by that constant. A geometric operator bound must be
converted accordingly. No field discriminant, level volume or
finite compact mass is omitted.

## 2. A positive identity in independent modular variables

Embed $`O_F`$ as the Euclidean lattice $`\Lambda\subset\mathbb R^d`$,
of covolume $`\sqrt{D_F}`$. For the trace bilinear form
$`2\mathop{\mathrm{Tr}}(xy)`$,
```math
 \Lambda_B^\vee=\tfrac12\Lambda^*,\qquad
 (\Lambda_B^\vee)^*=2\Lambda,\qquad
 \tfrac12\Lambda\subset\Lambda_B^\vee.
 \tag{HA3}
```
The last inclusion follows from integral traces of products in
$`O_F`$. Give $`A_A=\Lambda_B^\vee/\Lambda`$ its orthonormal
coset basis, and define the complete auxiliary vector by
```math
 \Theta_{A,\mu}(\boldsymbol\tau)
   =\sum_{x\in\mu+\Lambda}
       \exp\!\left(2\pi i\sum_j\tau_jx_j^2\right),
 \qquad \mu\in A_A.
```
It is holomorphic of Hilbert weight $`(1/2,\ldots,1/2)`$, with
its actual unitary finite Weil type $`\sigma_A`$ on the compatible
global metaplectic pullback.

The finite coset-indicator space is stable under
$`SL_2(\widehat O_F)`$. Upper unipotents preserve it because
$`2x`$ lies in the trace dual, and Fourier inversion exchanges
the lattice and its trace-bilinear dual. These generators give
the orthonormal discriminant norm, up to the common self-dual
covolume scalar. The global metaplectic cover is used, not an
unrestricted product of local central fibers.

Set $`Y=\mathop{\mathrm{diag}}(v_j)`$ and
$`U=\mathop{\mathrm{diag}}(u_j)`$. Expand the squared vector norm
and put $`\ell=x-y`$, $`z=(x+y)/2`$. By HA3, for each
$`\ell\in\Lambda`$, the variable $`z`$ ranges over all of
$`\Lambda_B^\vee`$. Thus
```math
 \|\Theta_A(\boldsymbol\tau)\|^2
 =\sum_{\ell\in\Lambda}e^{-\pi\ell^tY\ell}
       \sum_{z\in\Lambda_B^\vee}
             e^{-4\pi z^tYz}e^{4\pi iz^tU\ell}.
```
Poisson summation on $`z`$ has reciprocal covolume
$`2^d\sqrt{D_F}`$, Fourier Gaussian factor
$`2^{-d}(\det Y)^{-1/2}`$, and dual frequencies
$`2w`$, $`w\in\Lambda`$. Hence
```math
 \boxed{\displaystyle
 \|\Theta_A(\boldsymbol\tau)\|^2
 =\sqrt{D_F}(\det Y)^{-1/2}
   \sum_{\ell,w\in\Lambda}
     \exp\!\left[-\pi\left(
       \ell^tY\ell+(w-U\ell)^tY^{-1}(w-U\ell)\right)\right].}
 \tag{HA4}
```
All rearrangements converge absolutely for positive diagonal
$`Y`$. Retaining $`(\ell,w)=(0,0)`$ gives
```math
 w_A(\boldsymbol\tau)
 :=\left(\prod_jv_j\right)^{1/2}
                    \|\Theta_A(\boldsymbol\tau)\|^2
 \ge\sqrt{D_F}.
 \tag{HA5}
```
This proves the independent-variable version of
[AC3--AC4](positive-auxiliary-theta-contraction.md#2-a-positive-identity-throughout-the-upper-half-plane).
No imaginary parts are required to coincide, and no individual
theta component replaces the complete vector.

## 3. The holomorphic adjoint solution

Use the fixed-level cusp spaces
```math
 \begin{aligned}
 S_E&=S_{(1,\ldots,1)}(\Gamma,\eta_E),
 \\ S_W&=S_{(3/2,\ldots,3/2)}
            (\widetilde\Gamma,\eta_E\otimes\sigma_A).
 \end{aligned}
 \tag{HA6}
```
The second is vector-valued and genuine where required. Its
Petersson norm uses the same physical base
$`\Gamma\backslash\mathbb H^d`$ and compatible central character.
There is no additional central-fiber factor two.
All source products are linear in the first slot:
```math
 \langle f,g\rangle_{\boldsymbol k}
   =\int_{\Gamma\backslash\mathbb H^d}
       \langle f(\boldsymbol\tau),g(\boldsymbol\tau)\rangle
                 \prod_jv_j^{k_j}\,d\nu_\Gamma.
```

Multiplication by the full auxiliary vector defines
$`T:S_E\to S_W`$, $`Tg=g\otimes\Theta_A`$. It preserves
cuspidality. At each Hilbert cusp the theta factor has polynomial
growth on a Siegel set, while the cusp factor decreases
exponentially. Ratios of the imaginary parts can be reduced by
the fixed unit lattice; positive Fourier indices also satisfy
```math
 \sum_jv_j\eta_j\ge d\left(\prod_jv_j\eta_j\right)^{1/d}.
```
Support denominators are fixed. No field-uniform reduction constant
is needed for this domain assertion.

The source spaces are finite-dimensional at the specified field
and level. HA5 implies
```math
 \begin{aligned}
 \|Tg\|_W^2
 &=\int |g|^2\left(\prod_jv_j\right)w_A\,d\nu_\Gamma
       \ge\sqrt{D_F}\|g\|_E^2,
 \\ T^*T&\ge\sqrt{D_F}\,I.
 \end{aligned}
 \tag{HA7}
```
For $`f\in S_E`$, set $`g_f=(T^*T)^{-1}f`$ and
$`h_f=Tg_f`$. Then
```math
 T^*h_f=f,\qquad
 \|h_f\|_W^2
   =\langle(T^*T)^{-1}f,f\rangle_E
   \le D_F^{-1/2}\|f\|_E^2.
 \tag{HA8}
```
This is the minimum-norm holomorphic solution of $`T^*h=f`$:
any other solution differs from $`h_f\in\mathop{\mathrm{ran}}T`$
by an element of $`\ker T^*=(\mathop{\mathrm{ran}}T)^\perp`$.
The zero source space is harmless. Rescaling both source measures
by the same constant leaves $`h_f`$ unchanged.
This adjoint acts between holomorphic Petersson spaces.

## 4. Literal Hilbert KM pullback

Use the local BF formula source-checked in
[KD5](km-compact-cycle-adjunction.md#3-literal-one-form-factorization):
in $`B`$-orthonormal positive coordinates and a unit boost coframe,
```math
 \varphi_{\rm KM}
   =\sqrt2\sum_i x_i e^{-\pi|x|^2}\omega_i.
```
At the primary binary place its axis coefficient is
$`(x_++x_-)e^{-\pi(x_+^2+x_-^2)}dt`$. Modular scaling gives
exactly the $`\sqrt{v_0}`$ factor in
[HF3](hilbert-odd-torus-coefficients.md#2-the-hilbert-kernel-and-its-orbital-integrals).
Its weight is one. At the other real places the binary factor is
$`e^{-2\pi|x_j|^2}`$, also of weight one.

The ternary primary KM form has two positive coordinates. Pullback
to the $`E`$-axis kills the auxiliary boost. The remaining
one-form is the same unit-speed $`dt`$, and its Gaussian factors
as the binary Gaussian times $`e^{-2\pi t_0^2}`$, where
$`t_j`$ denotes the auxiliary real coordinate. At the other
real places the positive ternary Gaussian factors in the same way,
with auxiliary factor $`e^{-2\pi t_j^2}`$. This gives parallel
weight $`3/2`$ with no new scalar.

For a finite component $`a`$, use the coefficient family
$`\phi_a\otimes e_\mu`$, $`\mu\in A_A`$.
Let $`\Theta_{E,a}`$ be the binary Hilbert KM one-form on its
real axis, and $`\Theta_{W,a}`$ the ternary Hilbert KM one-form,
valued in the auxiliary coefficient space. With $`\iota`$ the
axis embedding,
```math
 \iota^*\Theta_{W,a}(\boldsymbol\tau)
       =\Theta_{E,a}(\boldsymbol\tau)\otimes
                                      \Theta_A(\boldsymbol\tau).
 \tag{HA9}
```
Every modular variable remains independent. This factorization
does not pass through rational diagonal restriction.

## 5. Every actual compact period is preserved

Define the Hilbert positive-component series
```math
 H_a(\boldsymbol\tau)
       =\frac1{L_*}\int_{C_a}\Theta_{E,a}(\boldsymbol\tau).
```
The compact real torus phases have probability mass one.
Realize the component on the fixed axis with finite vector
$`\phi_a`$; the label does not translate it a second time.
Its diagonal restriction is the saved scalar $`H_a`$, but no
such restriction is used here.

The HF3--HF5 calculation applies before restriction. A
positive-primary orbit integrates to its sign times
$`e^{2\pi i\sum_j\eta_j\tau_j}`$; a negative-primary orbit is an
odd hyperbolic-sine integral and vanishes. The zero term vanishes.
At each Hilbert cusp the transformed finite vector is still
$`\beta`$-invariant and has fixed fractional-lattice support.
Surviving totally positive norm indices have norm bounded away
from zero, so the Siegel-set estimate in Section 3 gives cusp
decay. Thus $`H_a\in S_E`$. The principal series has coefficient
$`2/L_*`$ at the Hilbert index $`\eta=1`$.

With the common measure HA2, define the antilinear lift
```math
 \Omega_{W,a}(h)
  =\int_{\Gamma\backslash\mathbb H^d}
        \langle\Theta_{W,a}(\boldsymbol\tau),h(\boldsymbol\tau)\rangle
             \left(\prod_jv_j\right)^{3/2}d\nu_\Gamma.
 \tag{HA10}
```
Define $`\Omega_{E,a}(f)`$ using $`\Theta_{E,a}\overline f`$
and weight $`\prod_jv_j`$. The pairing leaves a scalar one-form.
At fixed level the ternary quotient is compact. Its theta kernels
and fixed derivatives have uniformly polynomial cusp growth on
the Hilbert Siegel sets; cusp sources give locally smooth
convergence. Closedness, compact-cycle integration and Fubini
follow. On the $`E`$-axis only a compact fundamental segment
is needed for the same argument.

Consequently HA9 and HA8 give
```math
 \begin{aligned}
 \frac1{L_*}\int_{C_a}\iota^*\Omega_{W,a}(h_f)
 &=\langle TH_a,h_f\rangle_W
 \\ &=\langle H_a,T^*h_f\rangle_E
   =\langle H_a,f\rangle_E
   =\frac1{L_*}\int_{C_a}\Omega_{E,a}(f).
 \end{aligned}
 \tag{HA11}
```
All expressions are antilinear in $`f`$. The same $`h_f`$
works for every actual component. Every finite weighted sum
is therefore retained, with exactly the
[HF probability factor](hilbert-odd-torus-coefficients.md#4-positive-components-and-their-exact-factor-two)
$`1/(2h_T)`$ when selected. The principal positive component
remains separately normalized by $`1/L_*`$.

## 6. Actual finite descent and the boundary norm

The coefficient family $`\phi_a\otimes e_\mu`$ lies in a
finite-dimensional Schwartz space from a fixed fractional lattice
in $`W_F(\mathbb A_f)`$. Intersect its pointwise stabilizer in
$`SO(W_F)(\mathbb A_f)`$ with the compact stabilizer of
$`\widehat O_E\perp\widehat O_F`$. This gives an actual open
compact $`K_{W,a}`$ fixing every coefficient.

Every element of $`K_T^\chi`$, acting trivially on the auxiliary
line, fixes this family. The positive rational unit $`\beta`$
does too. For finitely many packet components one can use their
actual conjugate fixers or their intersection. These operations
retain those torus elements; their index and area are not bounded.
Thus HA10 descends to a scalar closed one-form on the actual
compact ternary arithmetic curve. Its metric is the same
curvature-minus-one boost metric as in KD.

If an operator bound at these exact choices is
```math
 \|\Omega_{W,a}(h)\|_{X_a,\mathrm{phys}}^2\le C_W\|h\|_W^2,
```
the constructed source satisfies
```math
 \|\Omega_{W,a}(h_f)\|_{X_a,\mathrm{phys}}^2
                    \le C_WD_F^{-1/2}\|f\|_E^2.
 \tag{HA12}
```
This is the ternary lift itself. No norm of a larger rational
ambient lift is substituted for its curve norm.

[FD1--FD9](anisotropic-ternary-doubling.md#3-the-anisotropic-genus-two-constant)
provide the full-adelic probability interface. The $`SO_3`$ and
$`O_3`$ pairings agree; [GQT Theorem 7.1](https://arxiv.org/pdf/1207.4709v3),
January 21, 2014 version, printed p. 33, gives
$`E_F^{(2)}(0)=2I_{\rm probability}`$ for
$`n=2,m=3,r=0`$. The primary KM contraction can be inserted as
a Schwartz pair, but its central quadratic form is not estimated
here. This Eisenstein value is holomorphic, though its defining
series need not converge absolutely.

The actual GQT norm ranges on printed pp. 51--54 were also read.
Theorem 11.4 assumes $`s_{m,n}>0`$ and cannot simply be applied
at the present $`s=0`$. The stable-range KA norm and its real
constants are not transferred to HA12.

FD's later identification of primary components using
$`r=m_{-1}\oplus1`$ belonged to its old scalar source.
The odd $`\phi_f`$ changes sign under that finite action.
Conversion from full adelic probability to physical curve norms
must retain the present real-component and finite-coset masses.
No individual-component equality is asserted.

## 7. A coefficient source with core period two

Let $`Q_1`$ be the Petersson Riesz vector for the Hilbert
coefficient at $`\eta=1`$:
```math
 a_g(1)=\langle g,Q_1\rangle_E\qquad(g\in S_E).
```
This exists in the actual finite-dimensional cusp space; no
absolutely convergent weight-one Poincare series is asserted.
The coefficient is defined using the translations $`T_b`$,
$`b\in O_F`$, with trivial multiplier. Since
$`a_{H_1}(1)=2/L_*`$, the vector $`Q_1`$ is nonzero.

Applying HA11 to $`f=Q_1`$ on the principal component gives
the closed form $`\omega_1=\Omega_{W,1}(h_{Q_1})`$ with
```math
 \int_\gamma\omega_1=2,\qquad
 \|\omega_1\|_{X_1,\mathrm{phys}}^2
       \le C_WD_F^{-1/2}\|Q_1\|_E^2.
 \tag{HA13}
```
There is no packet-class factor. The core is parametrized for
length $`L_*`$, with winding retained as in TU. The
[closed one-form tube bound](closed-one-form-period-tubes.md#2-actual-quotient-multiplicity)
in dimension two gives, for actual multiplicity $`M_R`$,
```math
 L_*\ge
   \frac{4A_2(R)\sqrt{D_F}}{M_RC_W\|Q_1\|_E^2},
 \qquad
 A_2(R)=2\int_0^R\frac{dr}{\cosh r}.
 \tag{HA14}
```
The next section bounds the coefficient-functional norm in this
formula independently of the modular index.

## 8. A Hilbert band with uniformly bounded orbit multiplicity

Use physical source measure in this section. The argument applies
to any finite-index congruence subgroup of $`SL_2(O_F)`$
containing every $`T_b`$, with a unitary scalar multiplier
trivial on those translations. These are precisely the properties
of the source group selected in Section 1.

Choose a half-open fundamental parallelepiped
$`P\subset\mathbb R^d`$ for $`\sigma(O_F)`$.
Its volume is $`\sqrt{D_F}`$. Set
```math
 a=\frac1{8\pi},\qquad b=\frac1{2\pi},\qquad
 \mathcal B_F=P\times[a,b]^d,\qquad
 j_1=\int_a^b e^{-4\pi v}\frac{dv}{v}>0.
 \tag{HB2}
```
For a parallel-weight-one cusp form $`f`$,
```math
 \|f\|_{\rm phys}^2
  =\int_{\Gamma\backslash\mathbb H^d}
                |f|^2\left(\prod_jv_j\right)d\mu_H.
 \tag{HB1}
```
The translation Fourier frequencies belong to the codifferent.
Parseval at a fixed height gives
```math
 \int_P|f(u+iv)|^2\,du
   \ge\sqrt{D_F}|a_f(1)|^2e^{-4\pi\sum_jv_j}.
```
Integrate against $`\prod_jdv_j/v_j`$. The heights are bounded
away from zero, and Tonelli applies to the nonnegative
squared-coefficient sum. Thus
```math
 \int_{\mathcal B_F}|f|^2
                      \left(\prod_jv_j\right)d\mu_H
       \ge\sqrt{D_F}\,j_1^d|a_f(1)|^2.
 \tag{HB3}
```
No estimate on another coefficient or on the shape of $`P`$
has been used.

Fix $`z=(x_j+iy_j)\in\mathcal B_F`$. If
$`\gamma z\in\mathcal B_F`$ for
$`\gamma\in SL_2(O_F)`$ with lower row $`(c,e)`$, then
```math
 \begin{aligned}
 |\sigma_j(c)z_j+\sigma_j(e)|^2
      &=\frac{y_j}{\mathop{\mathrm{Im}}(\gamma z)_j}
                                      \le\frac{y_j}{a},
 \\ |\sigma_j(c)|&\le\frac1{\sqrt{ay_j}}\le8\pi,
 \\ |\sigma_j(c)x_j+\sigma_j(e)|&\le\sqrt{b/a}=2.
 \end{aligned}
 \tag{HB4}
```
Any axis-parallel box with every side strictly less than one
contains at most one point of $`\sigma(O_F)`$. Otherwise a
nonzero difference would be an algebraic integer with all
conjugates of absolute value less than one, contradicting
its nonzero integer norm.

Partition $`[-8\pi,8\pi]^d`$ into $`51^d`$ boxes of side
$`16\pi/51<1`$. There are at most $`51^d`$ values of $`c`$.
For each fixed $`c`$, the final inequalities in HB4 put
$`\sigma(e)`$ in a translated box of side four. Partition it
into $`5^d`$ boxes of side $`4/5<1`$. There are at most
$`5^d`$ possible $`e`$, independent of $`x`$ and of
the shape of $`P`$.

For a fixed unimodular lower row, two upper rows differ by
$`\lambda(c,e)`$ with $`\lambda\in O_F`$. This needs no PID
hypothesis. Fix one upper row $`(a_0,b_0)`$, so
$`a_0e-b_0c=1`$. For a difference
$`(\Delta a,\Delta b)=\lambda(c,e)`$ over $`F`$,
```math
 \lambda=a_0\Delta b-b_0\Delta a\in O_F.
```
The images of $`z`$ differ by translation by
$`\sigma(\lambda)`$. At most one upper row gives a real
image in $`P`$.

Every $`SL_2(O_F)`$ orbit therefore meets $`\mathcal B_F`$
at most $`255^d`$ times. Counting matrices only increases
the bound, so central or elliptic identifications do not affect
it. The bound holds for every subgroup $`\Gamma`$ in question.
Integrating the invariant nonnegative density yields
```math
 \int_{\mathcal B_F}|f|^2\left(\prod_jv_j\right)d\mu_H
       \le255^d\|f\|_{\rm phys}^2.
 \tag{HB5}
```
This is ordinary physical quotient measure, with no extra
central division or modular-index factor. The orbit argument
also holds for unitary vector norms; HB3 here uses the actual
scalar coefficient.

## 9. The explicit coefficient bound and remaining curve estimate

Combining HB3 and HB5 gives
```math
 |a_f(1)|^2
       \le\frac{255^d}{\sqrt{D_F}j_1^d}\|f\|_{\rm phys}^2.
```
The squared functional norm is the squared norm of its Riesz
vector. Consequently
```math
 \boxed{\quad
 \|Q_1\|_{\rm phys}^2
       \le D_F^{-1/2}\left(\frac{255}{j_1}\right)^d.
 \quad}
 \tag{HB6}
```
This is independent of the scalar modular index. It is a bound
on the actual coefficient functional, not a newform
normalization.

With the source-matched curve operator bound of Section 6,
HA14 and HB6 give
```math
 \boxed{\quad
 L_*\ge
 \frac{4A_2(R)D_F}{M_RC_W}
                 \left(\frac{j_1}{255}\right)^d.
 \quad}
 \tag{HB7}
```
The same actual curve, source family, physical measure and
parametrized core are required. Section 10 determines $`M_1`$
in the short-length range. The exponential constant in HB7
does not by itself imply a degree-independent positive gap.

For $`d\nu_\Gamma=c_\Gamma d\mu_H`$, the coefficient estimate is
```math
 \|Q_1\|_\nu^2
     \le\frac1{c_\Gamma\sqrt{D_F}}
                 \left(\frac{255}{j_1}\right)^d.
```
The lift is multiplied by $`c_\Gamma`$, and its operator
constant becomes
$`C_{W,\nu}=c_\Gamma C_{W,\mathrm{phys}}`$. The conversions cancel
in HA14. Equivalently, $`Q_1`$ and $`h_{Q_1}`$ are divided
by $`c_\Gamma`$, so the period-two geometric form is unchanged.
Changing the actual finite level is not a measure conversion.

## 10. The actual short ternary tube is embedded

Use the principal finite family $`\phi_f\otimes e_\mu`$ for
every auxiliary coset. Let $`K_W`$ be exactly its pointwise
fixer intersected with the stabilizer of
$`\widehat O_E\perp\widehat O_F`$, as in Section 6.
Let $`\Gamma_W`$ be the $`F`$-rational group integral at this
compact and preserving the chosen primary negative-line component.
Its primary action is discrete and orientation preserving on
$`\mathbb H^2`$; the other real factors are compact.
The primary embedding of rational matrices is injective.
Since $`SO_3`$ has trivial center, the action has no ineffective
kernel. This is the actual principal component; no other real
or finite component is identified with it.

The element $`m_\beta\perp1`$ belongs to $`\Gamma_W`$.
It preserves the integral lattice and every finite coefficient,
and its primary translation length is $`L_*`$ in the unit
boost metric. Let $`\mathcal A`$ be its axis.

Suppose $`g\in\Gamma_W`$ preserves the orientation of
$`\mathcal A`$. The real two-plane spanned by this axis is
precisely the primary $`E`$-plane. Thus the off-diagonal
blocks of the $`F`$-matrix $`g`$ between $`E`$ and the
auxiliary line vanish at the primary embedding. They vanish
over $`F`$ itself.

On the primary Lorentz plane, $`g`$ is a time-preserving
oriented boost $`\mathop{\mathrm{diag}}(t,t^{-1})`$,
$`t>0`$. It commutes with $`m_\beta`$ there, and its
$`F`$-rational commutator therefore vanishes over $`F`$.
Since $`\beta`$ generates $`E/F`$, this centralizer consists
of multiplications by $`E`$. Consequently
```math
 g|_E=m_b,\qquad b\in E^\times,\qquad b\iota(b)=1.
 \tag{HG1}
```
The norm equality follows from preservation of $`N_{E/F}`$.
The determinant of $`m_b`$ is one, so the auxiliary scalar is
$`+1`$, because $`g\in SO(W_F)`$. Lattice stability gives
$`b\widehat O_E=\widehat O_E`$, making $`b`$ an integral
unit. Its primary value is positive. The
[positive relative-unit group](primitive-ternary-period.md#2-the-primitive-relative-unit-generates-the-same-field)
is generated by $`\beta`$, and every such power fixes the
actual finite family. Hence
```math
 (\Gamma_W)_{\mathcal A,\mathrm{oriented}}
                       =\langle m_\beta\perp1\rangle.
 \tag{HG2}
```
The parametrization is primitive on this actual curve, with
no additional pointwise stabilizer or winding factor.
This argument is $`F`$-linear; it needs no irreducibility
over $`\mathbb Q`$.

HA13 gives a smooth invariant scalar closed form with
```math
                       \int_\gamma\omega_1=2.
 \tag{HG3}
```
This identity does not require a bound on $`C_W`$.
An element of $`\Gamma_W`$ reversing $`\mathcal A`$ would
identify this oriented core integral with its negative, forcing
it to be zero. Thus the full axis normalizer is already the
cyclic group HG2. The order-two normalizer of the old scalar
Gaussian source is absent at this odd source level.

The [OT1--OT4 proof](ternary-area-and-period-trace.md#5-a-short-axis-tube-at-the-actual-marked-level)
applies to every discrete subgroup of $`PSL_2(\mathbb R)`$.
If two hyperbolic axes of lengths at most $`1/10`$ come
within distance one of the same point, positive-trace lifts
satisfy
```math
 \|a-I\|_{\rm op},\ \|b-I\|_{\rm op}<\frac16,\qquad
 |\mathop{\mathrm{tr}}[a,b]-2|\le\frac4{25},\qquad
 |\mathop{\mathrm{tr}}(a)^2-4|<\frac4{361}.
```
The last two bounds contradict Jørgensen's inequality for a
non-elementary discrete pair. Distinct hyperbolic axes in a
discrete real group give such a pair: sharing one ideal endpoint
would instead give a nontrivial unipotent whose conjugates tend
to the identity. Thus radius-one tubes about distinct such
axes are disjoint.

Every translate of $`\mathcal A`$ is the axis of a conjugate
of $`\beta`$ with the same length. When $`L_*\le1/10`$, an
intersecting translated tube must have the same axis, and its
translating element belongs to HG2. Therefore the cyclic tube
injects into the actual quotient:
```math
                 M_1=1\qquad(0\lt L_*\le1/10).
 \tag{HG4}
```
There is no orbifold factor two and no need to pass to a
torsion-free cover of the entire curve. This conclusion concerns
the actual ternary hyperbolic plane, not hyperbolic
$`(2d-1)`$-space.

Finally HG4 and HB7 give the precise remaining operator target:
```math
 \boxed{\quad
 L_*\ge\frac{4A_2(1)D_F}{C_W}
                  \left(\frac{j_1}{255}\right)^d,
 \qquad 0\lt L_*\le1/10.
 \quad}
 \tag{HG5}
```
There is no unknown tube multiplicity, scalar modular index or
coefficient-functional norm in HG5. The operator $`C_W`$ still
belongs to the actual marked curve and complete auxiliary
coefficient family. It retains their physical volume and
arithmetic level costs. An admissible uniform estimate for
this operator remains unproved.

The [critical Rallis interface](critical-ternary-rallis-interface.md)
now expresses an admissible operator constant using Wu's actual
critical central-value matrices and the marked special-orthogonal
component density. Its full Hilbert Weil-orbit source removes the
scalar source index on the same curve and retains core period two.
Both the resulting spectral matrices and marked density still
require quantitative estimates.

The [two-auxiliary quaternary construction](quaternary-km-norm-and-volume.md)
instead gives a parallel-weight-two source, a closed form on the
actual compact hyperbolic three-dimensional quotient, and a
degree-three standard value at one. Its short-tube and maximal-order
volume comparison retain the actual marked-density ratio and
coupled spectral matrix.

## Written-proof review and scope

The tensor researcher wrote HA1--HA14 and read the complete
argument. The coordinating and three-flow researchers separately
read the full actual draft and the explicit full-line-fixer
clarification, and passed its mathematical and normalization
reviews. The saved AC, CT, HF, KD and FD interfaces and the
specified GQT passages were checked.

The coordinating researcher wrote HB1--HB7 and HG1--HG5.
The tensor and five-flow researchers each read both complete
actual proofs and passed their mathematical reviews. They
checked the non-PID row count, physical Riesz norm, measure
conversion, actual axis stabilizer and reversal exclusion.
The saved OT1--OT4 argument was reread; its actual Jørgensen
proposition was also reopened by the coordinating and five-flow
researchers. The congruence-group hypothesis in HB is the exact
source-level hypothesis used in HA.

This is a Salem construction with one noncompact real ternary
factor and one primitive split-unit direction. Other reciprocal
signatures and their shortest relative-unit directions remain
separate. The short tube is proved only on the actual ternary
curve. No uniform curve-operator or Mahler theorem is inferred.
No numerical tests or Lean verification are claimed.
The coordinating and three-flow researchers also read this
complete saved proof and both navigation diffs and passed their
final mathematical and saved-file reviews. The three-flow
researcher independently rechecked HB and HG, including the
specified actual Jørgensen proposition.
