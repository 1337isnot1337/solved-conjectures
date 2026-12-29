# A diagonal auxiliary plane with arithmetic base below one eighth

**Partial research, 2026-12-01.** Replacing the two square auxiliary
lines by the diagonal plane $`\langle1,3\rangle`$ improves the
arithmetic exponential base in the Salem period estimate to less
than $`1/8`$. On the free lattice $`O_F^2`$, its axis-rotation
kernel has order at most two. Sections 8--13 replace the second
line by a fractional ideal, remove its extra depth at three,
and preserve the same arithmetic bound, with rotation kernel
at most four. The actual marked density and spectral operator
change with the auxiliary form and lattice and remain unbounded here. A bound of
$`8^d\exp(o_B(d))`$ for their product would suffice; it is not proved.

The [elliptic Hilbert-band continuation](elliptic-hilbert-band.md)
sharpens the coefficient constant used here to less than $`820/3`$.
It gives arithmetic base below $`1/16`$ for the same construction,
so the sufficient product bound can be relaxed to
$`16^d\exp(o_B(d))`$. That quantitative bound remains unproved.

The original target remains all reciprocal signatures. The
[relative-discriminant input](relative-lvalue-damping.md#8-fixed-cyclotomic-resultants-remove-the-exponential-relative-discriminant-loss)
has that scope, but this one-form and short-tube construction is
presently restricted to Salem inputs.

## 1. A fixed positive integral auxiliary coefficient

Keep the Salem extension $`E/F`$, $`d=[F:\mathbb Q]\ge2`$,
positive primitive unit $`\beta`$, $`L_*=\log\beta`$, odd binary
vector $`\Phi_{\mathfrak m}`$, its full finite Weil orbit $`U`$,
and coefficient Riesz vector $`Q_\Phi`$ of
[QA](quaternary-km-norm-and-volume.md#1-the-actual-new-space-and-auxiliary-adjunction).
For a fixed positive rational integer $`t`$, put
```math
 W_t=(E,N_{E/F})\perp\langle1,t\rangle.
```
Its real signatures are $`(3,1)`$ at the primary place and
$`(4,0)`$ at all others. Its rational dimension is $`4d`$,
with $`d`$ unbounded. Use the integral lattice
$`O_E\perp O_F\perp O_F`$ and complete auxiliary discriminant
vectors $`\Theta_1,\Theta_t`$.

Embed the second line as the Euclidean lattice
$`\Lambda_t=\sqrt t\,\sigma(O_F)`$ in $`\mathbb R^d`$.
Its covolume is $`t^{d/2}\sqrt{D_F}`$. Its scalar products
are integral because $`t\mathop{\mathrm{Tr}}_{F/\mathbb Q}(ab)`$
is integral for $`a,b\in O_F`$. Thus
$`\tfrac12\Lambda_t\subseteq\Lambda_{t,B}^{\vee}`$ for
twice that scalar product. The actual independent-variable
[Poisson identity HA3--HA5](hilbert-km-curve-adjunction.md#2-a-positive-identity-in-independent-modular-variables)
therefore gives
```math
 w_t(\boldsymbol\tau)
 :=\left(\prod_jv_j\right)^{1/2}
                       \|\Theta_t(\boldsymbol\tau)\|^2
 \ge t^{d/2}\sqrt{D_F}.
 \tag{DT1}
```
This uses a diagonal line and its full coset vector. It does not
assert the same positivity identity for an arbitrary even lattice.

Define $`T_tf=f\otimes\Theta_1\otimes\Theta_t`$. In the same
physical full-group Hilbert Petersson norms as QA,
```math
 \begin{aligned}
 T_t^*T_t&\ge t^{d/2}D_F I,\qquad
 h_t=T_t(T_t^*T_t)^{-1}Q_\Phi,\qquad T_t^*h_t=Q_\Phi,
 \\ \|h_t\|^2&\le t^{-d/2}D_F^{-1}\|Q_\Phi\|^2.
 \end{aligned}
 \tag{DT2}
```
The source is an honest $`SL_2`$ source of parallel weight two.
Cusp decay and all adjoints use QA's conventions. The literal KM
pullback is $`\Theta_E\otimes\Theta_1\otimes\Theta_t`$.
The real coordinate $`\sqrt t\,x`$ introduces no extra scalar
in the original axis one-form. The physical core period stays two.

## 2. The actual finite scale and norm

Use $`U\otimes\mathcal E_1\otimes\mathcal E_t`$ and intersect
its orthogonal pointwise fixer with the stabilizer of the displayed
integral lattice. Denote this compact by $`\mathcal K_t`$.
It contains $`m_\beta\perp1\perp1`$. Retain its actual marked
component density $`\mathcal V_t`$.

The self-dual finite indicator scales of the positive lines are
$`(2^dD_F)^{-1/2}`$ and $`((2t)^dD_F)^{-1/2}`$. Hence
```math
 a_{\mathfrak m,t}
 =\frac1{(2\sqrt t)^dD_F\sqrt{D_E}\,M_{\mathfrak m}},
 \qquad
 \|\Phi_{\mathfrak m}\|^2a_{\mathfrak m,t}
 =\frac{\rho_{\mathfrak m}}{(2\sqrt t)^dD_F\sqrt{D_E}}.
 \tag{DT3}
```
The real GQT factors, source-Haar conversion, standard value at one
and range condition are those of
[QA8--QA16](quaternary-km-norm-and-volume.md#6-finite-scale-and-physical-source-conversion).
Writing $`E=F(\sqrt\Delta)`$, the character is now that of
$`F(\sqrt{-t\Delta})/F`$. Retain the actual coupled finite
matrices and every automorphic multiplicity, and write
$`R_{\max,t}`$ for the resulting global block norm. This is a
new operator on the new source. The real factor is still
$`\pi^{d-1}`$.

Combining DT2--DT3 with the unchanged binary coefficient estimate,
```math
 \begin{aligned}
 N_t:=\|\Omega_t(h_t)\|_{\rm prob}^2
 &\le\left(\frac\pi2\right)^{d-1}
  \frac{\rho_{\mathfrak m}R_{\max,t}C_H^d}
       {t^dD_F^{5/2}\sqrt{D_E}},
 \\ C_H&=255/j_1,\qquad
 j_1=\int_{1/2}^2e^{-x}\,\frac{dx}{x}.
 \end{aligned}
 \tag{DT4}
```
One factor $`t^{-d/2}`$ comes from the adjoint bound and the
other from the finite indicator scale. Neither rescales the
geodesic metric. Finite level and different dependence remains
in $`\mathcal K_t`$ and $`R_{\max,t}`$.

## 3. Integral rotations and the actual short tube

As in QG, an axis stabilizer splits over $`F`$ as
$`m_b\perp R`$. Its auxiliary rotation preserves $`O_F^2`$,
so has the form
```math
 R=\begin{pmatrix}a&-tc\\c&a\end{pmatrix},\qquad
 a,c\in O_F,\qquad a^2+tc^2=1.
 \tag{DT5}
```
For $`t\ge2`$, every conjugate of $`c`$ has modulus at most
$`1/\sqrt t<1`$. A nonzero integral norm cannot have absolute
value less than one. Thus $`c=0`$ and $`a=\pm1`$.
The actual pointwise axis kernel has order $`w_t\le2`$.
The argument for $`b`$ and the retained $`\beta`$ is QG's,
so the oriented stabilizer is $`\beta^{\mathbb Z}`$ times
a subgroup of $`\{I,-I\}`$. Period two excludes an axis
reverser for this scalar form.

For $`L_*\le1/10`$, the same pure-translation and Jørgensen
argument gives a radius-one disjoint tube. Its hyperbolic integral
is $`A_3=2\pi\log\cosh1`$. Consequently
```math
 \mathcal V_tN_t\ge\frac{4A_3}{w_tL_*},
 \qquad w_t\le2\quad(t\ge2).
 \tag{DT6}
```
This is the [actual QG tube](quaternary-km-norm-and-volume.md#9-the-scalar-closed-form-norm-and-the-remaining-bound),
with its marked density retained; no coefficient-bundle quotient
is substituted.

## 4. Clifford center and finite quaternion ramification

Assume now that $`t`$ is squarefree, including $`t=1`$. The
coefficients of $`W_t`$ are $`(1,-\Delta,1,t)`$. Its even
Clifford center and algebra are
```math
 K_t=F(\sqrt{-t\Delta}),\qquad
 C^0(W_t)\simeq(\Delta,-1)_{K_t}\simeq(-t,-1)_{K_t}.
 \tag{DT7}
```
The volume element squares to $`-t\Delta`$. The elements
$`I=e_1e_2`$, $`J=e_1e_3`$ have squares $`\Delta,-1`$ and
anticommute. Scaling $`I`$ by $`t/\sqrt{-t\Delta}`$ changes
its square to $`-t`$. Thus this is the base change of
$`\mathcal B_t=(-t,-1)_{\mathbb Q}`$. The center has one
complex place and $`2d-2`$ real places; the quaternion algebra
ramifies at the real places and is a division algebra.

Put $`L_t=\mathbb Q(\sqrt{-t})`$ and
$`\delta_t=|\mathop{\mathrm{Disc}}L_t|`$. At a finite prime
where $`L_t`$ is split or unramified, $`-1`$ is a local norm:
the split case is immediate, and the unramified unit norm map
is onto. Thus $`\mathcal B_t`$ ramifies only at primes ramified
in $`L_t`$.

If a finite place $`w`$ of $`K_t`$ ramifies in the quaternion
algebra, the local invariant base-change formula used in
[CV1--CV2](quaternary-km-norm-and-volume.md#11-finite-quaternion-ramification-is-charged-to-the-relative-discriminant)
implies that $`[K_{t,w}:\mathbb Q_p]`$ is odd and
$`\mathcal B_t`$ ramifies at $`p`$. Its $`F`$-place $`v`$
splits in $`K_t/F`$. Therefore $`[F_v:\mathbb Q_p]`$ is odd,
$`-t\Delta`$ is a square in $`F_v`$, and
$`E_v=F_v(\sqrt{-t})`$. The field $`L_{t,p}/\mathbb Q_p`$
has ramification index two. If $`E_v/F_v`$ were unramified,
its absolute ramification index would be odd despite containing
$`L_{t,p}`$. Thus $`v\mid\mathfrak d_{E/F}`$.

Both places above each such $`v`$ have norm $`Nv`$. Hence
```math
 \begin{aligned}
 P_{\mathcal B_t}
 &:=\prod_{w\in\mathop{\mathrm{Ram}}_f(C^0(W_t))}(Nw-1)
 \le\prod_{v\text{ below them}}(Nv)^2
 \le R_E^2=\exp(o_B(d)),
 \\ R_E&=D_E/D_F^2,\qquad M(P)\le B.
 \end{aligned}
 \tag{DT8}
```
The last bound is the reviewed RC fixed-resultant argument.

## 5. An explicit integral companion order

At every finite place $`v`$, choose a basis $`1,w`$ of the
maximal quadratic $`O_{F,v}`$ algebra, write
$`w^2-bw+c=0`$, and put $`\delta=b^2-4c`$. The ideal
$`(\delta)`$ is its relative discriminant. If $`t\equiv3\pmod4`$,
then
```math
 \eta=\frac{b+\sqrt{-t\delta}}2
```
is integral: its trace is $`b`$ and its norm is
$`((t+1)/4)b^2-tc`$. The order with basis $`1,\eta`$ has
discriminant $`-t\delta`$. Otherwise the integral element
$`\sqrt{-t\delta}`$ gives an order of discriminant
$`-4t\delta`$. These orders work at dyadic and split places too,
and prove
```math
 \mathfrak d_{K_t/F}\mid\delta_t\mathfrak d_{E/F},
 \qquad D_{K_t}\le\delta_t^dD_E,
 \qquad
 \delta_t=\begin{cases}t&t\equiv3\pmod4,\\4t&\text{otherwise}.
 \end{cases}
 \tag{DT9}
```
For $`t=3`$ the norm of $`\eta`$ is $`b^2-3c`$; no factor
four is hidden in the companion-discriminant bound.

## 6. Maximal volume and the optimized arithmetic coefficient

Let $`V_{\max,t}`$ be the curvature-minus-one volume of the
norm-one maximal-order quaternion group over $`K_t`$. The
[Maclachlan--Reid formula CV3](quaternary-km-norm-and-volume.md#12-the-auxiliary-maximal-order-volume)
gives
```math
 V_{\max,t}
 =\frac{D_{K_t}^{3/2}\zeta_{K_t}(2)P_{\mathcal B_t}}
              {(4\pi^2)^{2d-1}}.
```
Quadratic Euler factors give $`\zeta_{K_t}(2)\le\zeta_F(2)^2`$,
which is $`\exp(o_B(d))`$ by LF. Combining DT4, DT8 and DT9,
```math
 V_{\max,t}N_t
 \le\frac{8\pi\rho_{\mathfrak m}R_{\max,t}}{\sqrt{D_F}}
  \left(\frac{C_H\delta_t^{3/2}}{32\pi^3t}\right)^d
      \exp(o_B(d)).
 \tag{DT10}
```
Using the saved $`D_F\ge58.6^de^{-70}`$, define
```math
 \gamma_t=\frac{C_H\delta_t^{3/2}}{32\pi^3t\sqrt{58.6}}.
```
Among positive squarefree rational integers, $`\delta_t^{3/2}/t`$
is uniquely minimized at $`t=3`$. For $`t\equiv3\pmod4`$ it
equals $`\sqrt t\ge\sqrt3`$; otherwise it equals
$`8\sqrt t\ge8`$. This compares only the specified diagonal
family, not arbitrary positive binary lattices. In particular,
```math
 \gamma_3=\frac{255\sqrt3}{32\pi^3\sqrt{58.6}\,j_1}<\frac18.
 \tag{DT11}
```
For an exact bound, Taylor's remainder gives
$`e^{-x}\ge1-x+x^2/2-x^3/6+x^4/24-x^5/120`$ for $`x\ge0`$.
Integrating this polynomial divided by $`x`$ yields
```math
 j_1\ge2\log2-\frac{11357}{12800}
       >\frac{6307}{12800}>\frac{49}{100}.
```
Here $`\log2>69/100`$ follows from
```math
 \log2=2\sum_{k\ge0}\frac1{(2k+1)3^{2k+1}}
 >2\left(\frac13+\frac1{81}+\frac1{1215}\right)
 =\frac{842}{1215}>\frac{69}{100}.
```
With $`\pi>25/8`$, $`\sqrt{58.6}>38/5`$ and $`\sqrt3<7/4`$,
```math
 \gamma_3<\frac{255(7/4)}{32(25/8)^3(38/5)(49/100)}
          =\frac{408}{3325}<\frac18.
 \tag{DT12}
```

## 7. The precise remaining sufficient bound

Define the exact new ratio $`J_3=\mathcal V_3/V_{\max,3}`$.
No maximal quotient replaces the actual marked quotient. Then
```math
 \mathcal V_3N_3
 \le8\pi e^{35}\rho_{\mathfrak m}J_3R_{\max,3}
                \gamma_3^d\exp(o_B(d)).
 \tag{DT13}
```
A bound for this actual construction of the form
```math
                  J_3R_{\max,3}\le8^d\exp(o_B(d))
 \tag{DT14}
```
would suffice for the Salem gap. Along a Salem sequence tending
to one, $`d\to\infty`$ and $`L_*\to0`$. Since
$`8\gamma_3<1`$, DT13 would tend to zero while DT6 diverges.
DT14 remains unproved. The source and target levels, different
costs, local matrices and dependence on the actual Riesz source
must be controlled for this construction.

Allowing arbitrarily large square factors in $`t`$ can shrink
the displayed prefactor within a fixed rational quadratic space,
but also changes the coefficient lattice and marked compact.
This gives no free improvement in $`J_tR_{\max,t}`$.
The squarefree optimization does not claim an isometry rescaling
as an intrinsic gain.

## 8. A canonical fractional ideal at three

The quadratic space is still
$`W_3=(E,N_{E/F})\perp\langle1,3\rangle`$. Every source,
local matrix, marked component and pointwise fixer in this
continuation is the one for the new lattice. No remaining
cost is identified with that of either earlier lattice.

At $`v\mid3`$, put $`e_v=v(3)`$, with
$`v(\varpi_v)=1`$, and define
```math
 \begin{aligned}
 I_3&=\prod_{v\mid3}\mathfrak p_v^{-\lfloor e_v/2\rfloor},
 \qquad
 \mathfrak r_3=3I_3^2
       =\prod_{\substack{v\mid3\\e_v\text{ odd}}}\mathfrak p_v,
 \\ R_3&=N_F\mathfrak r_3=3^dN_F(I_3)^2,
 \qquad 1\le R_3\le3^d.
 \end{aligned}
 \tag{NT1}
```
Ideal norms are extended multiplicatively to fractional ideals.
Neither the different nor $`I_3`$ is assumed principal.
Use
```math
 L_{\rm aux}=O_F\perp I_3,\qquad Q_{\rm aux}(u,v)=u^2+3v^2.
```
It is integral since $`3I_3^2=\mathfrak r_3`$ is integral.
In the local basis $`\varpi_v^{-\lfloor e_v/2\rfloor}`$
of $`I_{3,v}`$, the second coefficient is a unit times
$`\varpi_v^{e_v\bmod2}`$. Its polar coefficient has the
same valuation, because two is a unit. Away from three the
lattice is unchanged. Thus the extra relative quadratic
depth at three is zero or one. This does not remove the
absolute trace different.

## 9. The complete theta vector and its exact lower bound

Embed $`I_3`$ in $`\mathbb R^d`$ and scale every real
coordinate by $`\sqrt3`$. The resulting Euclidean lattice
$`\Lambda_3`$ has covolume
```math
 \mathop{\mathrm{vol}}(\Lambda_3)
   =3^{d/2}N_F(I_3)\sqrt{D_F}
   =\sqrt{R_3D_F}.
 \tag{NT2}
```
Its scalar products are $`3\mathop{\mathrm{Tr}}_{F/\mathbb Q}(xy)`$
for $`x,y\in I_3`$, and are integral by NT1. Therefore
$`\tfrac12\Lambda_3`$ lies in the dual for twice that
product. Use the complete trace-discriminant theta vector,
with its orthonormal coset norm. The independent-variable
HA3--HA5 proof applies to this actual Euclidean lattice:
after $`\ell=x-y`$ and $`z=(x+y)/2`$, the variable
$`z`$ ranges over the complete bilinear dual without a
shift or sign. With diagonal $`Y=\mathop{\mathrm{diag}}(v_j)`$
and $`U=\mathop{\mathrm{diag}}(u_j)`$,
```math
 \begin{aligned}
 \|\Theta_{3,I_3}(\boldsymbol\tau)\|^2
 &=\mathop{\mathrm{vol}}(\Lambda_3)(\det Y)^{-1/2}
   \sum_{\ell,w\in\Lambda_3}
   \exp\!\left[-\pi\left(
    \ell^tY\ell+(w-U\ell)^tY^{-1}(w-U\ell)\right)\right],
 \\ w_{3,I_3}
 &:=\left(\prod_jv_j\right)^{1/2}\|\Theta_{3,I_3}\|^2
    \ge\sqrt{R_3D_F}.
 \end{aligned}
 \tag{NT3}
```
The first square line retains $`w_1\ge\sqrt{D_F}`$.
Both are diagonal-line identities; no general positivity
assertion for a nondiagonal positive binary lattice is used.

The finite coset span of $`I_3`$ is stable under the actual
full modular compact $`SL_2(\widehat O_F)`$. Integrality of
the quadratic form gives upper unipotents, and Fourier
inversion gives the Weyl element with the actual trace dual.
Thus these are complete unitary finite Weil types of the
kind used in HA and QA, with their new dimensions and local
actions. The rank-four tensor source is honest and has
parallel weight two.

Set $`T_If=f\otimes\Theta_1\otimes\Theta_{3,I_3}`$. In
the same physical full-group Hilbert Petersson measures,
```math
 \begin{aligned}
 T_I^*T_I&\ge D_F\sqrt{R_3}\,I,\qquad
 h_I=T_I(T_I^*T_I)^{-1}Q_\Phi,
 \\ \|h_I\|^2&\le D_F^{-1}R_3^{-1/2}\|Q_\Phi\|^2.
 \end{aligned}
 \tag{NT4}
```
These are finite-dimensional cusp spaces at the specified
field and type. The same cusp-decay argument justifies the
adjoints without a uniform cusp-reduction estimate. The
literal KM pullback is the odd binary kernel times these
two full auxiliary vectors. Exact adjunction therefore
retains physical core period two and the original axis metric.

## 10. Self-dual scale and the actual new norm

For the second line, the finite self-dual volume of $`O_F`$
for polar form $`6xy`$ and the trace character is
$`(6^dD_F)^{-1/2}`$. Passing to $`I_3`$ multiplies it
by $`N_F(I_3)^{-1}`$. Hence its coset-indicator squared norm is
```math
 (6^dD_F)^{-1/2}N_F(I_3)^{-1}
               =(2^dD_FR_3)^{-1/2}.
 \tag{NT5}
```
Equivalently the actual trace discriminant has order
$`|D_{3,I_3}|=2^dD_FR_3`$. With the first line and binary scale,
```math
 a_{\mathfrak m,I}
   =\frac1{2^dD_F\sqrt{R_3}\sqrt{D_E}\,M_{\mathfrak m}},
 \qquad
 \|\Phi_{\mathfrak m}\|^2a_{\mathfrak m,I}
   =\frac{\rho_{\mathfrak m}}{2^dD_F\sqrt{R_3}\sqrt{D_E}}.
 \tag{NT6}
```
Let $`\mathcal K_I`$ be the orthogonal pointwise fixer of the
actual full coefficient family, intersected with the stabilizer
of $`O_E\perp O_F\perp I_3`$. It retains $`\beta`$.
Let $`\mathcal V_I`$ be its marked component density and
$`R_{\max,I}`$ the actual coupled normalized GQT matrix norm,
or retain the source's Rayleigh quotient. Neither is replaced
by its value for the free auxiliary lattice.

The quadratic space, real orthonormal-coordinate KM kernel,
character $`\chi_3`$, real integral $`\pi^{d-1}`$,
GQT prefactor one, good spherical denominator and paired
physical source conversion are unchanged from DT and QA.
The two factors $`R_3^{-1/2}`$ in NT4 and NT6 give
```math
 N_I:=\|\Omega_I(h_I)\|_{\rm full\ SO,\ prob}^2
 \le\left(\frac\pi2\right)^{d-1}
   \frac{\rho_{\mathfrak m}R_{\max,I}C_H^d}
        {R_3D_F^{5/2}\sqrt{D_E}}.
 \tag{NT7}
```
The whole $`O`$ probability norm passes to the whole
$`SO`$ probability norm by QA's ordered-pair argument,
before marked-component disintegration. Every finite level
here is the level of the new actual construction.

## 11. The sharper companion discriminant and arithmetic bound

The companion field is still $`K=F(\sqrt{-3\Delta})`$.
We claim
```math
       \mathfrak d_{K/F}\mid\mathfrak r_3\mathfrak d_{E/F},
       \qquad D_K\le R_3D_E.
 \tag{NT8}
```
Away from three, the explicit DT order proves this. Choose
a local maximal quadratic-algebra basis $`1,w`$, with
$`w^2-bw+c=0`$ and $`\delta=b^2-4c`$. The element
$`(b+\sqrt{-3\delta})/2`$ is integral, with norm
$`b^2-3c`$, and its order discriminant is $`-3\delta`$.
Because three is a unit, the maximal discriminant divides
$`(\delta)`$. This includes dyadic and split places.

At $`v\mid3`$, put $`k=\lfloor e_v/2\rfloor`$.
The element
```math
                    z=\varpi_v^{-k}\sqrt{-3\delta}
```
has integral square, of valuation $`e_v-2k+v(\delta)`$.
The integral order generated by $`z`$ has discriminant
$`-12\varpi_v^{-2k}\delta`$. Since four is a unit, its
valuation is $`(e_v\bmod2)+v(\delta)`$. The maximal
quadratic-algebra discriminant divides this order discriminant,
proving NT8. Changing the uniformizer changes the radicand
by a square. All orders in this proof are local; neither
global monogenicity nor principality is assumed.

The Clifford algebra is still $`(-3,-1)_K`$. DT's
odd-local-degree argument gives
```math
 P_{\mathcal B}:=\prod_{w\in\mathop{\mathrm{Ram}}_f}(Nw-1)
       \le R_E^2=\exp(o_B(d)),\qquad
 R_E=D_E/D_F^2,\quad M(P)\le B.
 \tag{NT9}
```
Changing the lattice changes neither the algebra nor its
maximal-order volume. Also
$`\zeta_K(2)\le\zeta_F(2)^2=\exp(o_B(d))`$. Therefore
```math
 \begin{aligned}
 V_{\max}N_I
 &\le8\pi\rho_{\mathfrak m}R_{\max,I}
       \left(\frac{C_H}{32\pi^3}\right)^d
       \frac{\sqrt{R_3}}{\sqrt{D_F}}\exp(o_B(d))
 \\ &\le8\pi e^{35}\rho_{\mathfrak m}R_{\max,I}
                     \gamma_3^d\exp(o_B(d)),
 \qquad \gamma_3<\frac{408}{3325}<\frac18.
 \end{aligned}
 \tag{NT10}
```
The first line retains $`R_3`$. The second uses
$`R_3\le3^d`$ and $`D_F\ge58.6^de^{-70}`$.
These error terms are the reviewed bounded-Mahler resultant
and Euler estimates as degree grows. They do not estimate
the new source or its marked density.

## 12. The changed rotational guard and the remaining target

An auxiliary rotation over $`F`$ has the form
```math
 R=\begin{pmatrix}a&-3b\\b&a\end{pmatrix},
 \qquad a^2+3b^2=1.
```
Preserving $`O_F\perp I_3`$ forces $`a\in O_F`$.
All its real conjugates have modulus at most one. If $`a\ne0`$,
its integral norm forces every modulus to equal one; the
primary embedding is then $`1`$ or $`-1`$, so
$`a=1`$ or $`-1`$ in $`F`$. In these cases $`b=0`$.
If $`a=0`$, then $`b=\pm1/\sqrt3`$, possible only when
$`\sqrt3\in F`$. There are at most four rotations.

When $`\sqrt3\in F`$, every $`e_v`$ is even and
$`I_3=(1/\sqrt3)O_F`$. Both quarter turns preserve the
lattice. Otherwise the full auxiliary rotation group is
$`\{I,-I\}`$. The actual pointwise fixer can be smaller;
its pointwise axis kernel always has order
```math
                              w_I\le4.
 \tag{NT11}
```
The multiplier on $`E`$ is still a positive integral
norm-one unit, hence $`\beta^j`$, and all these units fix
the family. Period two excludes an axis reverser at this
scalar level. QG's pure-translation proof gives the same
embedded radius-one tube for $`L_*\le1/10`$, with degree
$`w_I`$. Thus
```math
       \mathcal V_IN_I\ge\frac{4A_3}{w_IL_*},
       \qquad A_3=2\pi\log\cosh1.
```
Writing $`J_I=\mathcal V_I/V_{\max}`$, the still-unproved bound
```math
                         J_IR_{\max,I}\le8^d\exp(o_B(d))
 \tag{NT12}
```
would suffice by NT10. The change from rotational degree
at most two to at most four has no exponential effect,
and is retained in the tube formula.

## 13. The remaining local cost at three

At $`v\mid3`$, put
$`\delta_v=v(\mathfrak d_{F_v/\mathbb Q_3})`$ and
$`s_v=v(\mathfrak d_{E_v/F_v})`$. The maximal quadratic
algebra has $`s_v=0`$ or $`1`$: a quadratic field extension
is unramified or tamely ramified, and the split algebra has
discriminant exponent zero. Its norm lattice has relative
polar exponents $`0,s_v`$. Indeed $`B(1,1)=2`$ is a unit,
and the determinant is the relative discriminant.
The auxiliary exponents are $`0,r_v`$, where
$`r_v=e_v\bmod2`$. The actual trace-character dual therefore
has elementary exponents obtained by sorting
```math
           \delta_v,\quad\delta_v,\quad
           \delta_v+r_v,\quad\delta_v+s_v.
 \tag{NT13}
```
The common different remains. The full local coset space
has order $`q_v^{4\delta_v+r_v+s_v}`$, so its dimension
is not bounded by $`r_v,s_v\le1`$. A pointwise fixer and
the coupled matrix can retain this cost. No claim is made
that the actual Riesz source uses the whole dimension or
that compact averaging bounds its source rank by a constant.

There is a limited subexponential depth statement. The number
$`b_3`$ of places above three is $`o_B(d)`$: LF6 bounds
the number with residue degree at most a fixed cutoff by
$`o_B(d)`$, and the rest number at most
$`d/(\text{cutoff}+1)`$. Since $`\sum_{v\mid3}e_v\le d`$,
Jensen's inequality gives
```math
 \sum_{v\mid3}\log(1+e_v)
       \le b_3\log(1+d/b_3)=o_B(d).
```
The [different bound EP13](elementary-prime-rallis-gap.md#7-trace-lattice-arithmetic-and-the-unresolved-depth)
also gives
```math
 \delta_v\le e_v-1+e_v\,v_3(e_v)
       \le e_v(1+\log_3e_v)\le e_v^2,
 \qquad
 \log(1+\delta_v)\le2\log(1+e_v).
```
Hence products of any fixed power of $`1+e_v`$ or
$`1+\delta_v`$ are $`\exp(o_B(d))`$. This does not cover
powers of $`q_v`$ or $`q_v^{\delta_v}`$; the absolute
discriminant part above three can remain large.

The proved improvement removes the auxiliary depth
$`\lfloor e_v/2\rfloor`$ while preserving the worst-case
arithmetic base below one eighth. No matrix, marked-density
or coupled-source estimate in NT12 is proved. The construction
remains Salem-only; the relative-resultant input has the
broader all-reciprocal scope.

The [cyclic-source continuation](spectral-trimming-and-cyclic-source.md)
now constructs an exact adjoint preimage at a coarser geometric level,
with additional fixing conditions supported only above two and relative
ramification. It gives a weaker spectral projection criterion for the gap;
the compressed inverse and coupled energy remain unbounded. The
[arithmetic collar continuation](arithmetic-collars-and-theta-energy.md)
strengthens the geometric lower bound and supplies an averaged kernel
estimate without assuming the missing source comparison.

## Written-proof review

The coordinating researcher derived and read DT1--DT14. The tensor
and five-flow reviewers each read the full actual draft and passed
its proof, reopening HA, QA, QG and CV. The five-flow reviewer also
reopened the actual Milne local-invariant passage. Both checked
the two separate scaling factors, integral rotations, companion
orders, ramification charge, exact exponential constant and the
remaining geometric/spectral condition. The rational constant
arithmetic was checked exactly with fractions.

The tensor researcher wrote and read NT1--NT13 against the
saved HA, QA, QG and CV and the reviewed DT construction.
The coordinating researcher read the complete NT draft and
passed it, reopening EP13 and LF6. The five-flow researcher
independently read every line of NT1--NT13 and reopened
HA3--HA5, QA14--QA16, QG1--QG3, CV, EP13 and DT; that
full written-proof review also passed. The coordinating, tensor
and five-flow researchers each read the complete saved proof and
both navigation diffs and passed the final package.
No formal verification or bound for the remaining geometric
and spectral product is claimed.
