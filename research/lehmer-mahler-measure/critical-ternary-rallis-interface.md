# The actual critical ternary Rallis form and Hilbert source conversion

**Reviewed research, 2026-12-01.** This is an exact norm interface
for the [Hilbert curve construction](hilbert-km-curve-adjunction.md). It uses Wu's critical-case theorem
for the actual half-integral Hilbert source, computes its real factor,
and retains its finite matrices and marked target mass. A full Hilbert
Weil orbit removes the scalar source index while preserving the same
geometric quotient and period. No bound for the remaining central-value
matrix or marked mass is asserted.

The [two-auxiliary continuation](quaternary-km-norm-and-volume.md)
uses a new quaternary space and parallel-weight-two source. Its
Rallis parameter, real factors and good finite denominator are
derived separately; the actual density ratio and spectral matrix
remain explicit after the maximal-order volume comparison.

## 1. Actual spaces, character and source theorem

Use the saved Salem setting: $`F`$ is totally real of degree $`d\ge2`$,
$`E/F`$ has one split real place, and
```math
 W=(E,N_{E/F})\perp(F,u^2).
 \tag{WR1}
```
The signatures are $`(2,1)`$ at the primary place and $`(3,0)`$
elsewhere. Thus $`W`$ is anisotropic over $`F`$. Let
$`H=O(W)`$, $`G=SL_2`$, and use the compatible global metaplectic cover.
The additive character is the standard character of $`F\backslash
\mathbb A_F`$ obtained by composing the rational character with trace.
Its real components are $`x\mapsto e^{2\pi ix}`$.

Keep Wu's character convention literally. If $`B`$ is the polarization
of $`Q_W`$, then
```math
 \chi_W(a)=(a,-\det B)_F .
 \tag{WR2}
```
For $`E=F(\sqrt D)`$ and $`Q_W=x^2-Dy^2+u^2`$ this is the quadratic
character associated to $`2D`$, since $`-\det B=8D`$. It must not
silently be replaced by $`\eta_{E/F}`$: Wu's genuine character and
standard $`L`$-function also depend on the specified additive character.

The primary theorem is ChenYan Wu, *A critical case of Rallis inner
product formula*, Science China Mathematics 60 (2017), 201--222,
[primary PDF](https://files.sciengine.com/pdfs/1674-7283/C8364hmAYieaEZpcj.pdf).
Section 2, Theorem 3.1 and all of Section 6, printed pp. 217--221,
were actually read. The theorem is used at rank $`n=1`$ and
$`\dim_F W=3=2n+1`$. Its orthogonal quotient has probability measure
(printed p. 205); its good finite compact subgroups have mass one
(printed p. 220). In this anisotropic case its regularized pairing
is the ordinary pairing.

For an irreducible genuine cuspidal representation $`\pi`$ of
$`\widetilde G(\mathbb A_F)`$, Wu's Theorem 6.1 is
```math
 \langle\theta(f_1,\Phi_1),\theta(f_2,\Phi_2)\rangle_{[H],\mathrm{prob}}
 =\frac12\,
   \frac{L(1/2,\pi\times\chi_W,\psi)}{\zeta_F(2)}
          \prod_{v\in S} Z_v^*(0;f_{1,v},f_{2,v},\Phi_{1,v},\Phi_{2,v}).
 \tag{WR3}
```
Here the products are in Wu's complete local-factor convention,
and local invariant pairings are chosen to factor the global source
pairing. The finite set $`S`$ contains the archimedean and all bad
places. At a good place the factor $`Z_v^*`$ is one for normalized
spherical data. More generally
```math
 Z_v^*(s)=\frac{\zeta_v(2s+2)}
                   {L_v(s+1/2,\pi_v\times\chi_{W,v},\psi_v)}
                       Z_v(s).
 \tag{WR4}
```
The displayed central expression is read as its continued value
when a global pole and a local zero occur together; it is not
evaluated by separately multiplying an infinity and a zero.
Wu uses the normalized, holomorphic local zeta expression at $`s=0`$.
The unnormalized integral at a bad place is not assumed absolutely
convergent there. In particular this argument neither imposes a
Ramanujan hypothesis nor removes a local kernel by selecting other
Schwartz data.

The section in WR3 is precisely the partial-Fourier doubling section.
Its normalization at the identity is the self-dual Schwartz pairing:
$`\delta(\Phi_1\otimes\overline{\Phi_2})(0)
=\langle\Phi_1,\Phi_2\rangle_{\rm sd}`$.
This is also the explicit identity in [GQT v3](https://arxiv.org/pdf/1207.4709v3)
Section 11.3, printed
p. 52, actually reread. Hence its open-cell value is the actual Weil
matrix coefficient. No unspecified scalar of the doubling section
is absorbed into WR3.

## 2. The genuine source, vector contraction and spectral blocks

Let $`\mathcal E_A`$ be the auxiliary coset space with its orthonormal
basis. On the original scalar source level $`K_E`$ of HA, the finite
Schwartz family is
$`\phi_f\otimes1_{\mu+\widehat O_F}`$, $`\mu\in A_A`$.
Let $`\mathcal S_A:\mathcal E_A\to\mathcal S(W(\mathbb A_f))`$
be this embedding. Its compact covariance is the literal covariance
of this family, including the binary line character.

Use first-slot-linear Hermitian products. The classical KM lift is
antilinear in its holomorphic source $`h`$. In applying WR3 its
automorphic source is therefore the conjugate source representation.
Equivalently work with the linearized invariant tensor
```math
 w_h=\sum_\mu\overline{h_\mu}\otimes e_\mu .
 \tag{WR5}
```
Its diagonal compact action is the conjugate right-regular action
tensored with the actual finite Weil action. This fixes the source
and Schwartz duals together; they cannot be chosen independently.
Every real source factor is the highest-weight conjugate of the
holomorphic lowest-weight representation of weight $`3/2`$.

Polarizing WR3 in both its source and Schwartz vectors defines the
whole finite coefficient matrix. It applies to an arbitrary vector
$`w_h`$, not only to a decomposable source or a Hecke eigenform.
No summation of separately bounded cosets is used.

At the fixed level and real weight the cusp space is finite
dimensional. Decompose its conjugate adelic realization into
irreducible cuspidal representations and orthogonal multiplicity
copies. Distinct copies have zero global matrix coefficients against
one another for every right translate. The open doubling identity
therefore makes their theta pairings zero as well, first in the
convergent half-plane and then by continuation to zero. Thus the
critical norm is block diagonal in these actual source copies.
All finite coefficients within a copy remain coupled.

This argument does not identify the source with the earlier
parallel-weight-one CM family. The inverse of $`T^*T`$ in HA is
not asserted to commute with Hecke operators. The standard
$`L`$-values in WR3 are those of the actual half-integral source
blocks.

## 3. Exact real factor in the physical Haar convention

At every real place put
$`dg=du\,dv/v^2\,dk`$, with compact mass one and metaplectic
measure pushed forward to $`SL_2(\mathbb R)`$.
The Cartan density is $`4\pi\sinh(2t)\,dt`$.

At the primary place use $`B`$-orthonormal coordinates and the
orthonormal boost coframe:
```math
 \psi_i(x)=\sqrt2x_i e^{-\pi|x|^2},\qquad i=1,2.
```
This is the literal HA/TK coefficient: on the original binary axis
$`\sqrt2x_1=x_++x_-`$. The auxiliary coordinate is
$`x_2=\sqrt2u`$, so the self-dual measure and Gaussian agree with
$`Q_W=N_{E/F}+u^2`$.

The direct Gaussian calculation gives
```math
 \langle\omega(a_t)\psi_i,\psi_i\rangle_{\rm sd}
   =\frac{2^{-3/2}}{2\pi}(\cosh t)^{-5/2}.
 \tag{WR6}
```
At a definite place the Gaussian is $`\varphi_0=e^{-\pi|x|^2}`$
and its coefficient is
$`2^{-3/2}(\cosh t)^{-3/2}`$.
The normalized radial source coefficient is
$`(\cosh t)^{-3/2}`$ at every real place. Opposite compact
characters cancel in the source contraction.
Consequently the raw local zeta integrals at zero are
```math
 \begin{aligned}
 j_{\rm split}
 &=\frac{2^{-3/2}}{\pi}\,4\pi
      \int_0^\infty \sinh(2t)(\cosh t)^{-4}\,dt=\sqrt2,
 \\ j_{\rm def}
 &=2^{-3/2}\,4\pi
      \int_0^\infty \sinh(2t)(\cosh t)^{-3}\,dt=2\sqrt2\pi .
 \end{aligned}
 \tag{WR7}
```
The first formula sums the two squared one-form components. There is
no extra factor from either tangent dimension or the metaplectic
center. The whole real factor is
```math
 J_\infty=\sqrt2(2\sqrt2\pi)^{d-1}
          =2^{3d/2-1}\pi^{d-1}.
 \tag{WR8}
```
These are raw local integrals. In WR3 the corresponding normalized
factors include $`\zeta_v(2)/L_v(1/2)`$. Cancelling these against the
complete global quotient leaves the finite global quotient together
with WR8. This cancellation may equivalently be performed in the
meromorphic family before evaluation; it is not a division by a
central zero.

## 4. The finite scale and the exact critical matrix

Write $`\mathfrak m`$ for the [actual CT modulus](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector) and
```math
 \rho_{\mathfrak m}=\prod_{w\mid\mathfrak m}(1-(Nw)^{-1}),
 \qquad M_{\mathfrak m}=N_E\mathfrak m .
```
The primary additive character and the bilinear forms fix all finite
self-dual measures. Their products give
```math
 \mathop{\rm vol}_{\rm sd}(\widehat O_E)=D_E^{-1/2},\qquad
 \mathop{\rm vol}_{\rm sd}(\widehat O_F,Q=u^2)
                                      =(2^dD_F)^{-1/2}.
```
CT's unit cutoff has modulus one on its support. The auxiliary
cosets are disjoint and have equal measure. Thus
```math
 \mathcal S_A^*\mathcal S_A=a_f\,1,\qquad
 a_f=\frac{\rho_{\mathfrak m}}{\sqrt{2^dD_FD_E}}.
 \tag{WR9}
```
In particular no power of $`M_{\mathfrak m}`$ occurs in this exact
Schwartz norm. This does not bound the matrix coefficients away
from the compact group, nor the source or geometric level.

Factor this scale locally and normalize each local Schwartz
embedding to be isometric. For a source block $`\pi`$ let
$`\mathcal Z_{\pi,v}^*(s)`$ be the matrix obtained by polarizing
WR4 on the actual compact-invariant source/Schwartz tensor space.
At a good place this space is the spherical line and the matrix is
one. At a bad place every finite test-vector direction and its
possible kernel is retained. The constant scale removed from the
Schwartz embedding is not included a second time in
$`\mathcal Z_{\pi,v}^*`$.

Define the finite critical matrix by
```math
 \mathcal R_\pi=
 \left.
 \frac{L_{\rm fin}(s+1/2,\pi\times\chi_W,\psi)}
      {\zeta_{F,\mathrm{fin}}(2s+2)}
       \bigotimes_{v\in S_f}\mathcal Z_{\pi,v}^*(s)
 \right|_{s=0}.
 \tag{WR10}
```
Evaluation means the holomorphic continued expression supplied by
WR3. One can instead keep the complete factors and WR7's normalized
archimedean matrices throughout. This definition covers central
zeros without cancellation assumptions. It does not replace a
normalized local matrix by an unnormalized divergent integral.

On the actual global source block the matrix $`\mathcal R_\pi`$
is positive semidefinite: WR3, WR8 and WR9 identify its quadratic
form with a positive squared norm. This is a statement about the
actual product and actual source block, not a separate positivity
claim for every local factor or arbitrary unitary representation.
Set
```math
 R_{\max}=\max_\pi\|\mathcal R_\pi\|,\qquad
 R_{\max}=0\ \text{if the source space is zero}.
 \tag{WR11}
```
All automorphic multiplicities are retained; the same block norm
acts on every orthogonal copy, with no dimension multiplier.
The exact probability norm identity is
```math
 \|\Omega_{\rm ad}(h_{\rm ad})\|_{[H],\mathrm{prob}}^2
   =\frac12 J_\infty a_f
         \sum_{\pi,\ell}
           \langle\mathcal R_\pi w_{\pi,\ell},w_{\pi,\ell}\rangle.
 \tag{WR12}
```
Here the $`w_{\pi,\ell}`$ are the orthogonal components of the
linearized source, in its actual adelic norm. The sum of their
squared norms equals $`\|h_{\rm ad}\|^2`$.
For the particular HA source one may retain this weighted sum
instead of the larger supremum WR11. Neither quantity is estimated
in this note.

## 5. Source physical measure and actual target-component mass

Give the full finite source compact mass one and each real source
the physical Haar of Section 3. Let
```math
 V_G=\mathop{\rm vol}
       \bigl(G(F)\backslash\widetilde G(\mathbb A_F)\bigr)
```
in this pushforward measure. Strong approximation and the
ordinary rational central stabilizer $`\{\pm I\}`$ give
$`V_G=\tfrac12\mathop{\rm vol}_{\rm phys}
(SL_2(O_F)\backslash\mathbb H^d)`$.
This volume depends on the field and is not set to one.
For this use of strong approximation one can work directly with
the upper and lower elementary unipotents: additive approximation
of $`F`$ in its finite adeles makes their rational points dense in
the corresponding finite adelic unipotents; these generate
$`SL_2(\mathbb A_{F,f})`$. Every open finite compact coset thus
contains a rational point. The same argument applies to $`K_E`$.
The metaplectic rational splitting and quotient pushforward
introduce no further central multiplicity.

Put $`I_E=[SL_2(\widehat O_F):K_E]`$ and $`\kappa_E=I_E^{-1}`$.
Finite compact averaging of the actual vector type is isometric.
The same quotient disintegration for the source norm and the
source integral gives
```math
 \|h_{\rm ad}\|^2=\frac{\kappa_E}{2}\|h\|_{\rm phys}^2,
 \qquad
 \Omega_{\rm ad}(h_{\rm ad})
                  =\frac{\kappa_E}{2}\Omega_{\rm phys}(h).
 \tag{WR13}
```
If the adelic source is instead assigned probability measure,
both constants are divided by $`V_G`$. The outer source Haar in
the unfolded local zeta integral is also divided by $`V_G`$.
Thus the two factors cancel in the final physical operator,
provided the same actual lift is used. Combining a probability
Rallis constant with the physical lift without this conversion
would be incorrect.

WR12 and WR13 give the physical-source, full-target-probability
bound
```math
 \|\Omega_{\rm phys}(h)\|_{[H],\mathrm{prob}}^2
       \le I_E J_\infty a_f R_{\max}\|h\|_{\rm phys}^2 .
 \tag{WR14}
```
The critical factor $`1/2`$ has canceled the ordinary classical
factor two. The surviving scalar source index is exactly $`I_E`$.

Before taking components, use the [FD ordered-pair
determinant-character proof](anisotropic-ternary-doubling.md#2-nontrivial-determinant-characters-vanish) to transfer the whole probability
pairing in WR12--WR14 from $`O(W)`$ to $`SO(W)`$.
It applies to the present contracted Schwartz pairs and equates
these entire probability norms. It does not equate individual
special-orthogonal genus components.

Now retain the actual target finite pointwise fixer
$`K_W\subset SO(W)(\mathbb A_f)`$ of HA. Define all the following
masses on the full special-orthogonal probability quotient.
Disintegrate that quotient into its connected
marked real curves, including all finite-coset and real-component
multiplicities. For the principal oriented curve $`X`$ let
$`m_X>0`$ be its probability weight in this disintegration and
$`V_X`$ its physical hyperbolic area. If an oriented cover is
used to describe a component, give it the uniform lift of its
image's probability measure and retain its actual covering area.
Equivalently define the density $`m_X/V_X`$ directly by this
lifted disintegration. The squared KM norm is
invariant under the real compact frame action, even where the
individual one-form changes sign.

Positivity of the other contributions yields
```math
 \|\Omega_{\rm phys}(h)\|_{X,\mathrm{phys}}^2
 \le \mathcal V_X\,
          \|\Omega_{\rm phys}(h)\|_{[SO(W)],\mathrm{prob}}^2,
 \qquad \mathcal V_X=\frac{V_X}{m_X}.
 \tag{WR15}
```
This neither asserts equality of the norm on different genus
components nor uses the old scalar action $`m_{-1}\perp1`$,
which does not fix the odd source. Therefore the squared norm of
the actual HA operator is at most the following admissible constant:
```math
 C_W^{\rm adm}=
    I_E\,\mathcal V_X\,J_\infty\,
       \frac{\rho_{\mathfrak m}}{\sqrt{2^dD_FD_E}}\,R_{\max}.
 \tag{WR16}
```
All source and target measures in this formula have now been
specified. Its spectral factor and marked target density remain
unbounded. No claim that $`SO(W)(\mathbb A_f)`$ is open in
$`O(W)(\mathbb A_f)`$ is needed.

The later [orthogonal orbit-frame construction](orthogonal-orbit-local-system.md)
descends the actual form to a unitary local system on the original
lattice-stabilizer curve. It preserves the probability norm above
and replaces the pointwise-fixer index in the density by the actual
compact orbit rank, with the axis-reversal factor retained. No
arithmetic bound for that rank or the base density is supplied.

## 6. Full Hilbert Weil orbit, with the same geometric quotient

The scalar index can be removed by a new, explicitly specified
source construction. Let $`V_{\mathfrak m}`$ be the finite coset
space for the trace lattice $`\mathfrak m\subset E`$, with its
orthonormal basis, and let $`\Phi_{\mathfrak m}`$ represent CT's
finite Schwartz function. CT gives
```math
 \|\Phi_{\mathfrak m}\|^2=M_{\mathfrak m}\rho_{\mathfrak m},
 \qquad
 \mathcal S_E^*\mathcal S_E=(D_E M_{\mathfrak m}^2)^{-1/2}1.
```
The relative binary Weil action of
$`K_{\max}=SL_2(\widehat O_F)`$ preserves this space. This follows
from the same multiplication and Fourier formulas used in HA:
the lattice and trace dual are $`O_F`$-modules. Put
```math
 U=\mathop{\rm span}\{\rho_E(k)\Phi_{\mathfrak m}:k\in K_{\max}\},
 \qquad \mathcal E_W=U\otimes\mathcal E_A .
 \tag{WR17}
```
The pointwise orthogonal fixer of the actual family
$`\phi_f\otimes\mathcal E_A`$ is exactly the pointwise fixer of
$`\mathcal S_W(\mathcal E_W)`$. Indeed it commutes with the full
ternary Weil action. The orbit of the old family spans the new
one, since $`\rho_A(k)\mathcal E_A=\mathcal E_A`$ for every
$`k`$. The reverse inclusion follows because the old family is
contained in the new one. Intersecting either fixer with the
same lattice stabilizer therefore gives the same $`K_W`$.
In particular $`X,\mathcal V_X,\beta,L_*`$ and the HG embedded
tube are unchanged.

Define the binary theta kernel as the evaluation functional
$`\Theta_U(\boldsymbol\tau)(v)
=\theta_E(\mathcal S_Ev;\boldsymbol\tau)`$.
Its unitary type is the evaluation dual $`U^*`$:
```math
 \Theta_U(\gamma\boldsymbol\tau)(v)
 =j(\gamma,\boldsymbol\tau)\,
           \Theta_U(\boldsymbol\tau)
                       \bigl(\rho_E(\gamma^{-1})v\bigr).
 \tag{WR18}
```
The weight is parallel one. No conjugation of
$`\Phi_{\mathfrak m}`$ is made. The period vector
$`H_U=L_*^{-1}\int_\gamma\Theta_U`$ is holomorphic cuspidal:
all its finite vectors are $`\beta`$-invariant, odd, and supported
in one fixed fractional lattice, so the actual HF orbit and
all-cusp argument applies to every vector. Moreover
$`a_{H_U(\Phi_{\mathfrak m})}(1)=2/L_*`$.

On the full group $`SL_2(O_F)`$ use the physical vector-valued
Petersson space of this type. The coefficient functional
```math
 \lambda_\Phi(f)=a_{f(\Phi_{\mathfrak m})}(1)
```
is well defined: every $`T_b`$, $`b\in O_F`$, fixes
$`\Phi_{\mathfrak m}`$. The scalar evaluation is translation
periodic, and
$`|f(\Phi_{\mathfrak m})|^2
\le\|\Phi_{\mathfrak m}\|^2\|f\|^2`$.
The HB Parseval bound and $`255^d`$ orbit bound therefore give
its actual Riesz vector $`Q_\Phi`$ the bound
```math
 \|Q_\Phi\|^2
 \le\|\Phi_{\mathfrak m}\|^2D_F^{-1/2}
                           (255/j_1)^d .
 \tag{WR19}
```
The vector norm is unitary on the full group, so this introduces
no scalar level index.

Apply HA's positive multiplication and its holomorphic adjoint
componentwise on $`U^*`$:
$`T f=f\otimes\Theta_A`$,
$`h_\Phi=T(T^*T)^{-1}Q_\Phi`$.
Its full group type is the evaluation dual of $`\mathcal E_W`$.
The independent-variable Poisson identity gives
```math
 \|h_\Phi\|^2\le D_F^{-1/2}\|Q_\Phi\|^2
 \le\|\Phi_{\mathfrak m}\|^2 D_F^{-1}(255/j_1)^d,
 \qquad
 \int_\gamma\Omega_W(h_\Phi)=2 .
 \tag{WR20}
```
The period identity uses the same first-slot-linear adjunction
as HA. It preserves the actual principal cycle, not a recovered
packet average.

For this source WR12--WR16 apply with $`I_E=1`$, the appropriate
new source blocks, and the common isometric embedding scale
```math
 a_{\mathfrak m}
    =(2^dD_FD_E M_{\mathfrak m}^2)^{-1/2}.
 \tag{WR21}
```
In particular the exact cancellation is
$`\|\Phi_{\mathfrak m}\|^2a_{\mathfrak m}=a_f`$.
This cancels the leading finite modulus in the coefficient norm;
it does not bound the normalized finite zeta matrices for this
new source space.

## 7. An explicit remaining central-value and marked-mass target

Let $`R_{\max}^{U}`$ denote WR11 for the full Hilbert orbit source
of Section 6, with the isometric embedding of WR21. Using HG's
$`M_1=1`$, the physical closed-form tube inequality and WR20
give
```math
 \boxed{
 L_*\ge
 \frac{4A_2(1)\,D_F}
      {\mathcal V_X J_\infty a_f R_{\max}^{U}}
                         \left(\frac{j_1}{255}\right)^d,
 \qquad 0\lt L_*\le1/10 .
 }
 \tag{WR22}
```
Equivalently, inserting WR8 and WR9,
```math
 L_*\ge
 \frac{4A_2(1)(2\pi)^{1-d}D_F^{3/2}\sqrt{D_E}}
      {\mathcal V_X\rho_{\mathfrak m}R_{\max}^{U}}
                         \left(\frac{j_1}{255}\right)^d .
 \tag{WR23}
```
The nonzero period ensures that the relevant source and its
critical quadratic form do not vanish. One may replace the
supremum by the Rayleigh quotient of the actual source
$`h_\Phi`$ in WR12, retaining its arithmetic spectral weights.
This is an exact source-specific target, not a claim that the
positive auxiliary construction selects one automorphic
representation.

The missing estimates are now explicit: the actual normalized
central-value matrices on the occurring half-integral source
and the marked target density $`\mathcal V_X`$. An estimate for
a maximal quaternion order cannot replace this marked density
without its level and component factors. The old stable-range
finite convolution estimate and the earlier weight-one Hilbert
$`L`$-average bound concern different operators and are not used
to estimate WR10.

Everything here retains the Salem signatures and one primitive
unit direction. No all-reciprocal period theorem, uniform
Mahler gap, temperedness claim or fixed-vector nonvanishing
theorem is inferred.

The [harmonic source reduction](harmonic-tempered-source-reduction.md)
subsequently shows that every compact period can be preserved by
orthogonally projecting this source onto its finite-tempered
automorphic blocks. It contracts the physical source norm and
retains the same marked curve, while leaving the central-value
and component-density estimates to be proved.

## Review status

The tensor researcher wrote this interface and read its complete
integrated proof. The actual saved [HA/HB/HG construction](hilbert-km-curve-adjunction.md),
[CT source](odd-twisted-km-period.md), [KA/VO normalization](km-one-form-norm-and-period-bound.md)
and the specified primary Wu and GQT passages were checked.
The coordinating researcher read the complete actual draft and
passed its mathematical and normalization review after reopening
the specified Wu character/probability and GQT doubling passages.
The target-mass paragraph now explicitly uses the full
special-orthogonal probability quotient before disintegration.
The independent three-flow researcher read the entire draft and
that amendment, reopened the specified Wu and GQT primary
passages and saved dependencies, and passed the complete
mathematical, source and normalization review.
The tensor and three-flow researchers also read the complete saved
proof and both navigation diffs and passed their final reviews.
The coordinating researcher compared the whole saved file with
the complete reviewed draft, read every integration difference and
both navigation diffs, and passed the final equivalence and scope
review. All mathematical markup is unchanged from that draft.
No numerical tests or Lean verification are claimed.
