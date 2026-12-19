# The quaternary KM norm, actual short tube and maximal-order volume

**Reviewed research, 2026-12-01.** Two positive Hilbert auxiliary
lines give a parallel-weight-two source and a closed one-form on
the actual compact hyperbolic three-dimensional quotient. Its
primitive core period is two. The norm uses the degree-three
standard value at one, with all finite matrices retained. The
actual short tube has rotational multiplicity at most four.

The arithmetic prefactor obtained by multiplying this probability-norm
bound by an auxiliary maximal-order volume has exponential base less
than five sixths at a bounded Mahler ceiling. The ratio of the
actual marked density to that volume, together with the coupled
spectral matrix, remains unbounded here. This is a Salem
construction and does not prove a uniform Mahler gap.

The [diagonal auxiliary continuation](diagonal-auxiliary-plane-optimization.md)
uses $`\langle1,3\rangle`$ to lower the arithmetic base below
$`1/8`$, retaining that bound after normalizing the auxiliary
lattice at three. Its new actual density and spectral cost must still be
bounded; the cost from the square auxiliary plane is not transferred.

## 1. The actual new space and auxiliary adjunction

Keep the saved $`F,E,\beta,L_*`$, odd finite vector
$`\Phi_{\mathfrak m}`$, binary finite Weil orbit $`U`$, and
full auxiliary vector $`\Theta_A`$ for $`A=(F,u^2)`$ with
lattice $`O_F`$. Put
```math
 W_4=(E,N_{E/F})\perp(F,u^2)\perp(F,v^2),\qquad
 \mathcal E_4=U\otimes\mathcal E_A\otimes\mathcal E_A.
 \tag{QA1}
```
At the primary real place the signature is $`(3,1)`$;
at the other places it is $`(4,0)`$. Hence $`W_4`$ is
anisotropic over $`F`$, as $`d=[F:\mathbb Q]\ge2`$.
Its fixed-level arithmetic quotients are compact.

Use the physical full-group Hilbert Petersson norms and
[evaluation-dual types of WR18](critical-ternary-rallis-interface.md#6-full-hilbert-weil-orbit-with-the-same-geometric-quotient).
Since the full Weil space has
even rank, the tensor type in QA1 is an honest $`SL_2`$
type; the two auxiliary genuine central signs cancel.
The holomorphic source weights are respectively one and two.

Define
```math
 T_2f=f\otimes\Theta_A\otimes\Theta_A.
```
The exact [independent-variable Poisson identity HA4](hilbert-km-curve-adjunction.md#2-a-positive-identity-in-independent-modular-variables) gives
$`w_A\ge\sqrt{D_F}`$. Therefore
```math
 \|T_2f\|_2^2
   =\int\|f(\boldsymbol\tau)\|^2
                 \Bigl(\prod_jv_j\Bigr)w_A^2\,d\mu_H
   \ge D_F\|f\|_1^2,\qquad T_2^*T_2\ge D_F1.
 \tag{QA2}
```
The same fixed-level cusp-decay argument as HA proves that
$`T_2`$ maps holomorphic cusp forms to cusp forms. Every
variable remains independent. The minimum-norm adjoint solution
is
```math
 h_f^{(4)}=T_2(T_2^*T_2)^{-1}f,\qquad
 T_2^*h_f^{(4)}=f,\qquad
 \|h_f^{(4)}\|^2\le D_F^{-1}\|f\|^2.
 \tag{QA3}
```
All adjoints use the same physical source measure.

## 2. Literal closed one-form pullback and period two

In a $`B`$-orthonormal primary coordinate system, with unit
boost coframe, the local Schwartz one-form is
```math
 \varphi_{\rm KM}^{(4)}
      =\sqrt2\sum_{i=1}^3x_i e^{-\pi|x|^2}\omega_i .
 \tag{QA4}
```
This is the $`q=1,\ell=0`$ specialization of the actual
Bruinier--Funke formula on printed pp. 10--12 of the
[June 5, 2006 version](https://www.maths.dur.ac.uk/users/jens.funke/doubling-final1.pdf),
reopened for this argument. Those pages give weight
$`m/2=2`$ and closedness for this local form. Only that
formula and closedness are used, not a global norm theorem
with other signature hypotheses.

Pullback to the original $`E`$-axis kills both auxiliary
boost coefficients. Its remaining coefficient and unit
$`dt`$ are exactly those of the binary odd kernel. The
Gaussian is the product of the binary Gaussian and the two
positive Gaussians. At definite places the same factorization
holds. Thus for every actual finite torus component,
```math
 \iota^*\Theta_{W_4,a}
       =\Theta_{E,a}\otimes\Theta_A\otimes\Theta_A .
 \tag{QA5}
```
No scalar or diagonal restriction is inserted.

The finite orthogonal pointwise fixer of
$`\phi_f\otimes\mathcal E_A\otimes\mathcal E_A`$ equals
that of the family QA1, by the same commuting-action orbit
argument as WR17. Intersect it with the stabilizer of
$`\widehat O_E\perp\widehat O_F^2`$ and call the resulting
compact $`K_4`$. It contains $`m_\beta\perp1\perp1`$.
The actual periods are defined on this marked quotient.

All target quotients at the specified levels are compact.
The theta kernel and its fixed derivatives have polynomial
growth at source cusps, so cusp decay permits differentiation
and integration under the integral. The classical lift
$`\Omega_4`$ is antilinear in its holomorphic source and
is a smooth closed one-form. QA5 and the same first-slot-linear
adjunction as HA give
```math
 \frac1{L_*}\int_{C_a}\Omega_4(h_f^{(4)})
                  =\langle H_a,f\rangle .
 \tag{QA6}
```

Use the actual full-group coefficient Riesz vector
$`Q_\Phi`$ of WR19. Its functional evaluates the binary
series at $`\Phi_{\mathfrak m}`$ and Hilbert index one.
Its coefficient is $`2/L_*`$, and the [physical Hilbert coefficient bound HB6](hilbert-km-curve-adjunction.md#9-the-explicit-coefficient-bound-and-remaining-curve-estimate) gives
```math
 \|Q_\Phi\|^2\le
       \|\Phi_{\mathfrak m}\|^2D_F^{-1/2}(255/j_1)^d.
```
Consequently $`h_4=h_{Q_\Phi}^{(4)}`$ satisfies
```math
 \|h_4\|^2\le
       \|\Phi_{\mathfrak m}\|^2D_F^{-3/2}(255/j_1)^d,
 \qquad
                         \int_\gamma\Omega_4(h_4)=2.
 \tag{QA7}
```
This is the actual principal cycle. No packet recovery
factor is present.

## 3. The exact Rallis range and character

Use [GQT v3](https://arxiv.org/pdf/1207.4709v3), whose
Section 2.5, Theorem 7.1 and Sections 11.1--11.7 were
actually read for this application. In their notation
```math
 n=2,\quad \epsilon_0=1,\quad m=4,\quad r=0,\quad
 d(n)=3,\quad s_{m,n}=(4-3)/2=1/2.
 \tag{QA8}
```
Here their $`n`$ is the dimension of the original symplectic
space, so the source group is $`Sp_2=SL_2`$, while the
doubled group is $`Sp_4`$. The lower-tower vanishing assumption
is empty at $`r=0`$. Theorem 11.4 applies because
$`3<4\le6`$ and $`r\le n`$.

For $`E=F(\sqrt D)`$, the signed discriminant of
$`N_{E/F}+u^2+v^2`$ is $`-D`$. Passing between the quadratic
matrix and polarization changes its determinant by $`2^4`$,
a square. Thus the actual GQT character is
```math
                  \chi_4=\chi_{F(\sqrt{-D})/F}.
 \tag{QA9}
```
It is not the ternary character $`\chi_W`$ of WR, nor
$`\eta_{E/F}`$. The quadratic field in QA9 is complex at
the primary place and split real at every other place.

GQT's orthogonal Tamagawa mass is one in Section 2.5;
Theorem 7.1 has anisotropic constant one at $`s_{m,n}>0`$.
Thus its target norm is already the full orthogonal
probability norm, and its Rallis prefactor here is one.
For a cuspidal source representation $`\pi`$,
Theorem 11.4 gives the standard degree-three value at one.
If the global theta block is nonzero, every local lift
occurs, and part (ii) says that this standard function
is holomorphic there. Zero global blocks may simply be
retained with their zero actual quadratic form. No nonzero
fixed-vector lift is inferred from an all-Schwartz statement.

The complete normalization in GQT is
$`Z_v^*(s)=Z_v(s)/L_v(s+1/2,\pi_v\times\chi_{4,v})`$.
In particular its good factors are not normalized to one.
The section at $`s=1/2`$ is the actual partial-Fourier
doubling section, with identity value
$`\delta(\varphi_1\otimes\overline{\varphi_2})(0)=\langle\varphi_1,\varphi_2\rangle_{\rm sd}`$
from their Section 11.3.

## 4. The real Gaussian factor

Use the same real Haar $`du\,dv/v^2\,dk`$ as WR, with
compact mass one and Cartan density $`4\pi\sinh(2t)\,dt`$.
The coefficient of each primary component in QA4 is
```math
 \langle\omega(a_t)\psi_i,\psi_i\rangle_{\rm sd}
                 =\frac1{8\pi}(\cosh t)^{-3}.
 \tag{QA10}
```
This follows by multiplying the four one-dimensional
Gaussian integrals, one with the linear polynomial.
At a definite place the Gaussian coefficient is
$`\frac14(\cosh t)^{-2}`$. The conjugate source of
holomorphic weight two has radial coefficient
$`(\cosh t)^{-2}`$. Compact characters cancel in the
literal source/Schwartz contraction.

Summing the three primary one-form components gives
```math
 \begin{aligned}
 j_{\rm split}
 &=\frac3{8\pi}\,4\pi
      \int_0^\infty\sinh(2t)(\cosh t)^{-5}\,dt=1,
 \\ j_{\rm def}
 &=\frac14\,4\pi
      \int_0^\infty\sinh(2t)(\cosh t)^{-4}\,dt=\pi,
                         \\ J_{\infty,4}&=\pi^{d-1}.
 \end{aligned}
 \tag{QA11}
```
For example the two integrals are respectively $`2/3`$
and one, by substituting $`u=\cosh t`$.
These are raw real zeta factors, not separately normalized
standard factors.

## 5. The unramified finite denominator

At a good finite place put $`q=|O_F/\mathfrak p|`$ and
$`\epsilon=\chi_{4,v}(\varpi)\in\{\pm1\}`$.
The self-dual integral rank-four indicator has coefficient
$`\epsilon^j q^{-2j}`$ at
$`a_j=\mathop{\rm diag}(\varpi^j,\varpi^{-j})`$.
Let $`\alpha^2`$ be a source Satake coordinate; choosing
either square root $`\alpha`$ gives the same following
even-distance formula:
```math
 \phi_\pi(a_j)=\frac{q^{-j}}{1+q^{-1}}
   \left(U_{2j}(x)-q^{-1}U_{2j-2}(x)\right),
 \qquad x=(\alpha+\alpha^{-1})/2,\quad j\ge1.
```
The [regular-tree distance recurrence LT9](tempered-ternary-local-matrix-bound.md#3-the-required-regular-tree-bound) gives this
formula from the normalized spherical Hecke eigenvalue
and $`\phi_\pi(1)=1`$. It is polynomial at the coincident
Satake parameters.

The cell volume is $`(1+q^{-1})q^{2j}`$. Set
$`t=\epsilon/q`$. The generating identity
```math
 \sum_{j\ge0}U_{2j}(x)t^j
               =\frac{1+t}{(1-\alpha^2t)(1-\alpha^{-2}t)}
```
therefore yields
```math
 \begin{aligned}
 Z_v(1/2)
 &=\frac{(1-t/q)(1+t)}
                {(1-\alpha^2t)(1-\alpha^{-2}t)}
 \\ &=\frac{L_v(1,\pi_v,\mathrm{std}\otimes\chi_{4,v})}
                  {\zeta_v(2)L_v(2,\chi_{4,v})}.
 \end{aligned}
 \tag{QA12}
```
The algebra first holds in a convergent parameter domain
and then as the same rational identity of Satake parameters.
This is exactly a good-place normalization statement;
no assertion of absolute convergence for every unitary
bad-place integral is made.

Define finite local matrices normalized to one at good places by
```math
 \mathcal Z_{\pi,v}^{\dagger}
       =\frac{\zeta_v(2)L_v(2,\chi_{4,v})}
              {L_v(1,\pi_v,\mathrm{std}\otimes\chi_{4,v})}
                       \mathcal Z_{\pi,v}(1/2).
```
Use their actual meromorphic-family definition where needed,
rather than dividing separately by a zero. The finite global
matrix is
```math
 \mathcal R_{\pi,4}=
 \frac{L_{F,\mathrm{fin}}(1,\pi,\mathrm{std}\otimes\chi_4)}
           {\zeta_{F,\mathrm{fin}}(2)L_{F,\mathrm{fin}}(2,\chi_4)}
          \bigotimes_{v\in S_f}\mathcal Z_{\pi,v}^{\dagger}.
 \tag{QA13}
```
It retains the full coupled finite coefficient space and
all automorphic multiplicities. On each actual global source
block it is positive semidefinite by the norm identity,
without claiming separate positivity of arbitrary local
factors. Put $`R_{\max,4}=\max_\pi\|\mathcal R_{\pi,4}\|`$
on the actual source, or retain its actual Rayleigh quotient.

## 6. Finite scale and physical source conversion

The [actual finite norm and indicator scales](odd-twisted-km-period.md#3-finite-norms-and-conductor-budgets)
give the binary isometric-embedding scale
$`(D_E M_{\mathfrak m}^2)^{-1/2}`$.
Each auxiliary line has scale $`(2^dD_F)^{-1/2}`$.
Hence the full indicator embedding has common scale
```math
 a_{\mathfrak m,4}
       =\frac1{2^dD_F\sqrt{D_E}\,M_{\mathfrak m}},
 \qquad
 \|\Phi_{\mathfrak m}\|^2a_{\mathfrak m,4}
       =\frac{\rho_{\mathfrak m}}{2^dD_F\sqrt{D_E}}
       =:a_{f,4}.
 \tag{QA14}
```
These are self-dual additive scales with the actual trace
character. All finite conductor and different data remain
inside the local matrices as well.

Use WR's conjugate-source linearized tensor. Polarization
and the doubling identity give, in a consistent product
source Haar and its factorized source norm,
```math
 \|\Omega_{4,\mathrm{ad}}(h_{\rm ad})\|_{[O(W_4)],\mathrm{prob}}^2
     =J_{\infty,4}a_{\mathfrak m,4}
         \sum_{\pi,\ell}
            \langle\mathcal R_{\pi,4}w_{\pi,\ell},
                                            w_{\pi,\ell}\rangle.
 \tag{QA15}
```
This is GQT's prefactor one, in contrast to WR's critical
ternary factor one half. Distinct source copies have zero
cross terms by the same open-doubling coefficient argument.

For the full modular compact the physical source conversion
is exactly
```math
 \|h_{\rm ad}\|^2=\tfrac12\|h\|_{\rm phys}^2,\qquad
 \Omega_{4,\mathrm{ad}}(h_{\rm ad})
                            =\tfrac12\Omega_{4,\mathrm{phys}}(h).
```
The field-dependent volume of the source quotient has not
been set to one: if a probability source Haar is used,
both of these conversions and the outer convolution Haar
must be changed together, as in WR13.
Combining QA7, QA11, QA14 and QA15 gives
```math
 \boxed{\quad
 N_4:=\|\Omega_{4,\mathrm{phys}}(h_4)\|_{\rm prob}^2
 \le
 \left(\frac{\pi}{2}\right)^{d-1}
 \frac{\rho_{\mathfrak m}}
      {D_F^{5/2}\sqrt{D_E}}\,
 R_{\max,4}\left(\frac{255}{j_1}\right)^d .
 \quad}
 \tag{QA16}
```

The whole orthogonal probability norm transfers to the
whole special-orthogonal probability norm by the [FD
ordered-pair argument](anisotropic-ternary-doubling.md#2-nontrivial-determinant-characters-vanish).
A rational ordered pair spans a
nondegenerate space because $`W_4`$ is $`F`$-anisotropic;
its orthogonal complement has dimension at least two,
and local determinant surjectivity kills every nontrivial
determinant character. This does not identify individual
genus components or remove the actual finite fixer.

QA16 itself supplies no hyperbolic-three-dimensional
marked-density estimate. Sections 7--9 give the actual tube
and retain its precise probability-to-physical density.
In particular its source field factors
must not be compared with a target volume that omits the
relative discriminant of $`F(\sqrt{-D})/F`$. The standard
function in QA13 is the actual $`SL_2`$ standard function.
A source-matched global $`GL_2`$ extension, adjoint
identification, finite-tempered estimates, and an arithmetic
bound for the resulting period inequality remain separate.
The construction still uses the Salem signature.

## 7. The integral rotational kernel

Let $`\Gamma_4`$ be the $`F`$-rational special-orthogonal
group at QA's actual finite pointwise fixer $`K_4`$, preserving
the primary negative-line orientation. It acts discretely
on hyperbolic three-space. The primary representation is
faithful: an $`F`$-matrix trivial at one embedding is trivial.
The scalar form $`\omega_4=\Omega_4(h_4)`$ is invariant,
smooth and closed, and its $`\beta`$-axis period is two.

If $`g\in\Gamma_4`$ preserves the oriented axis, it preserves
the primary $`E`$-plane. The $`F`$-linear off-diagonal
blocks vanish at the primary embedding and hence vanish
over $`F`$. On the $`E`$-plane its primary action is an
oriented time-preserving boost, so it commutes with
$`m_\beta`$. Since $`\beta`$ generates $`E/F`$, the same
centralizer calculation as [HG](hilbert-km-curve-adjunction.md#10-the-actual-short-ternary-tube-is-embedded) gives
```math
 g=m_b\perp R,\qquad
 b\in E^\times,\quad b\iota b=1,\quad
 R\in SO(u^2+v^2)(F).
 \tag{QG1}
```
Lattice preservation makes $`b`$ an integral positive
relative unit, so $`b=\beta^j`$, and makes
$`R\in SO(u^2+v^2)(O_F)`$.

Every such auxiliary matrix is
```math
 R=\begin{pmatrix}a&-b_0\\b_0&a\end{pmatrix},
 \qquad a,b_0\in O_F,\qquad a^2+b_0^2=1.
```
At every real embedding $`|a|,|b_0|\le1`$. If $`a\ne0`$,
its nonzero integral norm has absolute value at least one.
All its factors have absolute value at most one, so every
factor has absolute value exactly one. The primary value
of $`a`$ is therefore $`1`$ or $`-1`$, and injectivity
of that embedding makes $`a=\pm1`$ in $`F`$. Then
$`b_0=0`$. If $`a=0`$, then $`b_0=\pm1`$.
Consequently
```math
 SO(u^2+v^2)(O_F)=
       \{1,-1,J,-J\}\simeq C_4,\qquad
 J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
 \tag{QG2}
```
Extra roots of unity in $`F(i)`$ do not enlarge this
group unless their multiplication preserves this particular
$`O_F^2`$ lattice; QG2 proves that they cannot.

Every power of $`\beta`$ fixes the actual finite source.
It follows that the oriented-axis stabilizer is exactly
```math
 (\Gamma_4)_{\mathcal A,\mathrm{oriented}}
       =\beta^{\mathbb Z}\times C,\qquad
 C\subset C_4,\qquad w:=|C|\le4.
 \tag{QG3}
```
Here $`C`$ is the actual auxiliary subgroup fixing all
the finite coefficients. The element $`\beta`$ has
no normal rotational part.

An element of $`\Gamma_4`$ reversing the axis would send
the invariant scalar core integral to its negative. Since
that integral equals two, no such element exists. Thus
QG3 is the full axis normalizer at this pointwise-fixing
level. In contrast, no such scalar exclusion is asserted
for a larger quotient carrying a unitary coefficient bundle.

## 8. Disjoint tubes for these pure hyperbolics

Identify the primary identity component with
$`PSL_2(\mathbb C)`$. The element $`\beta`$ and all its
conjugates are pure hyperbolic translations of length
$`L_*`$: a lift has eigenvalues
$`e^{L_*/2},e^{-L_*/2}`$, with no rotational phase.

The primary input is Jørgensen's Proposition 1, printed
p. 87 of the [1979 paper](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6BDE9DE2806F4A5B5744938995A7EE85/S0008414X0001141Xa.pdf/div-class-title-comments-on-a-discreteness-condition-for-subgroups-of-sl-2-c-div.pdf),
actually reopened in its complex-matrix scope:
```math
 |\mathop{\rm tr}(A)^2-4|
       +|\mathop{\rm tr}[A,B]-2|\ge1
 \tag{QG4}
```
for a non-elementary discrete pair in $`SL_2(\mathbb C)`$.
The full inverse image of a discrete projective group is
discrete, so there is no lift ambiguity.

Suppose a point $`z`$ is at distance $`r\le1`$ from the
axis of a pure hyperbolic of length $`\ell\le1/10`$.
Move $`z`$ to the standard base point. A matrix taking
that point to the perpendicular foot, with the required
axis direction, has singular values $`e^{r/2},e^{-r/2}`$.
The other factors are in $`SU_2`$ and do not change
operator norms. Thus a positive-real-trace lift satisfies
```math
 \|A-I\|_{\rm op}\le e^r(e^{\ell/2}-1)
       \le e(e^{1/20}-1)\lt1/6.
 \tag{QG5}
```
The last bound is the same rational estimate as OT2:
$`e<3`$ and $`e^{1/20}-1\le1/19`$.

If two such axes have overlapping radius-one tubes,
their lifts have this bound at a common point. Writing
$`A=I+E_0`$, $`B=I+F_0`$ gives
```math
 [A,B]-I=(E_0F_0-F_0E_0)A^{-1}B^{-1},\qquad
 |\mathop{\rm tr}[A,B]-2|<4/25,
 \qquad
 |\mathop{\rm tr}(A)^2-4|<4/361.
 \tag{QG6}
```
These complex operator and trace estimates are unchanged
from the real calculation. Their sum is less than one.

Two pure hyperbolics with distinct axes in a discrete
complex group generate a non-elementary pair. If they
share exactly one ideal endpoint, put that endpoint at
infinity. They are then upper triangular with different
other fixed points. Their commutator is a nontrivial
unipotent; conjugation by powers of one pure hyperbolic
contracts its nonzero entry to zero, contradicting
discreteness. If they share no endpoint, their commutator
has trace different from two, as follows directly by
diagonalizing the first matrix (also stated on p. 90 of
the cited paper). This implies non-elementarity in the
paper's convention. Hence QG6 contradicts QG4 unless
the axes agree.

We have proved that the radius-one tubes about distinct
translated $`\beta`$-axes are disjoint whenever
$`L_*\le1/10`$. The normalizer quotient of the tube
therefore embeds in the actual marked quotient. By QG3,
the pure cyclic tube maps to it with degree $`w\le4`$.
This degree counts the rotational orbifold stabilizer
of the core, not a winding of its primitive length.

## 9. The scalar closed-form norm and the remaining bound

On the pure cyclic tube, cylindrical coordinates have
metric
```math
 dr^2+\sinh^2r\,d\theta^2+\cosh^2r\,ds^2,
 \quad 0\le r<1,\quad 0\le\theta<2\pi,\quad
                              s\in\mathbb R/L_*\mathbb Z.
```
Every parallel $`s`$-circle is homologous to the core.
Closedness makes its integral equal to two. Cauchy--Schwarz
in $`s`$ and then integration in $`r,\theta`$ yield
```math
 \|\omega_4\|_{\rm cyclic\ tube}^2
       \ge\frac4{L_*}A_3(1),\qquad
 A_3(1)=2\pi\int_0^1\frac{\sinh r}{\cosh r}\,dr
                            =2\pi\log\cosh1.
 \tag{QG7}
```
The pointwise estimate uses the longitudinal contribution
$`|\omega_s|^2/\cosh^2r`$ to the one-form norm and the
volume density $`\sinh r\cosh r`$.
Dividing by the actual rotational degree gives
```math
 \|\omega_4\|_{X_4,\mathrm{phys}}^2
                        \ge\frac{4A_3(1)}{wL_*}.
 \tag{QG8}
```

Define the actual marked density from the full $`SO(W_4)`$
probability quotient by
$`\mathcal V_{X_4}=V_{X_4}/m_{X_4}`$, retaining every
finite and real component and any oriented-cover conversion.
Positivity of the other component contributions gives
```math
 \|\omega_4\|_{X_4,\mathrm{phys}}^2
                 \le\mathcal V_{X_4}N_4.
```
Consequently the actual QA source satisfies
```math
 \boxed{\quad
 L_*\ge\frac{4A_3(1)}{w\mathcal V_{X_4}N_4}
 \ge
 \frac{4A_3(1)D_F^{5/2}\sqrt{D_E}}
      {w\mathcal V_{X_4}\rho_{\mathfrak m}R_{\max,4}}
       \left(\frac2\pi\right)^{d-1}
       \left(\frac{j_1}{255}\right)^d,\quad
 0\lt L_*\le1/10 .
 \quad}
 \tag{QG9}
```
All quantities refer to the same new quaternary source
and quotient. The form has a nonzero period, so its norm
is positive.

For the full lattice-stabilizer quotient the pointwise
axis rotations have order four. An axis reverser adds at
most another factor two. A unitary-bundle version must
therefore retain cyclic-tube degree at most eight and
the actual evaluation norm. The scalar reversal exclusion
cannot be imported to that bundle. No quotient-density
identity or rank estimate for such a bundle is asserted
here.

The exact density, finite matrices and standard value at one
remain to be controlled. The next sections compare the full
exponential coefficient cost with an auxiliary maximal-order volume.
No maximal-order volume substitutes for the marked density,
and the relative discriminant of the Clifford center
$`F(\sqrt{-D})`$ remains relevant. This is still a Salem
construction, not a proof for all reciprocal signatures.

## 10. The actual even Clifford algebra

Write $`E=F(\sqrt\Delta)`$, with $`\Delta=D`$ in QA9, and
$`K=F(\sqrt{-\Delta})`$. The sign of $`\Delta`$ is positive at
the primary real place and negative at the others. In particular
$`K`$ has one complex place and $`2d-2`$ real places.
The diagonal coefficients of $`W_4`$ are $`(1,-\Delta,1,1)`$.
In its Clifford algebra let $`e_i^2`$ equal these coefficients
and $`e_ie_j=-e_je_i`$ for $`i\ne j`$.
The central volume element $`z=e_1e_2e_3e_4`$ has
$`z^2=-\Delta`$, so the center of the even Clifford algebra is
$`K`$. The elements
```math
 I=e_1e_2,\qquad J=e_1e_3
```
satisfy $`I^2=\Delta`$, $`J^2=-1`$ and $`IJ=-JI`$.
They generate a quaternion algebra of dimension four over
$`K`$, hence all of $`C^0(W_4)`$, which has dimension eight
over $`F`$. Scaling $`I`$ by $`\sqrt{-\Delta}`$ gives
```math
 C^0(W_4)\simeq(\Delta,-1)_K\simeq(-1,-1)_K.
 \tag{CV1}
```
These are explicit $`K`$-algebra isomorphisms. Thus the algebra
is the base change of Hamilton's quaternion algebra over
$`\mathbb Q`$. It is ramified at every real place of $`K`$
and split at its unique complex place. Since $`d\ge2`$,
there is a real place, so it is a division algebra.

## 11. Finite quaternion ramification is charged to the relative discriminant

Hamilton's algebra over $`\mathbb Q`$ ramifies only at two
and infinity. At an odd prime, either $`-1`$ is a square,
or $`\mathbb Q_p(i)/\mathbb Q_p`$ is unramified and its
unit norm map is onto. In either case $`-1`$ is a norm,
so the quaternion algebra splits. At two its norm form is
the sum of four squares and is anisotropic: a primitive
integral zero would have four odd coordinates modulo four,
but then their squares sum to four modulo eight.
Its Brauer invariant at two is therefore $`1/2`$.

Local invariants multiply by the extension degree, including
for non-Galois extensions. This is the precise statement of
[Milne, *Class Field Theory*, version 4.03, III Theorem 2.1
and equation (29), printed pp. 103--105](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
actually reopened for this argument. A finite place $`w`$
of $`K`$ consequently ramifies in $`C^0(W_4)`$ exactly when
it lies above two and $`[K_w:\mathbb Q_2]`$ is odd.

For such $`w`$, its underlying $`F`$-place $`v`$ splits
in $`K/F`$: a quadratic local field extension would give an
even absolute degree. Thus $`-\Delta`$ is a square in
$`F_v`$, and $`E_v=F_v(i)`$. Moreover $`[F_v:\mathbb Q_2]`$
is odd, so its absolute ramification index is odd.
The extension $`F_v(i)/F_v`$ is ramified. Otherwise its
absolute ramification index would remain odd, although it
contains $`\mathbb Q_2(i)`$, whose ramification index is
two. This contradicts multiplicativity of ramification
indices. Hence $`v\mid\mathfrak d_{E/F}`$.

The two $`K`$-places above each such $`v`$ have norm
$`Nv`$. Put $`R_E=N_F\mathfrak d_{E/F}=D_E/D_F^2`$.
Then
```math
 \begin{aligned}
 P_{\mathcal B}
 &:=\prod_{w\in\mathop{\mathrm{Ram}}_f(C^0(W_4))}(Nw-1)
 \\ &\le\prod_{v\text{ below these }w}(Nv)^2
 \le R_E^2=\exp(o_B(d)).
 \end{aligned}
 \tag{CV2}
```
The last step is the [fixed-resultant relative-discriminant
bound RC3](relative-lvalue-damping.md#8-fixed-cyclotomic-resultants-remove-the-exponential-relative-discriminant-loss)
at $`M(P)\le B`$. No residue degree or high ramification
has been omitted. Thus the crude exponential cost from merely
locating ramification above two is unnecessary. The different
factor $`4^d`$ in the companion-field discriminant bound
$`D_K\le4^dD_E`$ remains present.

## 12. The auxiliary maximal-order volume

Let $`\mathcal O`$ be a maximal order in $`C^0(W_4)`$,
and let $`V_{\max}`$ be the curvature-minus-one volume of
$`\mathbb H^3/P\rho(\mathcal O^1)`$.
[Maclachlan--Reid, *The Arithmetic of Hyperbolic 3-Manifolds*,
Theorem 11.1.3 and equation (11.10), printed p. 336](https://www.lernmedien-shop.ch/annot/564C42696D677C7C393738303338373938333836387C7C504446.pdf?sq=1)
give
```math
 V_{\max}
 =\frac{D_K^{3/2}\zeta_K(2)P_{\mathcal B}}
              {(4\pi^2)^{2d-1}}.
 \tag{CV3}
```
The actual chapter and its conversion using
$`\mathop{\mathrm{Vol}}(SU_2)=8\pi^2`$ and the central
$`\{\pm1\}`$ were read. This is the norm-one maximal-order
group, not its normalizer or the pointwise-fixing quotient
in QA and QG.

Quadratic-extension Euler factors give
$`\zeta_K(2)\le\zeta_F(2)^2`$ place by place.
The [uniform Euler estimate LF7](relative-lvalue-damping.md#3-an-euler-product-with-subexponential-growth)
at $`\varepsilon=1`$ yields
$`\zeta_F(2)=\exp(o_B(d))`$. Therefore
```math
 V_{\max}
 =\frac{D_K^{3/2}}{(4\pi^2)^{2d-1}}\exp(o_B(d)).
 \tag{CV4}
```
The nonnegative logarithm of the omitted factor is
$`o_B(d)`$; both $`\zeta_K(2)`$ and $`P_{\mathcal B}`$
are at least one.

## 13. The precise remaining density and spectral cost

Multiply QA16 by this auxiliary volume and put
```math
 C_H=255/j_1,\qquad
 j_1=\int_{1/2}^{2}e^{-t}\,\frac{dt}{t}.
```
The [companion-field bound RC4](relative-lvalue-damping.md#8-fixed-cyclotomic-resultants-remove-the-exponential-relative-discriminant-loss)
gives
```math
 \frac{D_K^{3/2}}{D_F^{5/2}\sqrt{D_E}}
       \le\frac{8^dR_E}{\sqrt{D_F}}.
```
Combining this with RC3, CV2--CV3 and QA16 proves
```math
 V_{\max}N_4
 \le\frac{8\pi\rho_{\mathfrak m}R_{\max,4}}{\sqrt{D_F}}
       \left(\frac{C_H}{4\pi^3}\right)^d\exp(o_B(d)).
 \tag{CV5}
```
The numerical factor is exact, since
```math
 \frac{(4\pi^2)(\pi/2)^{d-1}8^d}{(4\pi^2)^{2d}}
       =8\pi\left(\frac1{4\pi^3}\right)^d.
```
The [saved unconditional discriminant bound LF12](relative-lvalue-damping.md#5-relative-conductor-and-exponential-damping)
is $`D_F\ge58.6^de^{-70}`$. Consequently
```math
 V_{\max}N_4
 \le8\pi e^{35}\rho_{\mathfrak m}R_{\max,4}
     \left(\frac{C_H}{4\pi^3\sqrt{58.6}}\right)^d
           \exp(o_B(d)).
 \tag{CV6}
```
No numerical quadrature is needed to bound this exponential
base. Splitting the defining integral at one gives
```math
 j_1\ge\log2\,(e^{-1}+e^{-2})>\frac{40}{121},
```
using $`\log2>2/3`$ and $`e<11/4`$. Since $`\pi>25/8`$
and $`\sqrt{58.6}>38/5`$,
```math
 4\pi^3\sqrt{58.6}\,j_1
 >4\left(\frac{25}{8}\right)^3\frac{38}{5}\frac{40}{121}
 >306,
 \qquad
 \gamma:=\frac{C_H}{4\pi^3\sqrt{58.6}}<\frac56.
 \tag{CV7}
```

Define the exact ratio
```math
                       J_4=\frac{\mathcal V_{X_4}}{V_{\max}}.
```
No replacement of the actual marked density has occurred.
The unestimated cost in QG9 is $`J_4R_{\max,4}`$.
A coefficient-bundle version must additionally retain its
actual evaluation or orbit-rank cost. CV6--CV7 retain the
entire exponential coefficient constant and the dyadic
companion-discriminant cost; they do not bound the actual
density ratio, finite matrices or standard value.

For example, a uniform estimate
$`J_4R_{\max,4}=\exp(o_B(d))`$ would close the Salem gap.
Along a Salem sequence with $`\alpha\to1`$, bounded-degree
finiteness forces $`d\to\infty`$, while
$`L_*\le\log\alpha\to0`$. CV6--CV7 would then imply
$`\mathcal V_{X_4}N_4\to0`$, since
$`0<\rho_{\mathfrak m}\le1`$.
This contradicts QG8 and the actual component comparison,
which give $`\mathcal V_{X_4}N_4\ge4A_3(1)/(wL_*)`$
with $`w\le4`$. The required estimate for the actual
geometric and spectral cost is not proved here. The other
reciprocal signatures still need their own cycle and
short-direction construction.

## Written-proof review and scope

The tensor researcher wrote and read QA1--QA16 and QG1--QG9.
The coordinating and three-flow researchers each read both
complete actual drafts and passed the mathematical and
normalization reviews. The cited BF local formula, GQT v3
normalizations and range, and the complex Jørgensen statements
were actually reopened at the passages specified above.
The saved HA, WR, HB, FD and OT dependencies were also checked.

The coordinating researcher wrote and read CV1--CV7.
The tensor and three-flow researchers each read the complete
actual draft, reopened the stated Milne and Maclachlan--Reid
passages, and passed its proof and source review. The all-signature
resultant input is an application of Bilu's established theorem,
proved and separately reviewed in RC1--RC5; only its Salem
specialization is used in the geometry here.

No new standalone volume formula, numerical test, Lean
verification or uniform Mahler bound is claimed. The tensor,
coordinating and three-flow researchers each read the complete
saved proof and all three navigation diffs and passed the final
review. The QA and QG mathematical markup was also checked
for exact equality with the reviewed drafts; the CV conversion
from the plain-text draft was checked in full.
