# The actual KM norm without a scalar modular-index loss

**Partial research (2026-12-01).** The full finite Weil orbit of the
actual odd Salem source gives a vector KM lift on the full modular
quotient. It removes the scalar modular-index loss while retaining the
same geometric quotient and primitive period. Its physical norm is
bounded explicitly. The resulting closed-form period inequality still
contains the actual orthogonal volume and tube-overlap multiplicity;
no uniform Mahler gap follows.

The scalar-source calculation in Sections 1--4 records the measure
comparison and the actual real and finite constants. Sections 5--7
use the Weil orbit to obtain the stronger period bound with no scalar
modular index or coefficient-dimension loss.

## 1. Actual scalar source and measures

Assume $`n=2d\ge8`$ and Salem signature $`(2d-1,1)`$. Use the trace
quadratic form $`Q=B/2`$, the [actual CT7 odd finite Schwartz function](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector)
$`\phi_f`$, and the TK4 normalization of the KM one-form. Its modular
weight is $`d`$.

Give $`K_{\max}=SL_2(\widehat{\mathbb Z})`$ finite Haar mass one.
Choose a compact open subgroup $`K_{\rm mod}\subset K_{\max}`$
preserving the line of $`\phi_f`$, including $`-I`$, and let
$`\eta`$ be its unitary line character. Put
```math
 I_{\rm mod}=[K_{\max}:K_{\rm mod}],\qquad
 \kappa_{\rm mod}=I_{\rm mod}^{-1},\qquad
 \Gamma_{\rm mod}=SL_2(\mathbb Q)\cap
                   (SL_2(\mathbb R)K_{\rm mod}).
 \tag{KA1}
```
The classical multiplier is chosen to agree with the transformation
law of the scalar theta kernel. Since $`-I`$ acts on the finite
Schwartz vector by a scalar, it belongs to the line fixer. Its
character is compatible with weight $`d`$. One may use the full
compact line fixer inside $`K_{\max}`$ or a specified smaller subgroup
with these properties. No bound for $`I_{\rm mod}`$ is assumed.

The source norm is the physical Petersson norm on
$`\Gamma_{\rm mod}\backslash\mathbb H`$. Real source Haar is
$`du\,dv/v^2\,dk`$, with $`SO(2)`$ of mass one. By strong approximation,
the finite factor in a fundamental-domain disintegration is
$`K_{\rm mod}`$; its mass is $`\kappa_{\rm mod}`$. The ordinary central
$`\{\pm I\}`$ identification gives
```math
 \|f_{\rm ad}\|^2
       =\frac{\kappa_{\rm mod}}2\|f\|_{\rm Pet}^2,\qquad
 \Omega_{\rm ad}(f_{\rm ad})
       =\frac{\kappa_{\rm mod}}2\Omega_{\rm cl}(f).
 \tag{KA2}
```
The second identity uses the invariant contraction of the theta
kernel and the conjugate source; its line characters cancel.
This is the [GN6 disintegration](slow-theta-norm.md#3-doubling-and-the-source-measure) with the finite compact mass
retained instead of set to one. Both sides use the antilinear
convention of KD7. Conjugating every lift gives the linear convention
with the same identities.

Let $`X`$ be a connected orthogonal quotient at an actual finite fixer
of $`\phi_f`$, restricted to the chosen time-oriented component.
Its hyperbolic metric has curvature $`-1`$. Write
$`V_X=\mathop{\mathrm{vol}}_{\rm phys}X`$. The probability one-form norm is
$`V_X^{-1}`$ times the physical squared norm.

## 2. The one-form matrix coefficient at the real place

In $`B`$-orthonormal coordinates use the Gaussian
$`\varphi_0(x)=e^{-\pi|x|^2}`$. Self-dual additive measure is ordinary
Lebesgue measure in these coordinates. By the actual BF formula
checked in [KD5](km-compact-cycle-adjunction.md#3-literal-one-form-factorization),
```math
 \varphi_{\rm KM}(x)=
   \sum_{i=1}^{2d-1}\psi_i(x)\omega_i,\qquad
 \psi_i(x)=\sqrt2\,x_i e^{-\pi|x|^2}.
 \tag{KA3}
```
The $`\omega_i`$ are an orthonormal boost coframe. At the primary
split plane, $`\sqrt2x_1=x_++x_-`$, so this is the literal TK4
normalization. Each $`\psi_i`$ has compact modular weight $`d`$.

The contraction entering the doubled one-form norm is
```math
 M_\infty^{\rm KM}(g)
   =\sum_{i=1}^{2d-1}
           \langle\omega_\infty(g)\psi_i,\psi_i\rangle.
```
For $`a_t=\mathop{\mathrm{diag}}(e^t,e^{-t})`$, the Weil action is
$`\omega(a_t)\psi(x)=e^{dt}\psi(e^t x)`$. Direct integration gives
```math
 \begin{aligned}
 \langle\omega(a_t)\psi_i,\psi_i\rangle
 &=2e^{(d+1)t}\int_{\mathbb R^{2d}}
       x_i^2e^{-\pi(e^{2t}+1)|x|^2}\,dx
 \\ &=\frac{2^{-d}}{2\pi}(\cosh t)^{-(d+1)}.
 \end{aligned}
 \tag{KA4}
```
In particular $`\|\psi_i\|^2=2^{-d}/(2\pi)`$.
The Gaussian integral in the first line uses
$`\int x_i^2e^{-\pi A|x|^2}dx=(2\pi)^{-1}A^{-d-1}`$.

Every holomorphic weight-$`d`$ cusp source generates copies of the
same real lowest-weight representation, whose normalized radial
coefficient is $`(\cosh t)^{-d}`$. The opposite compact characters in
the contraction cancel. Real Cartan Haar, in the normalization of
KA2 and MC10, is $`4\pi\sinh(2t)\,dt`$. Consequently the real
convolution on the lowest-weight source sector is exactly
```math
 \begin{aligned}
 j_{\rm KM}(d)
 &=\frac{(2d-1)2^{-d}}{2\pi}\,4\pi
       \int_0^\infty
          \sinh(2t)(\cosh t)^{-(2d+1)}\,dt
 \\ &=2^{2-d}.
 \end{aligned}
 \tag{KA5}
```
Indeed the integral equals $`2/(2d-1)`$. No multiplicity factor is
introduced: the real convolution acts by this same scalar on every
lowest-weight copy, and commutes with all finite right translations.

This is a direct calculation. BF Theorem 4.9 assumes $`q+\ell`$ even
and an even unimodular lattice. It is not literally specialized to
$`q=1,\ell=0`$ here. The general Schwartz-form construction and
convergent doubled identity, rather than that special norm formula,
are the inputs.

## 3. Convergent doubling for this actual one-form source

The scalar Schwartz function on $`V^2`$ obtained by contracting two
KM one-forms is
```math
 \Psi_\infty(x,y)=\sum_i\psi_i(x)\overline{\psi_i(y)}.
```
It is invariant under the full real orthogonal compact stabilizer;
the two orientation/spinor twists cancel. Its theta integral is in
the genus-two convergent range because
$`2d-r_{\mathbb Q}>3`$, with $`r_{\mathbb Q}=1`$. Moreover
$`s_0=d-3/2>3/2`$, so the genus-two Eisenstein series is absolutely
convergent as well.

The [ordered-pair stabilizer proof GN4](slow-theta-norm.md#2-the-doubled-kernel-is-the-same-on-every-component) applies to this Schwartz
function, without using its former Gaussian shape. For a
nondegenerate rational span of dimension at most two, the complement
has dimension at least $`2d-2\ge6`$. For a degenerate rank-two span,
the orthogonal Levi complement has dimension at least
$`2d-3\ge5`$. Its local determinant/spinor image is full. Thus every
nontrivial finite component character integrates to zero after
ordered-pair unfolding. The zero and rank-one orbits are treated as
in GN4. Absolute convergence justifies the sum. The doubled
probability kernel is therefore the same on every connected
component and on further source-fixing covers.

The probability Siegel--Weil coefficient is one in this range.
Unfolding against two cusp sources kills the closed orbit by their
unipotent constant terms. In the open orbit, partial Fourier
transform in the doubling polarization yields precisely
```math
 M_\infty^{\rm KM}(g_\infty)\,m_{\phi,f}(g_f),\qquad
 m_{\phi,f}(g)=\langle\omega_f(g)\phi_f,\phi_f\rangle_{\rm sd}.
 \tag{KA6}
```
All finite additive measures are self-dual for $`B`$. This also proves
square integrability of the lift. No cuspidality of the orthogonal
target is required.

The primary inputs actually reread are [BF Theorem 2.1](https://www.maths.dur.ac.uk/users/jens.funke/doubling-final1.pdf), printed
pp. 8--9, its KM contraction (3.2)--(3.3), and Propositions 4.1--4.7,
printed pp. 17--19. The open-orbit local integral is [Walls,
*The theta correspondence, periods of automorphic forms and special
values of standard automorphic L-functions*, arXiv:1501.01565v1](https://arxiv.org/pdf/1501.01565),
(3.1.3)--(3.2.3), printed pp. 14--15.
Those displayed statements and their surrounding convergent-range
normalization were actually read. We use the convergent unfolding,
not Walls's later theorem imposing a cuspidal target. BF's index
normalization in (4.4) is not substituted for KA2.

Define the finite scalar integral
```math
 W_f(\phi)=\int_{SL_2(\mathbb A_f)}
                |m_{\phi,f}(g)|\,dg.
 \tag{KA7}
```
It is finite by the estimate below. The finite convolution norm is
at most $`W_f(\phi)`$ on the entire unitary source representation.
KA5--KA6 therefore imply
```math
 \|\Omega_{\rm ad}(f_{\rm ad})\|_{\rm prob}^2
       \le 2^{2-d}W_f(\phi)\|f_{\rm ad}\|^2.
```
Applying both identities in KA2 yields the actual classical bound
```math
 \boxed{
 \ \|\Omega_{\rm cl}(f)\|_{\rm prob}^2
       \le 2^{3-d}I_{\rm mod}W_f(\phi)\|f\|_{\rm Pet}^2 .
 \ }
 \tag{KA8}
```
In particular the physical operator constant may be taken to be
```math
 C_{\rm KM}=2^{3-d}I_{\rm mod}V_X W_f(\phi).
 \tag{KA9}
```
There is neither a genus-class-number loss nor an omitted modular
index in these formulas.

## 4. The cutoff-vector finite cost

Let $`\mathfrak m`$ be the actual CT modulus,
$`M_{\mathfrak m}=N_E\mathfrak m`$, and use the even lattice
$`L_{\mathfrak m}=\mathfrak m`$. Set
```math
 D_{\mathfrak m}=D_E M_{\mathfrak m}^2,\qquad
 \rho_{\mathfrak m}
      =\prod_{w\mid\mathfrak m}(1-(Nw)^{-1}).
```
[CT11](odd-twisted-km-period.md#3-finite-norms-and-conductor-budgets) gives the exact coefficient norm
$`\|\Phi_{\mathfrak m}\|^2=M_{\mathfrak m}\rho_{\mathfrak m}`$.
In the full discriminant module,
```math
 m_{\phi,f}(g)=
   \langle M_{f,L_{\mathfrak m}}(g)\Phi_{\mathfrak m},
                              \Phi_{\mathfrak m}\rangle .
```
The [MC8 operator-norm integral](finite-weil-operator-bound.md#3-the-finite-adelic-operator-integral) consequently gives
```math
 \begin{aligned}
 W_f(\phi)
 &\le M_{\mathfrak m}\rho_{\mathfrak m}\,
        C_0D_{\mathfrak m}^{-1/2+\epsilon_n}
 \\ &=C_0\rho_{\mathfrak m}D_E^{-1/2}
                            D_{\mathfrak m}^{\epsilon_n},
 \qquad
 \epsilon_n=\frac2n+\frac{\log5}{(n-7)\log2},\qquad
 C_0=\frac{\zeta(2)\zeta(3)}{\zeta(6)}.
 \end{aligned}
 \tag{KA10}
```
The leading power of the modulus cancels against its actual
coefficient norm. This does not cancel $`I_{\rm mod}`$.

For a completely elementary budget use
$`D_E\le n^nM(P)^{2n-2}`$ and
$`M_{\mathfrak m}\le64^dM(P)^2`$. Then
```math
 D_{\mathfrak m}\le(64n)^nM(P)^{2n+2}.
```
For $`n\ge8`$, $`n\epsilon_n<21`$ and
$`(2n+2)\epsilon_n<48`$. Hence
```math
 W_f(\phi)
 \le C_0D_E^{-1/2}(64n)^{21}M(P)^{48}.
 \tag{KA11}
```
This upper bound applies to the actual CT vector and retains the
correct self-dual measure. It does not bound the line-fixer index or
the physical orthogonal volume.

## 5. The actual finite Weil orbit and evaluation dual

Let $`V_{\mathfrak m}=\mathbb C[A_{\mathfrak m}]`$, with its
orthonormal coset basis, and let $`\mathcal S`$ be its Schwartz
embedding. Thus
```math
 \langle\mathcal Sv,\mathcal Sw\rangle_{\rm sd}
       =D_{\mathfrak m}^{-1/2}\langle v,w\rangle,\qquad
 \mathcal S\Phi_{\mathfrak m}=\phi_f.
 \tag{VO1}
```
The finite Weil action $`\rho`$ of $`K_{\max}`$ is unitary. Define
```math
 U=\mathop{\mathrm{span}}_{\mathbb C}
            \{\rho(k)\Phi_{\mathfrak m}:k\in K_{\max}\}
                  \subset V_{\mathfrak m}.
 \tag{VO2}
```
Every orthogonal action fixing $`\phi_f`$ fixes $`\mathcal S(U)`$
pointwise, because it commutes with the Weil action. Conversely
$`\Phi_{\mathfrak m}\in U`$, so these pointwise orthogonal fixers are
exactly equal. This includes the actual finite orthogonal source
fixer, the finite torus fixer, and the positive primitive unit
$`\beta`$. No geometric level is changed. The same $`X`$, physical
volume $`V_X`$, parametrized geodesic of length $`L_*`$, and tube
overlap $`M_R`$ remain available.

For each modular and geometric argument define the $`U^*`$-valued
one-form by the complex-linear evaluation functional
```math
 \Theta_U(\tau,z)(v)=\theta_{\rm KM}(\mathcal Sv;\tau,z),
 \qquad v\in U.
 \tag{VO3}
```
Use the dual unitary type dictated by this identity. More explicitly,
global rational covariance gives
```math
 \Theta_U(\gamma\tau,z)(v)
   =j(\gamma,\tau)^d\,
       \Theta_U(\tau,z)\bigl(\rho_f(\gamma^{-1})v\bigr),
 \qquad \gamma\in SL_2(\mathbb Z).
```
Thus it is the ordinary evaluation dual, without replacing
$`\Phi_{\mathfrak m}`$ by its conjugate.
The central finite Weil action is scalar on the cyclic orbit, with
the same compatible parity as on $`\Phi_{\mathfrak m}`$.
The kernel is consequently a vector modular form of weight $`d`$ on
the full modular group. Each coefficient is a scalar closed one-form
on the same geometric quotient.

Set
```math
 H_U(\tau)=\frac1{L_*}\int_\gamma\Theta_U(\tau,z)\in U^*.
 \tag{VO4}
```
This vector-valued period is holomorphic cuspidal. It is enough to
check generators $`\rho(k)\Phi_{\mathfrak m}`$. Their Schwartz
functions have support in the fixed fractional lattice
$`L_{\mathfrak m}^\vee`$, remain $`\beta`$-invariant, and retain the
odd parity. The TK/HF orbit calculation applies to each: the
negative-primary norm orbits integrate to zero, and the positive
ones give holomorphic Fourier terms with exponential decay.
At every rational modular cusp another finite Weil translate remains
in $`U`$, giving the same conclusion. This is the actual transformed
cycle-series argument, not cuspidality of a generic theta kernel.

Evaluation at the original vector gives exactly the principal scalar
series:
```math
 h(\tau)=H_U(\tau)(\Phi_{\mathfrak m}),\qquad
 [q^d]h=\frac2{L_*},\qquad
 |h(\tau)|^2
       \le\|\Phi_{\mathfrak m}\|^2\|H_U(\tau)\|^2.
 \tag{VO5}
```
The norm on $`U^*`$ is dual to the abstract coefficient norm.
There is no sum of separate estimates or factor $`\dim U`$.

## 6. The full-modular vector adjoint

Let $`S_d(U^*)`$ be the cusp space for this actual unitary type on
$`SL_2(\mathbb Z)`$, with physical Petersson measure. Define
```math
 \Omega_U(f)=
  \int_{SL_2(\mathbb Z)\backslash\mathbb H}
       \langle\Theta_U(\tau),f(\tau)\rangle
                                  v^d\,\frac{du\,dv}{v^2}.
```
The locally smooth convergence and compact-cycle Fubini argument of
KD7 works coefficientwise in this finite-dimensional space. It gives
```math
 \frac1{L_*}\int_\gamma\Omega_U(f)
                  =\langle H_U,f\rangle_{\rm Pet}.
 \tag{VO6}
```
The scalar line fixer is no longer the source integration domain.
Finite $`K_{\max}`$ has Haar mass one, and invariant finite-vector
contraction gives
```math
 \|f_{\rm ad}\|^2=\tfrac12\|f\|_{\rm Pet}^2,\qquad
 \Omega_{\rm ad}(f_{\rm ad})=\tfrac12\Omega_U(f).
 \tag{VO7}
```
These are the vector-valued GN6 identities. The number of
coordinates multiplies neither one.

Let $`M_{f,L_{\mathfrak m}}(g)`$ be the full compressed matrix from
MC2, and put
```math
 \mathcal J_f=\int_{SL_2(\mathbb A_f)}
                    \|M_{f,L_{\mathfrak m}}(g)\|_{\rm op}\,dg.
```
For the $`U`$ source the finite kernel is its orthogonal compression
to $`U`$, or the corresponding dual transpose in the paired
convention. Its norm is at most the displayed full matrix norm.
No invariance of $`U`$ under a noncompact $`g`$ is needed.

The convergent doubling and ordered-pair component cancellation in
Section 3 apply to every pair of coefficient vectors and hence to
this matrix. The real scalar is KA5 on every lowest-weight copy.
The vector-valued unitary convolution estimate and VO7 therefore give
```math
 \boxed{\quad
 \|\Omega_U(f)\|_{X,\mathrm{phys}}^2
        \le2^{3-d}V_X\mathcal J_f\,\|f\|_{\rm Pet}^2.
 \quad}
 \tag{VO8}
```
This is a physical one-form norm at the actual unchanged geometric
level. No scalar Hecke basis, automorphic multiplicity or modular
index enters. The finite compression was bounded before restricting
to the cusp source.

## 7. The period bound with no scalar modular index

Apply the [closed one-form tube inequality](closed-one-form-period-tubes.md#2-actual-quotient-multiplicity)
to VO6, followed by duality on $`S_d(U^*)`$. With the actual overlap
$`M_R`$, it yields
```math
 \|H_U\|_{\rm Pet}^2
 \le\frac{M_R\,2^{3-d}V_X\mathcal J_f}
             {L_*A_{2d-1}(R)}.
 \tag{VO9}
```
For scalar or vector functions write the physical band norm as
```math
 \mathcal B_d(H)=
 \int_{[0,1)\times[1/(8\pi),1/(2\pi)]}
           \|H(\tau)\|^2v^d\,d\mu(\tau)
 =\int_{\mathcal B}\|H(u+iv)\|^2v^{d-2}\,du\,dv.
```
The [band Fourier and overlap proofs](closed-one-form-period-tubes.md#5-the-band-estimate-and-exact-period-target)
give
```math
 \frac{4J_d}{L_*^2}
 \le\mathcal B_d(h)
 \le\|\Phi_{\mathfrak m}\|^2\mathcal B_d(H_U)
 \le255\|\Phi_{\mathfrak m}\|^2\|H_U\|_{\rm Pet}^2.
 \tag{VO10}
```
For the last step the vector modular transformation is unitary, so
the same orbit count applies to $`v^d\|H_U\|^2`$. The first step uses
the actual scalar $`h`$, which is translation-periodic and has
coefficient $`2/L_*`$ at $`q^d`$. No assertion about integral Fourier
exponents of every coordinate of a general vector form is needed.

Consequently
```math
 L_*\ge
 \frac{4J_d A_{2d-1}(R)}
 {255M_R\,2^{3-d}V_X
                       \|\Phi_{\mathfrak m}\|^2\mathcal J_f}.
 \tag{VO11}
```
By MC8 and CT11, exactly as in KA10,
```math
 \|\Phi_{\mathfrak m}\|^2\mathcal J_f
 \le C_0\rho_{\mathfrak m}D_E^{-1/2}
                         D_{\mathfrak m}^{\epsilon_n}.
 \tag{VO12}
```
This is the same finite upper budget as KA10. The scalar modular
index has disappeared without introducing a new geometric level or
coefficient dimension.

To display the exact archimedean cancellation, put
```math
 \begin{aligned}
 P_d&=\frac{\Gamma(d-1,d/2)-\Gamma(d-1,2d)}{\Gamma(d-1)},
 \\ J_d&=\frac{\Gamma(d-1)P_d}{(4\pi d)^{d-1}},
 \\ I_d(R)&=\int_0^R\frac{\sinh^{2d-3}r}{\cosh r}\,dr,
 \\ A_{2d-1}(R)&=\frac{2\pi^{d-1}}{\Gamma(d-1)}I_d(R).
 \end{aligned}
```
Then VO11--VO12 give
```math
 \boxed{\quad
 L_*\ge
 \frac{2^{2-d}d^{\,1-d}P_dI_d(R)\sqrt{D_E}}
 {255C_0M_RV_X\rho_{\mathfrak m}
                         D_{\mathfrak m}^{\epsilon_n}}.
 \quad}
 \tag{VO13}
```
Both gamma factors and all powers of $`\pi`$ have cancelled.
The physical target volume and tube multiplicity remain the actual
ones. Replacing the finite norm by its upper budget only weakens the
lower bound, so the inequality direction is preserved.

For $`S=\sinh^2R`$, direct substitution gives
```math
 I_d(R)=\frac12\int_0^S\frac{z^{d-2}}{1+z}\,dz,\qquad
 \frac{S^{d-1}}{2(d-1)(1+S)}
       \le I_d(R)\le\frac{S^{d-1}}{2(d-1)}.
 \tag{KA14}
```
For fixed $`R`$, $`I_d(R)^{1/d}\to S`$, while $`P_d\to1`$.
The purely archimedean factor still has degree-root scale
$`S/(2d)`$. A uniform Mahler consequence therefore needs arithmetic
control of $`V_X`$ and $`M_R`$, or a stronger source-restricted
geometric comparison. No such control is supplied here.

## Written-proof review

The tensor researcher wrote the scalar-source normalization and
actual KM norm derivation KA1--KA14. The coordinating and three-flow
researchers independently read its complete proof and passed the
mathematical and normalization reviews; the named BF and Walls
passages and the saved GN, MC and CT dependencies were actually
checked. The coordinating researcher then wrote the finite-Weil-orbit
refinement VO1--VO13. The tensor and three-flow researchers
independently read its complete proof and passed its mathematical
review. The explicit dual transformation law and band measure above
record the conventions checked in those reviews.

All actual arithmetic cycle and source claims remain Salem-only.
The volume and overlap estimates needed for a uniform gap, and the
other reciprocal signatures, remain open. No numerical tests or
Lean verification are claimed. The coordinating researcher then read
the complete saved proof and all three navigation changes and passed
the final saved-file and navigation review.
