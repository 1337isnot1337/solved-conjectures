# Positive auxiliary adjunction for actual compact KM periods

**Partial research (2026-12-01).** This constructs a holomorphic source on
the positive auxiliary trace space whose Kudla--Millson lift has exactly
the same periods on every actual compact Salem torus component as the
original lift. The source norm decreases by $`D_F^{-1/4}`$.
No ambient norm is identified with a curve norm, and no global Hodge
exactness on a noncompact quotient is used.

The [Hilbert-variable continuation](hilbert-km-curve-adjunction.md)
constructs the closed form directly on the actual ternary curve.
It bounds the coefficient functional and proves an embedded tube
for primitive period at most $`1/10`$; its remaining estimate is
the actual marked curve-lift operator norm.

The actual finite vector is the [odd unit-cutoff vector CT7](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector), not the
zero-coset scalar source. All modular Petersson integrals below use the
same physical modular quotient, with no division by its area or index.

## 1. Source, quotient and positive auxiliary vector

Let $`E/F`$ be the saved Salem extension, $`[F:\mathbb Q]=d\ge2`$,
$`V_E=(E,\mathop{\mathrm{Tr}}_{F/\mathbb Q}N_{E/F})`$, of signature
$`(2d-1,1)`$. Let $`\phi_f`$ be CT7 and $`K_T^\chi`$ its exact finite
torus fixer. Write $`L_*=\log\beta`$ for the positive primitive period.
Use the TK4 normalization of the KM one-form, of modular weight
$`k_E=d`$.

Choose one finite-index congruence subgroup $`\Gamma\subset SL_2(\mathbb Z)`$
on which the finite Weil action preserves the line of $`\phi_f`$.
Let $`\eta_E`$ denote the resulting unitary multiplier in the
transformation law of the theta kernel. One may instead choose its
kernel. The finite torus action commutes with the Weil action, so the
same subgroup and multiplier work for every finite translate
$`\phi_a(x)=\phi_f(a^{-1}x)`$ in the actual positive packet.
No bound for $`[SL_2(\mathbb Z):\Gamma]`$ is asserted.

Take the positive auxiliary lattice
```math
 A=(O_F,Q_A),\qquad Q_A(u)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(u^2),
 \qquad B_A(u,v)=2\mathop{\mathrm{Tr}}_{F/\mathbb Q}(uv).
```
Its full discriminant-vector theta function $`\Theta_A`$ has weight
$`m=d/2`$ and unitary Weil type $`\rho_A`$. Its physical covolume is
$`c_A=\sqrt{D_F}`$. The [AC3--AC4 Poisson identity](positive-auxiliary-theta-contraction.md#2-a-positive-identity-throughout-the-upper-half-plane) gives, for every
$`\tau=u+iv\in\mathbb H`$,
```math
 w_A(\tau):=v^m\|\Theta_A(\tau)\|^2\ge c_A.
 \tag{KD1}
```
This is the complete auxiliary vector. No individual coset or scalar
theta component is substituted for it.

Let
```math
 S_E=S_d(\Gamma,\eta_E),\qquad
 S_C=S_{d+m}(\Gamma,\eta_E\otimes\rho_A).
 \tag{KD2}
```
The second space is vector-valued. When $`d`$ is odd, it is understood
on the inverse image of $`\Gamma`$ in the metaplectic group, with the
compatible weight and Weil central character. Its norm is still the
integral on the physical base $`\Gamma\backslash\mathbb H`$.
There is no extra factor two from counting the central fiber.

Both Petersson products are linear in the first slot:
```math
 \langle f,g\rangle_k
 =\int_{\Gamma\backslash\mathbb H}
       \langle f(\tau),g(\tau)\rangle\,v^k\,\frac{du\,dv}{v^2}.
```

## 2. The minimum-norm holomorphic adjoint solution

Multiplication by the auxiliary theta vector defines
```math
 T:S_E\longrightarrow S_C,\qquad Tg=g\otimes\Theta_A.
```
At every cusp the positive theta factor has at most polynomial growth
and the cusp factor has exponential decay. Thus $`Tg`$ is cuspidal.
These are finite-dimensional spaces at the specified fixed level.
By KD1,
```math
 \|Tg\|_C^2
 =\int_{\Gamma\backslash\mathbb H}|g|^2v^d w_A\,d\mu
 \ge c_A\|g\|_E^2,\qquad T^*T\ge c_A I.
 \tag{KD3}
```
For $`f\in S_E`$ define
```math
 g_f=(T^*T)^{-1}f,\qquad h_f=Tg_f.
```
Then
```math
 T^*h_f=f,\qquad
 \|h_f\|_C^2
 =\langle (T^*T)^{-1}f,f\rangle_E
 \le D_F^{-1/2}\|f\|_E^2.
 \tag{KD4}
```
The zero source space is harmless. This is the minimum-norm solution
of $`T^*h=f`$: every other solution differs from $`h_f\in\mathop{\mathrm{ran}}T`$
by an element of $`\ker T^*=(\mathop{\mathrm{ran}}T)^\perp`$.
This adjoint is taken between holomorphic Petersson spaces; it is not
pointwise tensor contraction.

## 3. Literal one-form factorization

Put $`V_C=V_E\perp A_{\mathbb Q}`$, of signature $`(3d-1,1)`$.
Let $`\iota:D_E\hookrightarrow D_C`$ send a negative line in $`V_E`$
to the same negative line in $`V_C`$.

Here is the normalization check. In a quadratic space of signature
$`(p,1)`$, choose $`B`$-orthonormal coordinates, with positive
coordinates $`x_1,\ldots,x_p`$ and one negative coordinate. Let
$`\omega_i`$ be the one-form dual to the boost interchanging the
$`i`$th positive coordinate and the negative coordinate. With
$`\varphi_0=e^{-\pi B_z(x,x)}`$, the KM formula is
```math
 \varphi_{\rm KM}
 =2^{-1/2}\sum_{i=1}^p
       \left(x_i-\frac1{2\pi}\frac{\partial}{\partial x_i}\right)
       \varphi_0\,\omega_i
 =\sqrt2\sum_{i=1}^p x_i\varphi_0\,\omega_i.
 \tag{KD5}
```
This is [Bruinier--Funke, *On the injectivity of the Kudla--Millson lift
and surjectivity of the Borcherds lift*, June 5, 2006 version](https://www.maths.dur.ac.uk/users/jens.funke/doubling-final1.pdf), printed
pp. 10--12, in particular the displayed construction on p. 11.
Those passages, including the boost metric and closedness/weight
statement, were actually read. Their Section 3 allows odd dimension.
We use the oriented negative-line component; no full disconnected
orthogonal-group invariance is silently imposed.

At the primary split plane $`Q=xy`$, its orthonormal positive
coordinate is $`(x+y)/\sqrt2`$. Hence KD5 restricts to
$`(x+y)e^{-\pi(x^2+y^2)}dt`$ at the base point. After the boost and
modular scaling this is precisely TK4, including its $`\sqrt v`$.
Thus no new scalar is introduced.

For $`V_C=V_E\perp A_{\mathbb Q}`$, pullback by $`\iota`$ kills all
boost one-forms in auxiliary positive directions. The Gaussian
factors, and the remaining summands in KD5 are exactly the
$`V_E`$ summands. Tensor factorization of the Weil representation
therefore gives the identity of theta one-forms
```math
 \iota^*\Theta_{{\rm KM},C,a}(\tau,z)
   =\Theta_{{\rm KM},E,a}(\tau,z)\otimes\Theta_A(\tau).
 \tag{KD6}
```
Here the finite $`C`$ coefficient family is $`\phi_a\otimes e_\mu`$
over every auxiliary discriminant coset. Its weight is
$`d+m=3d/2`$, rather than the weight $`3d/2-1`$ of the old scalar
Gaussian source.

## 4. Lifts and compact-cycle pairing

We choose the antilinear lift convention
```math
 \begin{aligned}
 \Omega_{E,a}(f)(z)
 &=\int_{\Gamma\backslash\mathbb H}
       \Theta_{{\rm KM},E,a}(\tau,z)\overline{f(\tau)}
                       v^d\,d\mu(\tau),
 \\ \Omega_{C,a}(h)(Z)
 &=\int_{\Gamma\backslash\mathbb H}
       \langle\Theta_{{\rm KM},C,a}(\tau,Z),h(\tau)\rangle
                       v^{d+m}\,d\mu(\tau).
 \end{aligned}
 \tag{KD7}
```
The coefficient pairing in the second line leaves a differential
one-form. The usual lift linear in $`f`$ is the complex conjugate of
this convention and has the same norms and absolute periods.

On every compact geometric set, the theta kernel and every fixed
derivative have polynomial growth at each modular cusp. This follows
from a positive Gaussian majorant on that compact set and the
fractional-lattice support of each of the finitely many transformed
finite Schwartz vectors. Cusp sources decay exponentially there.
Thus KD7 converges locally smoothly; differentiation and integration
over a compact parametrized cycle may be interchanged with it.
In particular the lifts are closed one-forms, by closedness of the
KM kernel. No assertion about a global geometric square-integrable
norm is needed for this argument.

Let $`C_a`$ be the actual positive compact torus component with its
oriented split parameter $`0\le t\le L_*`$ and compact archimedean
torus phases of probability mass one. Its image in the geometric
quotient is allowed to be immersed; the integration uses this
parametrization and its multiplicity. In these formulas the component
is realized on the fixed real axis using the finite vector $`\phi_a`$;
the label $`C_a`$ does not apply the finite translation a second time.
The [TK orbital calculation](odd-twisted-km-period.md#4-the-normalized-axis-kernel-and-its-orbit-integrals) and
[HF component normalization](hilbert-odd-torus-coefficients.md#4-positive-components-and-their-exact-factor-two) prove
```math
 H_a(\tau)=\frac1{L_*}\int_{C_a}\Theta_{{\rm KM},E,a}(\tau,z)
                  \in S_E .
 \tag{KD8}
```
The compact phases fix the negative line and the positive Gaussian
factors, so this notation agrees with HF's normalized axis period.
At every rational modular cusp the finite Weil transform remains
$`\beta`$-invariant, and the same positive-orbit/negative-orbit
calculation proves holomorphic cuspidality. Thus KD8 is the actual
holomorphic cycle series, not a holomorphic projection of a
nonholomorphic cycle series.

Fubini, KD6 and the holomorphic adjunction now give
```math
 \begin{aligned}
 \frac1{L_*}\int_{C_a}\iota^*\Omega_{C,a}(h_f)
 &=\langle TH_a,h_f\rangle_C
 \\ &=\langle H_a,T^*h_f\rangle_E
 =\langle H_a,f\rangle_E
 =\frac1{L_*}\int_{C_a}\Omega_{E,a}(f).
 \end{aligned}
 \tag{KD9}
```
Every displayed expression is antilinear in $`f`$.
The same $`h_f`$ works for all the actual components. Consequently
every finite weighted sum of their periods is also retained, with
exactly the HF normalization $`1/(2h_T)`$ when that packet probability
is used. The principal component still has its separate normalization.

## 5. Descent and the compact ternary curve

For the principal component, the finite coefficient family in KD6
lies in the finite-dimensional Schwartz space obtained from the
integral lattice $`\mathfrak m\oplus O_F`$. The other finitely many
packet translates lie in commensurable finite Schwartz spaces.
Intersecting their stabilizers, or retaining their respective
conjugate levels, gives an actual open compact finite source fixer.
The subgroup
$`K_T^\chi`$, acting on $`E`$ and trivially on the auxiliary factor,
fixes every coefficient in this family. The positive global unit
$`\beta`$ also fixes it. Thus the lifts and their restrictions descend
at an actual finite source level retaining the specified parametrized
period. This proves neither a maximal stabilizer assertion nor an
upper bound for the marked level index.

Over $`F`$, the form $`N_{E/F}(x)+u^2`$ has signature $`(2,1)`$
at the primary place and is definite at all other real places.
Its orthogonal group therefore gives the already constructed compact
arithmetic ternary curve, with the finite level intersected with the
source fixer just described. Its embedding in the rational trace
space is the [existing positive ternary realization](positive-auxiliary-holomorphic-source.md#1-the-positive-auxiliary-form-and-the-ternary-group); it is not a new
realization argument. The pullback of $`\Omega_{C,a}(h_f)`$ to this
actual curve is closed.

The odd source does not inherit the old scalar source's reversal
invariance. In particular, a scalar closed one-form invariant under
an axis-reversing element has zero oriented period. No such
invariance, no unoriented interval conversion, and no torsion-free
embedded collar are assumed here.

On this compact curve only, a further elementary Hodge reduction is
available. For a smooth closed one-form $`\omega`$, solve
$`\Delta u=d^*\omega`$ with mean zero and put
$`\omega_{\rm harm}=\omega-du`$. The right side has integral zero;
the compact scalar Laplacian is invertible on mean-zero functions.
Then $`\omega_{\rm harm}`$ is closed and co-closed, has every period
of $`\omega`$, and satisfies
```math
 \|\omega_{\rm harm}\|_{L^2({\rm curve})}
             \le\|\omega\|_{L^2({\rm curve})}.
 \tag{KD10}
```
For an orbifold one can make the same construction on a normal
torsion-free finite cover and average over its finite deck group;
take the normal core of a torsion-free finite-index subgroup.
Both norms must use the same physical or probability measure. This is a qualitative
fixed-curve statement; no bound for the covering degree is used.
Harmonic one-forms correspond to holomorphic and antiholomorphic
weight-two differentials on that curve.

## 6. What this comparison supplies

KD4 and KD9 give a bounded holomorphic source extension preserving
the actual compact periods. The proof does not require global
exactness of a nonharmonic form on the noncompact $`E`$ quotient.
It also gives no estimate for the pullback of the extended lift to
the marked curve. The actual curve norm, finite index and any
physical-to-probability volume conversion remain explicit tasks.

The argument is applicable abstractly whenever the actual compact
cycle theta series is holomorphic cuspidal and the auxiliary tensor
factor has KD1. The concrete construction and period statements here
are Salem-only. No all-reciprocal compact one-cycle source is inferred.
The [closed-form tube inequality](closed-one-form-period-tubes.md) uses the exact principal pairing in KD9 to give a conditional
period target retaining physical volume and actual tube overlap.
The old scalar Gaussian Rallis constants are not assigned to these
weight-$`d`$ KM one-form lifts.

## Written-proof review

The tensor researcher wrote and read the complete proof. The coordinating
and three-flow researchers independently read KD1--KD10 and passed the
mathematical review. The exact BF passages and the saved AC, PH, CT, TK
and HF dependencies were actually checked. The normal-cover wording
records the normal core used in the compact orbifold Hodge argument.
No old scalar norm is transferred, and no curve restriction estimate
is claimed. The coordinating researcher then read the complete saved proof and both
navigation changes and passed the final saved-file and navigation review.
No numerical tests or Lean verification are claimed.
