# The aligned genus displacement and the actual binary cusp support

**Research continuation, 1 December 2026.** This identifies the rational
cusp approached by the positive transverse displacement in
[the genus growth calculation](genus-growth-and-mass-in-transverse-disks.md).
It retains the actual different translate, determinant signs, finite
line fixer and classical coefficient scalar. The frequency ideal is
the codifferent. A coefficient attaining its ideal norm is not
automatically available.

Put $`\theta=\beta-\beta^{-1}`$, $`\tau=\theta^2`$,
$`a_\sigma=\sqrt{|\sigma(\tau)|}`$,
$`T_0=|N_{F/\mathbb Q}\tau|`$, and $`D=D_F`$.
Use the literal [HZ embedding and real section](holomorphic-toric-genus-coefficient.md),
the [different translate and compact fiber](all-binary-compact-fiber.md),
and the probability-orthonormal binary character basis of
[AC](all-binary-genus-covariance.md). Write the finite different idele
as $`d_f=(d_v)`$, with $`(d_f)=\mathfrak D_F`$, and set
$`b_f=\mathop{\rm diag}(d_f^{-1},1)`$.

## 1. The positive squeeze approaches infinity

At a definite place write $`z=a+i a_\sigma b`$. The row entering
the Godement polynomial is
```math
(0,1)\iota(a+b\theta)M_\sigma=(a_\sigma b,a),\qquad
M_\sigma=\mathop{\rm diag}(a_\sigma,1).
```
Thus its complex linear form is $`i\bar z`$. The aligned right
translate is exactly
```math
h_\sigma=\mathop{\rm diag}(e^{t_\sigma/2},e^{-t_\sigma/2}),
\qquad t_\sigma\ge0.                                             \tag{CS1}
```
Indeed that row's linear form after multiplication by $`h_\sigma`$
is
```math
i\bigl(\cosh(t_\sigma/2)\bar z-
                 \sinh(t_\sigma/2)z\bigr).
```
This is the $`\alpha>0,\beta_0<0`$ choice whose angular coefficients
are positive in the genus growth calculation. If
$`k_\sigma=\mathop{\rm diag}(u_\sigma,1)`$, $`u_\sigma\in\{1,-1\}`$,
the negative sign interchanges $`z`$ and $`\bar z`$ in this expression.
The same real diagonal squeeze works for both signs.

There is no primary squeeze. The norm-one primary element has
eigenvalues $`e^s,e^{-s}`$, and hence
```math
\iota(t_s)M_0k_0=
\begin{pmatrix}
u_0a_0\cosh s&a_0\sinh s
\\u_0\sinh s&\cosh s
\end{pmatrix}.
```
Its action on $`i`$, together with the definite actions, gives
```math
\begin{aligned}
x_0(s)&=a_0\tanh(2s),& y_0(s)&=a_0\mathop{\rm sech}(2s),
\\x_\sigma&=0,&y_\sigma&=a_\sigma e^{t_\sigma}\quad(\sigma\ne0).
\end{aligned}                                                     \tag{CS2}
```
Here the actual signed imaginary coordinate is $`u_\sigma y_\sigma`$;
each $`y_\sigma`$ in CS2 is positive. Passing from a positive
determinant matrix to its determinant-one representative multiplies
it by a central scalar and does not alter these coordinates.
With $`H=\sum_{\sigma\ne0}t_\sigma`$, the product height at the
rational cusp infinity is
```math
Y(s)=\prod_\sigma y_\sigma
       =\frac{\sqrt{T_0}\,e^H}{\cosh(2s)}.                       \tag{CS3}
```
The reciprocal squeeze approaches zero instead; it is not the
positive-coefficient choice in CS1.

## 2. The finite cusp width has no different ideal factor

The actual binary function on this fiber is
```math
b_\nu(g)=\Xi_\nu(gk b_f^{-1}),
```
with the same finite CT vector. By
[SU1--2](binary-multiplier-and-centered-covariance.md#4-the-actual-adapted-binary-line-fixer),
its original determinant-one line fixer is
$`b_f K_0(\mathfrak n)b_f^{-1}`$. Right translation by $`b_f^{-1}`$
makes the fixer $`K_0(\mathfrak n)`$. The finite diagonal unit
$`k_f`$ normalizes this group. Its upper integral unipotents fix
the vector pointwise, since the relative CT support has integral norm.
The actual relative quaternion section likewise has right
$`n(O_v)`$ invariance: its seed $`1_{2O_B}`$ has integral norm.
Consequently a common level for the binary forms and products can
be chosen inside $`\mathrm{SL}_2(\widehat O_F)`$ and containing
$`n(\widehat O_F)`$.

At this identity finite component the containing maximal lattice
is therefore $`O_F^2`$, and the cusp translation ideal is exactly
$`O_F`$. Finer common compact fixers do not change the following
geometric assertion. For an integral determinant-one matrix with
lower-left entry $`c\ne0`$, the signed upper/lower half-plane
height formula gives
```math
Y(\gamma z)\le\frac{1}{|N(c)|^2Y(z)}\le\frac1{Y(z)}.
```
Thus $`Y>1`$ is disjoint from its nonparabolic translates. Units
and translations are still divided out within this cusp.

For the shortened grid of the genus growth calculation,
$`|s_j|\le5c_A LQ`$, where $`Q=o(\log D)`$ and $`L\to0`$.
If $`H=A\log D`$ with fixed $`A>0`$, CS3 gives uniformly
```math
Y(s_j)\ge\sqrt{T_0}\,D^{A-o(1)}.                                \tag{CS4}
```
In particular every grid point, not just a maximizing one, is
deep in this rational cusp. This is a product-height assertion;
it does not require every individual $`y_\sigma`$ to grow.

## 3. The exact frequency ideal and additional support conditions

Let $`\mathcal J=\mathfrak D_F^{-1}`$. Periodicity under
$`n(O_F)`$ gives the classical expansion
```math
f_\nu(x,y)=\sum_{\substack{\xi\in\mathcal J
                         \\u_\sigma\sigma(\xi)>0\ \text{for all }\sigma}}
A_{\nu,\xi}\,
\exp\!\left(2\pi i\sum_\sigma\sigma(\xi)x_\sigma
             -2\pi\sum_\sigma|\sigma(\xi)|y_\sigma\right).
                                                                    \tag{CS5}
```
The signs specify the actual mixed lowest/highest weight types.
The ideal $`\mathcal J`$ contains the support; CS5 does not assert
that every element in that sign cone occurs.

For the literal local Whittaker integral, [RT1--2](relative-rankin-transport-and-division.md#1-the-same-character-transport-for-both-actual-schwartz-functions)
and the diagonal commutation give the relative-character argument
```math
y_v=\xi d_v u_v.                                                   \tag{CS6}
```
If $`y_v=N(u)`$, the local integral is $`|y_v|_v^{1/2}`$ times
the unit-mass torus integral of
$`\Phi_v(\bar u\,t^{-1})\Lambda_{\nu,v}(tu)^{-1}`$.
The discriminant factor in the diagonal Weil formula is one
on this norm domain. The norm of the argument of $`\Phi_v`$ is
$`y_v`$. Thus a nonzero coefficient necessarily satisfies
```math
y_v\in N(O_{E_v})\setminus\{0\},\qquad
y_v\in N(O_{E_v}^{\times})\quad(v\mid2\mathfrak d_{E/F}).          \tag{CS7}
```
In particular
$`\mathfrak n_\xi=(\xi)\mathfrak D_F`$ is an integral ideal,
prime to the CT cutoff primes. At an inert relatively unramified
prime outside that cutoff, $`v(\xi)+v(\mathfrak D_F)`$ must be
nonnegative and even. The finite unit $`u_v`$ affects norm-unit
conditions and phases, but not these valuations. At split primes
the finite orbital sum may also cancel; support is not determined
by valuations alone.

The [GR8 real Whittaker normalization](global-rankin-probability-normalization.md#4-the-exact-real-integral)
contributes $`2|N\xi|^{1/2}`$. The product of the finite absolute
factors in CS6 is
```math
\prod_{v<\infty}|\xi d_vu_v|_v^{1/2}
                  =D^{-1/2}|N\xi|^{-1/2}.
```
Consequently the classical coefficient has the common scalar
$`2/(hL\sqrt D)`$ times its actual finite orbital sum and unit
phases. The same split-coset count as
[HF8--9](hilbert-odd-torus-coefficients.md#3-finite-support-independence-of-choices-and-coefficient-bounds)
gives
```math
|A_{\nu,\xi}|\le\frac{2}{hL\sqrt D}\,
                           \tau_F(\mathfrak n_\xi),\qquad
\sum_\nu|A_{\nu,\xi}|^2
      \le\frac{4}{hL^2D}\tau_F(\mathfrak n_\xi)^2.                \tag{CS8}
```
This keeps the same character basis and probability input norm.

If $`|N\xi|=N(\mathcal J)=1/D`$, integrality forces
```math
(\xi)\mathfrak D_F=O_F.                                         \tag{CS9}
```
It therefore requires a principal different. Hecke's theorem used
in the compact-fiber proof says that its ordinary class is a
square, not that it is principal. Even in the principal case the
sign cone and all finite norm-unit conditions in CS7 must hold.
If they do hold, every local orbital sum has one compact coset
of mass one. Its integrand is constant on that coset by CT's
unit-line covariance and the restriction of the packet character
to $`T(O_v)`$; its constant value has modulus one. Then equality holds in
CS8 with $`\tau_F(\mathfrak n_\xi)=1`$.
Without these conditions there is no protected minimal-norm
coefficient. Even the index $`\xi=1`$ is zero if a relatively
good inert place has odd different exponent.

## 4. A protected square family in the actual fractional ideal

Keep the exact DH factorization before replacing its norm-unit
factors by coset representatives. Write
```math
\mathfrak D_F^{-1}=(r)I^2,\qquad
z_vO_v=I_v,\qquad
u_v=\frac{d_v^{-1}}{r z_v^2},\qquad
u_\sigma=\mathop{\rm sgn}\sigma(r).
```
At finite places $`k_fb_f^{-1}=\mathop{\rm diag}((rz_f^2)^{-1},1)`$.
Left multiplication by the rational matrix
$`\mathop{\rm diag}(r,1)`$ therefore changes it to
$`\mathop{\rm diag}(z_f^{-2},1)`$. At infinity it replaces the
signed coordinate by $`\sigma(r)x_\sigma+i|\sigma(r)|y_\sigma`$,
which is in the upper half-plane.

For this finite diagonal, take the norm lift $`z_f^{-1}\in\mathbb A_F^\times`$
inside $`\mathbb A_E^\times`$. The literal GS action is
```math
L(z_f^{-1})\omega(m(z_f^{-2}))\Phi
      =|z_f|_f^{-1}\Phi(z_f^{-1}\,\cdot)
      =N(I)\Phi_I,\qquad \Phi_I(x)=\Phi(z_f^{-1}x).
```
The character of this norm lift is a common unit scalar for all
packet characters, since the chosen extensions of $`\nu`$ are trivial on
$`\mathbb A_F^\times`$. The real classical weight-one factor is
$`|Nr|^{1/2}`$, and
$`N(I)|Nr|^{1/2}=D^{-1/2}`$. Thus, up to that common unit scalar,
the classical shifted packet is exactly $`D^{-1/2}`$ times the
same probability character packet for $`\Phi_I`$, evaluated in
the displayed $`r`$-scaled real coordinates. The finite function
$`\Phi_I`$ takes values $`0,\pm1`$ and is supported on
$`I O_E`$. No new Hecke normalization occurs. Replacing $`k`$
by its AB norm-unit representative merely changes the input
character basis by the already proved diagonal unitary.

Let $`0\ne x\in I`$ and suppose the integral ideal
$`\mathfrak a_x=(x)I^{-1}`$ is prime to $`2\mathfrak d_{E/F}`$.
Put $`\xi=r x^2`$. Then
```math
\xi d_vu_v=(x/z_v)^2,\qquad
\mathfrak n_\xi=\mathfrak a_x^2,\qquad
|N\xi|=D^{-1}N(\mathfrak a_x)^2.                                \tag{CS10}
```
The sign and unit-norm tests are automatic. In fact the full binary
coefficient vector at this index satisfies
```math
\sum_\nu|A_{\nu,\xi}|^2\ge\frac4{hL^2D}.                         \tag{CS11}
```

Here is the parity argument with its ideal class retained. In the
principal positive period for $`\Phi_I`$, group exact-norm
generators $`y\in I O_E`$, $`Ny=x^2`$, by the integral ideals
$`\mathfrak a_y=(y)(I O_E)^{-1}`$. Such ideals have relative
norm $`\mathfrak a_x^2`$. Their exact-norm generators differ by
$`\pm\beta^j`$, so each contributes $`+2/L`$ or $`-2/L`$.
At cutoff primes $`y/z_v`$ is a unit and its norm is the square
$`(x/z_v)^2`$. CT's conjugation identity is therefore
```math
\Phi_I(\bar y)=\Phi_I(y),
```
since the ratio of its local quadratic characters is
$`(-1,N(y/z_v))_v=1`$. At the other primes both indicators are
one, and the primary signs of $`y`$ and $`\bar y`$ agree.
Conjugate unequal ideals contribute equal signs. The unique
conjugation-fixed integral ideal of relative norm
$`\mathfrak a_x^2`$ is $`\mathfrak a_xO_E`$: compare its two
valuations at split primes and its single valuation at inert or
ramified primes. It has the required generator $`x`$.
The principal coefficient, in units of $`2/L`$, is consequently
odd. The input $`\sqrt h\,1_{\{1\}}`$ has probability norm one
and gives this principal period divided by $`\sqrt h`$.
The exact $`D^{-1/2}`$ scalar proves CS11.

Cutoff-primitive elements of $`I`$ exist by the Chinese remainder
theorem for the invertible ideal. No uniform norm or shape bound
for such an element is claimed. This supplies protected coefficients
in the actual cusp, but CS10 still does not supply a coefficient
of norm $`1/D`$ unless the needed ideal class can be trivialized.

## 5. What cusp coefficients say about the evaluation ratio

Choose an orthonormal basis of the actual projected weight-three
output space, and let $`C_{j,\xi}`$ be its classical cusp coefficients.
For the exponential in CS5 write $`e_\xi(x,y)`$. In the same
unitary frames, the two squared evaluation norms are exactly
```math
K_0=Y\sum_\nu\left|\sum_\xi A_{\nu,\xi}e_\xi(x,y)\right|^2,
\qquad
\kappa_0=Y^3\sum_j\left|\sum_\xi C_{j,\xi}e_\xi(x,y)\right|^2.
                                                                    \tag{CS12}
```
Every fixed-source series converges on this cusp. The same formula
applies to a projected subspace: its orthonormal basis and Petersson
coefficient Gram are retained. In particular $`K_0/\kappa_0`$
contains the explicit factor $`Y^{-2}`$. A genus value of order
$`Y`$ cancels that factor in the point-evaluation inequality.
An estimate still requires the actual coefficient Gram ratio,
including possible different leading frequencies and horizontal
cancellation. Neither a large product height nor the bound CS8
supplies a lower bound for it.

## Review scope

The author read the complete saved HZ real transform and reopened
the actual AB/DG fiber, CT cutoff, RT transport, SU cusp and
GR/HF coefficient interfaces used here. The row calculation fixes
the orientation of the positive squeeze explicitly. The coordinating
reviewer read and passed all 304 lines of the initial saved proof,
including the rational DH rescaling and fractional-ideal parity,
and requested the explicit compact-coset constancy clarification
above. The author also read the entire related finite-cusp cutoff
proof and its later principal-cusp continuation: the Laguerre
packing certificate, the absolute cutoff tails, the relative
rank-one estimate and the entire-region mass bound were checked
with the actual Haar and source constants. These are written-proof
reviews; only the displayed exact integer packing certificate was
executed as a computation. The coordinating review of the final
clarification and this receipt remains separate. This note asserts no
uniform leading-coefficient concentration, Petersson Gram lower
bound or genus-product lower bound. No new external theorem or
floating-point computation is used as proof evidence.
