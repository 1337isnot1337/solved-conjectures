# The principal torus component, its packet, and the exact regulator cost

**Partial research (2026-11-30).** This note gives the exact
principal-component support, packet Parseval formula and
class-number/regulator normalization for the Salem norm-one torus.
It identifies a remaining packet second-moment estimate that would
give an absorbable primitive-period loss. That estimate is explicitly
conditional. A [local convolution continuation](packet-convolution-restriction.md)
gives a fixed-lattice packet restriction bound with explicit
ambient-volume cost; no uniform bound for that cost or Mahler gap
is proved.
An [auxiliary theta comparison](all-signature-axis-theta-transfer.md)
transfers this packet's full vector remainder to a specified ternary
packet kernel on the standard modular domain. It has explicit norm
constants and preserves the required finite-data averaging; a bound
for the new kernel remains separate.

## 1. Scope and the classical seesaw dependency

Keep the Salem trace setup: $`E/F`$ quadratic,
$`[F:\mathbb Q]=d`$, $`F`$ totally real, $`E`$ of signature
$`(2,d-1)`$, and
$`Q(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(x\iota(x))`$.
Let $`T=\mathop{\mathrm{Res}}_{F/\mathbb Q}R^1_{E/F}\mathbb G_m`$
and
```math
 K_{T,f}=\{a\in\widehat{\mathcal O}_E^\times:a\iota(a)=1\},
 \qquad
 C_T=T(\mathbb Q)\backslash T(\mathbb A_f)/K_{T,f},
 \qquad h_T=|C_T|.
```
This is the wide torus class group. In the Salem case it agrees
with the positive-real-component version: $`-1`$ is an integral
norm-one unit and reverses the only split real sign. We do not
assert that agreement in arbitrary reciprocal signature.

Write $`U^1`$ for the integral relative-unit group. Its
logarithms at the expanding real embedding form $`L_*\mathbb Z`$,
with $`L_*>0`$; its torsion order is $`\omega=2`$,
since $`E`$ has a real embedding. All real packet components
have this same primitive logarithmic period. The continuous compact
torus has Haar mass one. Each component receives conditional
probability, and the packet receives probability $`1/h_T`$
times the sum of those component probabilities.

For the classical framework and its measure conventions, use
[Romain Branchereau, *Kudla Millson lift of toric cycles and restriction of Hilbert modular forms*, author version January 12, 2025](https://romain-branchereau.github.io/Hilbert%20restrictions_revised_final.pdf),
Section 3.4, especially (3.42)--(3.50) and (3.59)--(3.63).
Those actual pages were read. The source treats the Kudla--Millson
form, an odd torus character and modular weight $`d`$.
Our scalar Gaussian has weight $`d-1`$ and an unoriented
probability period. The common Weil representation and Fubini give
the scalar seesaw, but the source's holomorphic-cusp conclusion and
its cycle normalization are not substituted for our scalar period.

A separate [odd finite-vector construction](odd-twisted-km-period.md)
now gives a genuine weight-$`d`$ Kudla--Millson period in the Salem
case. Its normalized principal positive component begins with
$`2q^d/L_*`$: every negative-primary orbit integrates to zero,
and AM--GM isolates relative norm one at scalar index $`d`$.
The construction retains the primitive positive unit period and gives
an explicit integral Schwartz modulus and coefficient cost.
Its Petersson norm and full modular level remain separate; none of
the scalar Gaussian norm estimates below is transferred to it.

Choose a finite representative $`a_c\in T(\mathbb A_f)`$
for each $`c\in C_T`$, with $`a_1=1`$, and put
$`L_c=E\cap a_c\widehat{\mathcal O}_E`$.
This is an integral quadratic lattice in the same genus as
$`\mathcal O_E`$. Its relative norms lie in $`\mathcal O_F`$,
because $`N(a_c)=1`$. Use the finite isometry $`a_c`$
to identify discriminant modules. When a vector theta kernel is
needed, average it over $`O(A_L)`$, which commutes with the
Weil action and fixes its zero component. This makes it invariant
under the entire $`K_{T,f}`$. Equivalently restrict source cusp
forms to the $`O(A_L)`$-invariant subspace; the
[coefficient representative from GN8](slow-theta-norm.md#4-one-positive-index-coefficient-without-a-dimension-loss)
belongs to that subspace.

## 2. Exact support of relative norm one

If $`x\in L_c`$ has $`N_{E/F}(x)=1`$, then
$`a_c^{-1}x`$ is locally integral and has norm one.
Its inverse is $`\iota(a_c^{-1}x)`$, hence is locally
integral too. Thus $`a_c^{-1}x\in K_{T,f}`$, and $`c`$
is principal. Conversely the principal component has all
$`x\in U^1`$. Therefore
```math
 \{x\in L_c:N_{E/F}(x)=1\}
 =
 \begin{cases}
 U^1,&c=1,
 \\ \varnothing,&c\ne1.
 \end{cases}
 \tag{TC1}
```
This is a statement about relative norm $`\beta=1`$ in $`F`$,
not about the whole scalar Fourier index
$`\mathop{\mathrm{Tr}}(\beta)=d`$: negative-primary
$`\beta`$ can also have trace $`d`$ and contribute to
that scalar coefficient.

For $`\tau=u+iv`$, take the
[scalar theta normalization](slow-theta-kernel.md#1-quadratic-form-weil-type-and-theta-normalization)
```math
 \Theta_c(\tau,z)=\sqrt v\sum_{x\in L_c}
              e^{2\pi iuQ(x)-2\pi vQ_z(x)}.
```
On the Cartan axis, for a relative unit with logarithm $`jL_*`$,
```math
 Q_{\gamma(t)}(x)=d-1+\cosh(2(jL_*-t)).
```
There are $`\omega`$ units for each logarithm. Let
$`\Theta_{c,1}`$ denote only the relative-norm-one subseries.
Positive Tonelli and
[exact unit unfolding](relative-unit-logarithms.md#exact-kernel-and-unfolding)
give
```math
 \mu_c\Theta_{c,1}(\tau)
 =1_{\{c=1\}}\frac{\omega}{L_*}G_d(\tau),
 \qquad
 G_d(\tau)=\sqrt v\,e^{2\pi idu-2\pi v(d-1)}K_0(2\pi v),
 \tag{TC2}
```
where
```math
 K_0(y)=\int_0^\infty e^{-y\cosh t}\,dt.
```
Indeed $`\int_{\mathbb R}e^{-y\cosh(2t)}\,dt=K_0(y)`$.
No oriented half occurs in theta. In the normalized physical shell
```math
 F_d=\frac{\sqrt d}{2\omega}
              \sum_{\substack{x\in\mathcal O_E\\Q(x)=d}}
                                      e^{-2d\zeta_x^2},
```
the corresponding unit contribution is
```math
 \mu_1F_d^{\rm units}
       =\frac{\sqrt d}{2L_*}e^dK_0(d).
 \tag{TC3}
```
The packet mean of TC2 is $`\omega G_d/(h_TL_*)`$.
Every packet character has the same $`\beta=1`$ coefficient
$`\omega G_d/(h_TL_*)`$, since only the identity component
survives.

## 3. Finite-character Parseval and the scalar cusp projection

For any complex component periods $`p_c`$, define
```math
 \widehat p(\chi)=\frac1{h_T}\sum_c\overline{\chi(c)}p_c,
 \qquad \chi\in\widehat C_T.
```
Then the exact finite Fourier formulas are
```math
 \begin{aligned}
 p_1&=\sum_\chi\widehat p(\chi),
 \\ \frac1{h_T}\sum_c|p_c|^2
       &=\sum_\chi|\widehat p(\chi)|^2,
 \\ |p_1|^2&\le h_T\sum_\chi|\widehat p(\chi)|^2
          =\sum_c|p_c|^2.
 \end{aligned}
 \tag{TC4}
```
Thus recovering a single component from a packet second moment
costs $`h_T`$ in the squared estimate. Unlike the
[orthogonal genus components](slow-theta-norm.md#2-the-doubled-kernel-is-the-same-on-every-component),
torus component characters do not all vanish: TC2 already exhibits
the principal component support.

For $`f\in S_{d-1}(\rho_L)^{O(A_L)}`$, let
$`p_c(f)=\mu_c(\mathcal Bf)`$, with the
[classical antilinear adjoint](slow-theta-norm.md#1-the-classical-adjoint-and-its-domain).
The scalar seesaw is the absolutely convergent identity
```math
 \begin{aligned}
 \widehat p_\chi(f)
 &=\int_{SL_2(\mathbb Z)\backslash\mathbb H}
       \langle\mathcal T_\chi(\tau),f(\tau)\rangle
                      v^{d-1}\,\frac{du\,dv}{v^2},
 \\ \mathcal T_\chi(\tau)
 &=\frac1{h_T}\sum_c\overline{\chi(c)}
                            \mu_c\overline\Theta_c(\tau).
 \end{aligned}
 \tag{TC5}
```
Absolute convergence follows because the torus packet is compact,
its theta kernel has polynomial modular-cusp growth, and $`f`$
is a cusp form. The bar on $`\overline\Theta`$ denotes the finite
orthogonal average, not complex conjugation.

Only the scalar $`SL_2(\mathbb Q)`$ cusp projection of
$`\mathcal T_\chi`$ enters TC5. There is no claimed Petersson
norm estimate for that projection. This is the object to study,
rather than importing a norm for the different
Kudla--Millson/Hilbert modular lift in Section 1.

## 4. Exact class-number times primitive-period identity

Let $`r_f`$ be the number of finite primes of $`F`$ ramified
in $`E/F`$. Let $`h_E,h_F`$ and $`R_E,R_F`$ be ordinary
ideal class numbers and regulators, with the weighted logarithm
convention: complex coordinates are $`2\log|\sigma(u)|`$ and
the regulator is any coordinate-deleted logarithmic determinant.
Set
```math
 I=[\mathcal O_E^\times:\mathcal O_F^\times U^1],
 \qquad
 J=[\mathcal O_F^\times:N_{E/F}(\mathcal O_E^\times)].
```
The norm map identifies $`I`$ with
$`[N(\mathcal O_E^\times):(\mathcal O_F^\times)^2]`$.
Since $`F`$ is totally real,
$`[\mathcal O_F^\times:(\mathcal O_F^\times)^2]=2^d`$.
Therefore
```math
 IJ=2^d.
 \tag{TC6}
```
The logarithm columns for $`F`$-units in $`E`$ are
$`(\ell_0,\ell_0,2\ell_1,\ldots,2\ell_{d-1})`$; the column
for a primitive relative unit is $`(L_*,-L_*,0,\ldots,0)`$.
Delete the second real row and expand along that final column.
The resulting determinant is $`2^{d-1}L_*R_F`$.
The generated unit subgroup has index $`I`$, and both full
unit groups have torsion $`\{\pm1\}`$. Consequently
```math
 \frac{R_E}{R_F}=\frac{2^{d-1}L_*}{I}.
 \tag{TC7}
```

For the class-number formula for the norm-one torus, use
[Takashi Ono, *On some class number relations for Galois extensions*, Nagoya Math. J. 107 (1987), 121--133](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D501B1F383683CDD6C3450E8DCCE9B18/S0027763000002579a.pdf/on_some_class_number_relations_for_galois_extensions.pdf),
printed page 123, Corollary (2.2). Its class number is defined using
the maximal compact at every finite place in Section 1, exactly
$`K_{T,f}`$ here. The actual scan of page 123 was read.
Ono gives
```math
 \frac{h_E}{h_Fh_T}
   =\frac{\prod_v e_v(E/F)}{2J}
   =\frac{2^{r_f+d-2}}J,
 \qquad
 h_T=\frac{h_E}{h_F}J\,2^{2-d-r_f}.
 \tag{TC8}
```
There are $`d-1`$ ramified infinite places and each has index
two. This is the cyclic quadratic case, including the Hasse-norm
cancellation in Ono's theorem.

Let $`\chi_{E/F}`$ be the quadratic Hecke character, so
$`L_F(s,\chi_{E/F})=\zeta_E(s)/\zeta_F(s)`$.
The ordinary analytic class number formula gives, because both
roots-of-unity orders are two,
```math
 L_F(1,\chi_{E/F})
 =2^{2-d}(2\pi)^{d-1}
      \frac{h_ER_E}{h_FR_F}\sqrt{\frac{D_F}{D_E}}.
 \tag{TC9}
```
For the exact regulator and residue conventions, use Andrew
Sutherland's MIT 18.785 Fall 2015
[Lecture 14, Definition 14.10](https://math.mit.edu/classes/18.785/2015fa/LectureNotes14.pdf)
and [Lecture 18, opening analytic class number theorem](https://math.mit.edu/classes/18.785/2015fa/LectureNotes18.pdf).
Both actual PDFs were read.

Combining TC6--TC9 yields
```math
 \boxed{\displaystyle
 h_TL_*
   =2^{1-r_f}(2\pi)^{-(d-1)}
       \sqrt{\frac{D_E}{D_F}}\,L_F(1,\chi_{E/F}).}
 \tag{TC10}
```
The primitive period here is that of the full integral relative-unit
group. It need not equal the original $`\alpha`$ period $`L`$,
which is an integer multiple of $`L_*`$. No lower bound for
$`L_*`$ is inferred.

## 5. A remaining packet estimate and its exact consequence

Assume $`d\ge4`$ to apply the saved Salem norm estimate.
On the original orthogonal component put
$`f_{\rm slow}=\Pi_1F_d`$. Across the packet use its canonical
adelic extension
$`\sqrt{2\pi}\,\mathcal BQ_d/(2\omega)`$ from
[GN10](slow-theta-norm.md#5-the-uniform-slow-projection-bound),
not an arbitrary extension of a function defined on one component.
GN4 gives the same probability $`L^2`$ norm on every relevant
orthogonal component. The needed second-moment inequality has the
form
```math
 \frac1{h_T}\sum_c|\mu_c(f_{\rm slow})|^2
       \le A_{d,E}\|f_{\rm slow}\|_{\text{Haar probability}}^2.
 \tag{TC11}
```
The same packet is represented inside the orthogonal adelic
quotient. TC11 is an arithmetic restriction/nonconcentration
statement when its constant has the required uniform control; it
does not follow from the equality of orthogonal component norms.
For $`d\ge5`$, [PC10](packet-convolution-restriction.md#3-exact-recovery-on-the-first-spherical-channel)
now proves TC11 with
$`A_{d,E}=e^{2\epsilon}V_{\rm packet}C_\phi/(h_TL_*)`$.
Here $`V_{\rm packet}`$ is physical ambient volume and
$`C_\phi`$ is an explicit local convolution integral. Their product
has not been bounded in the degree and discriminant range needed
below.

An [exact marked-curve identification](torus-packet-curve-axes.md)
also maps this packet to unoriented axes with precisely the
inversion fibers. For $`L_*\le1/10`$, its AP9 gives
TC11 through an explicit physical curve $`H^1`$ norm;
the remaining quotient in AP10 retains the actual source-level
areas. The ambient theta norm does not supply that restriction
bound.

Write
```math
 P_d=
 \frac{C_0(1+8\pi^2d)}{2\omega^2\sqrt{2\pi(d-2)}}
                     n^{21}M(P)^{42}.
```
TC4, the pre-Odlyzko GN11 bound, and TC10 would give
```math
 |\mu_1(f_{\rm slow})|^2
 \le
 \frac{2^{2-r_f}\pi P_d A_{d,E}L_F(1,\chi_{E/F})}{L_*}
                     \frac{e^d}{\sqrt{D_F}}.
 \tag{TC12}
```
The [relative-Hecke-value estimate](relative-lvalue-damping.md#5-relative-conductor-and-exponential-damping)
now proves that, at a fixed Mahler ceiling, for every
$`c>e/\sqrt{58.6}`$ there is a field-independent constant with
$`e^dL_F(1,\chi_{E/F})/\sqrt{D_F}\le C_c c^d`$.
Thus the relative $`L`$-value in TC12 requires no additional
hypothesis. The remaining quantitative input is $`A_{d,E}`$.

For example, TC11 together with
$`A_{d,E}\le\mathop{\mathrm{poly}}(d)b^dL_*^{-\eta}`$,
where $`b<\sqrt{58.6}/e`$ and $`0\le\eta<1`$, would give
$`|\mu_1f_{\rm slow}|\le C L_*^{-(1+\eta)/2}`$ by LF13.
This is an absorbable sublinear period exponent. That quantitative
bound for the TC11 constant has not been established, and the
[faster Cartan remainder](slow-spherical-channel.md#4-what-is-now-an-arithmetic-period-coefficient)
also remains uncontrolled. The exact packet identity does not
by itself produce a period upper bound.

## Written-proof review

The author read the specified primary pages. Both independent
reviewers read TC1--TC12; their source checks included the actual
Ono page 123 and the previously reviewed theta and measure
dependencies. Both independent mathematical reviews passed,
including the canonical adelic extension in Section 5. The
coordinating researcher and an independent reviewer also read the
final saved file and navigation; both final reviews passed.
The class-number formula and seesaw
framework are classical dependencies; the packet restriction
constant in TC11 remains without the required uniform control.
No numerical test, Lean check or
Mahler gap is claimed.
