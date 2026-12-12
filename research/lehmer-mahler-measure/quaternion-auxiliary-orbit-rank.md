# The actual compact orbit of the quaternion auxiliary seed

For the fixed quaternion algebra $`B_0=(-3,-1)_{\mathbb Q}`$, the
unchanged rank-six seed has orthogonal orbit rank at most
$`256^d\exp(o(d))`$ along bounded-Mahler Salem families. This is the
realized geometric frame rank. It adds no modular-type dimension and
does not bound the actual genus-product overlap.

Retain the [quaternion source](quaternion-auxiliary-rallis-interface.md)
and its [actual marked compact](quaternion-marked-density.md). Thus
$`B=B_0\otimes_{\mathbb Q}F`$ and locally

```math
\begin{gathered}
M=O_E\perp O_B,\qquad Q=N_{E/F}+\mathop{\mathrm{Nrd}}_B,
\\ K=O(Q,F)\cap GL_O(M),\qquad
\Psi(x,y)=\phi_E(x)1_{2O_B}(y).
\end{gathered}
\tag{QO1}
```

The full orthogonal compact enlarges the special-orthogonal orbit
needed by the period construction. The binary factor is the literal
[CT vector](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector),
with its actual quadratic characters and unit cutoffs. The support,
modular type, period and scalar norm are unchanged.

Write $`R_E=N_{F/\mathbb Q}(\mathfrak d_{E/F})`$, and let $`b_2`$
count places above two. The explicit bound proved below is

```math
\dim\mathop{\mathrm{span}}K_f\Psi
\le256^dR_E^{500}8^{b_2}
=256^d\exp(o(d)).
\tag{QO2}
```

The fixed relative exponent $`500`$ is deliberately generous.
The asymptotic is uniform for a fixed Mahler ceiling.

## 1. The actual dyadic line fixer

Let $`F/\mathbb Q_2`$ have integer ring $`O`$, uniformizer $`\varpi`$,
residue size $`q`$ and $`e=v(2)`$. The fixed $`B_0`$ splits at two,
so $`B`$ is split at every dyadic place. A norm isometry identifies
$`O_B`$ with $`M_2(O)`$, whose determinant norm has unimodular polar
matrix. This identification preserves the actual indicator of
$`2O_B`$.

Suppose first that $`E/F`$ is unramified, including split. Its binary
polar matrix is also unimodular. For $`g\in K(2)`$, write

```math
g=\begin{pmatrix}A_0&B_1\\C&D\end{pmatrix},
\qquad A_0=I+2A_1,\qquad C=2C_1.
```

Norm preservation on the binary plane gives
$`Q_E((I+2A_1)x)-Q_E(x)=-Q_B(2C_1x)`$. Hence
$`B_E(x,A_1x)\in2O`$ for every integral $`x`$.
Modulo two the binary polar matrix is a unit multiple of
$`\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)`$.
Evaluating the quadratic expression on both basis vectors and their
sum shows that $`A_1`$ is scalar modulo two. Therefore

```math
A_0=tI\pmod{4},\qquad t\in1+2O.
\tag{QO3}
```

The block $`B_1`$ is divisible by two, and supported auxiliary
inputs belong to $`2O_B`$, so $`B_1y\in4O_E`$. The auxiliary
coordinate $`Cx+Dy`$ stays in $`2O_B`$. The same statements hold
for $`g^{-1}`$, preserving both the auxiliary support and binary
unit cutoff in both directions. Additive constancy modulo $`4O_E`$
and multiplicativity give the scalar line action
$`\lambda_E(t)`$; the inverse-action convention has the same
conclusion. Points outside $`M`$ stay outside $`M`$.

This is the [literal line-fixer argument](maximal-auxiliary-orbit-rank.md)
with four auxiliary coordinates. Its binary calculation does not
require auxiliary rank two.

## 2. The rank-six integral image

The residue norm is $`\mathbb H^2`$ plus a nonsingular binary plane,
of sign $`\epsilon=+1`$ or $`-1`$. Its orthogonal group has order

```math
|O_6^\epsilon(q)|
=2q^6(q^3-\epsilon)(q^2-1)(q^4-1)
\le2q^{15}.
\tag{QO4}
```

Here is the count in characteristic two, using the quadratic form
itself. The binary plane has $`2q-1`$ zeros if split and one if
anisotropic. If $`Z_n`$ counts zeros after adjoining $`n-1`$
hyperbolic planes, splitting off $`xy`$ gives

```math
Z_n=qZ_{n-1}+(q-1)q^{2n-2}
=q^{2n-1}+\epsilon(q-1)q^{n-1}.
```

There are $`(q^{n-1}+\epsilon)(q^n-\epsilon)`$ nonzero isotropic
vectors. For each one $`v`$, exactly $`q^{2n-2}`$ isotropic
partners satisfy $`B(v,w)=1`$: adding $`av`$ changes the norm of
a polar partner by $`a`$. Count an ordered hyperbolic pair and
an isometry of its complement, starting from
$`|O_2^\epsilon(q)|=2(q-\epsilon)`$. This gives QO4. Its upper
bound follows from
$`(1+q^{-3})(1-q^{-2})(1-q^{-4})\le1`$; the positive-sign
case is smaller.

At every further digit, thirty-six matrix corrections satisfy
twenty-one independent linear equations. The derivative of the
coefficients of $`Q(gx)-Q(x)`$ is $`X\mapsto B(gx,Xx)`$.
Put $`Y=g^{\mathsf T}SX`$, where $`S`$ is the unimodular polar
matrix. The coefficients are the six $`Y_{ii}`$ and fifteen
$`Y_{ij}+Y_{ji}`$. This map is onto even in characteristic two.
A nonempty full solution fiber has $`q^{15}`$ elements; only
an upper bound for the actual integral image is needed. Thus

```math
[K:K(2)]\le2q^{15e}.
\tag{QO5}
```

No lifting assertion for arbitrary residue isometries is used.

## 3. The auxiliary integral image in the line stabilizer

The binary norm-one torus fixes the seed's line by the actual
character. In the unramified or split case its image modulo two
has order $`(q+\epsilon_E)q^{e-1}`$, and hence at least
$`q^e(1-q^{-1})`$. This follows from the smooth unramified
norm-one torus, or the explicit principal-unit norm lifting in
the [earlier dyadic proof](dyadic-orbit-rank.md).

For the quaternion block take pairs $`A,B\in GL_2(O)`$ with
$`\det A=\det B`$, acting on $`M_2(O)`$ by
$`X\mapsto AXB^{-1}`$. These are integral determinant-one norm
isometries and fix $`1_{2O_B}`$. For $`R_n=O/\varpi^n`$, their
reduction image has exactly

```math
|SL_2(R_n)|^2=q^{6n}(1-q^{-2})^2
\tag{QO6}
```

elements. Indeed, equal-determinant pairs number
$`|GL_2(R_n)|^2/|R_n^\times|`$. The action kernel consists of
simultaneous scalar matrices, of order $`|R_n^\times|`$:
evaluation on $`I`$ and all matrix units proves this over the
ring itself. Every residue pair lifts to a genuine equal-determinant
pair: after arbitrary invertible lifts, correct one determinant
by a diagonal matrix congruent to $`I`$.
Finally $`|SL_2(R_n)|=q^{3n}(1-q^{-2})`$, by the determinant
count and its three-dimensional successive kernels.

The two images occupy independent diagonal blocks. Dividing QO5
by these line-fixing images gives

```math
\dim\mathop{\mathrm{span}}K\Psi
\le\frac{2q^{8e}}{(1-q^{-1})(1-q^{-2})^2}
\le8q^{8e}
\qquad(E/F\text{ unramified or split}).
\tag{QO7}
```

The denominator is at least $`9/32`$ for $`q\ge2`$. This bounds
the projective orbit and therefore its complex span; it does not
identify the line index with the actual rank.

## 4. An actual-solution count with relative loss

Let an integral rank-six quadratic form have polar inverse with
entries in $`\varpi^{-s}O`$, $`s\ge1`$. For its actual integral
isometry group and each $`n\ge1`$, we claim

```math
[K:K(\varpi^n)]\le q^{15n+882s+21}.
\tag{QO8}
```

There are twenty-one quadratic coefficient equations in thirty-six
matrix variables. At an actual solution $`g`$, their Jacobian has
a right inverse with entries in $`\varpi^{-s}O`$: choose an upper
triangular $`Y`$ with the specified diagonal and pair-sum
coefficients, and put $`X=(g^{\mathsf T}S)^{-1}Y`$.

Cauchy–Binet implies that some twenty-one-column Jacobian minor has
determinant valuation $`d_0\le21s`$. Otherwise every summand in
the determinant of the product with that right inverse has positive
valuation, contradicting $`\det I=1`$. Choose these dependent
coordinates separately in each actual congruence class modulo
$`\varpi^T`$, where $`T=21s+1`$. The other fifteen coordinates are
free. The chosen minor retains valuation $`d_0`$ throughout the
class, since the derivative is integral and linear in $`g`$ and
$`T>d_0`$.

Suppose $`n>T`$ and fix the free coordinates modulo $`\varpi^n`$
in a class. For the dependent-coordinate difference $`z`$ of two
actual solutions, the minimum coordinate valuation is at least
$`T`$. Taylor expansion, absorbing free-coordinate differences
modulo $`\varpi^n`$, gives

```math
J_{\rm dep}z+O(z^2)=0\pmod{\varpi^n}.
```

Multiply by the integral adjugate of $`J_{\rm dep}`$.
If $`v(z)<n-d_0`$, the linear term has a coordinate of valuation
$`d_0+v(z)`$, while every other term has valuation at least
$`\min(2v(z),n)`$, strictly larger because $`v(z)>d_0`$.
Thus $`z=0\pmod{\varpi^{n-d_0}}`$. There are at most
$`q^{21d_0}\le q^{441s}`$ dependent-coordinate possibilities
modulo $`\varpi^n`$ for those fixed free coordinates.

The at most $`q^{36T}`$ initial classes and $`q^{15(n-T)}`$
free-coordinate choices give total at most
$`q^{15n+21T+441s}=q^{15n+882s+21}`$. If $`n\le T`$, the
crude bound $`q^{36n}`$ is already smaller. This proves QO8
without an integral smoothness assumption.

## 5. Small relative dyadic discriminant

Suppose $`E/F`$ is ramified, with discriminant exponent $`\delta`$.
Choose an Eisenstein basis from an $`E`$-uniformizer, giving

```math
Q_E(x,y)=x^2+txy+n_0y^2,\qquad
v(n_0)=1,\qquad
\delta=\min(2v(t),2e+1).
```

If $`\delta\le e`$, then $`\delta=2s`$, where $`s=v(t)\ge1`$
and $`2s\le e`$. Its polar matrix is $`\varpi^s`$ times a
unimodular matrix. The quaternion block is unimodular, so QO8
applies.

Set $`m=e+s+1`$ and $`\vartheta=2\varpi^{s+1}`$.
The subgroup $`K(\varpi^m)`$ fixes the actual line. Write
$`A_0=I+\vartheta A_1`$ and $`C=\vartheta C_1`$. Norm preservation
gives $`B_E(x,A_1x)\in\vartheta O`$. For
$`A_1=\left(\begin{smallmatrix}p&q_0\\r&u\end{smallmatrix}\right)`$,
the three coefficient conditions are

```math
2p+tr\in\vartheta O,\qquad
tq_0+2n_0u\in\vartheta O,\qquad
t(p+u)+2(q_0+n_0r)\in\vartheta O.
```

The first two imply $`v(r)\ge e-s`$ and $`v(q_0)\ge e+1-s`$.
The third gives
$`v(p+u)\ge\min(e+1,2e+1-2s)\ge e-s`$.
Since $`v(2u)\ge e`$, the diagonal entries differ by a multiple of
$`\varpi^{e-s}`$. Hence $`A_1`$ is scalar modulo that ideal, and
$`A_0=t_0I\pmod{\varpi^{2e+1}}`$.

The cross block is divisible by $`\varpi^m`$; on $`y\in2O_B`$
its contribution has valuation at least $`m+e\ge2e+1`$.
The auxiliary support is preserved in both directions. Finally
$`\varpi^{2e+1}O_E\subset4\mathfrak P_E`$. The literal additive
constancy and multiplicativity prove the line action. This is the
RR10/MR8 calculation with the present auxiliary rank.

The actual binary torus image modulo two has at least
$`q^{e-s}`$ elements: for $`y\in O`$ use
$`\tau_y=(1+y\theta)/(1+y\bar\theta)`$.
The difference of two fractions is
$`(y-y')(\theta-\bar\theta)`$ divided by a unit. Since
$`\theta-\bar\theta`$ is $`\varpi^s`$ times an $`O_E`$-unit,
equality modulo $`2O_E`$ is exactly
$`y=y'\pmod{\varpi^{e-s}}`$. These reductions stay distinct
modulo $`\varpi^m`$.

The auxiliary image at depth $`m`$ has the independent size QO6.
Divide QO8 by both images:

```math
\begin{aligned}
\dim\mathop{\mathrm{span}}K\Psi
&\le(1-q^{-2})^{-2}q^{9m-e+s+882s+21}
\\ &\le2q^{8e+892s+30}
\le2q^{8e+500\delta}
\qquad(\delta\le e).
\end{aligned}
\tag{QO9}
```

The last inequality uses $`\delta=2s`$ and $`s\ge1`$.

## 6. All remaining places and the global rank

If $`\delta>e`$ at a dyadic place, $`K(\varpi^{2e+1})`$ fixes
the vector itself. It preserves $`2O_B`$ and changes the binary
coordinate only by $`\varpi^{2e+1}O_E\subset4\mathfrak P_E`$.
The thirty-six-entry count gives

```math
\dim\mathop{\mathrm{span}}K\Psi
\le q^{36(2e+1)}
\le q^{8e+500\delta}
\qquad(\delta>e),
\tag{QO10}
```

using $`\delta\ge e+1`$.
At odd places $`2O_B=O_B`$. If $`E/F`$ is unramified or split,
the seed is the whole $`M`$ indicator, even when $`B`$ is
division, so the orbit dimension is one. At an odd ramified
binary place, $`K(\varpi)`$ fixes the literal vector: the binary
coordinate changes by $`\varpi O_E\subset\mathfrak P_E`$, on
which CT is constant. Therefore

```math
\dim\mathop{\mathrm{span}}K\Psi
\le q^{36}\le q^{500\delta}.
\tag{QO11}
```

All these counts use actual local $`O`$-bases. They do not require
the global maximal order to be free.

The global seed is a restricted tensor product with one-dimensional
local orbits almost everywhere. Its span is bounded by the product
of the local bounds. Since
$`\prod_{v\mid2}q_v^{8e_v}=2^{8d}`$, QO7 and QO9–QO11 give QO2.
The [small-prime count](relative-lvalue-damping.md#2-small-residue-degrees-including-ramification)
and [relative-discriminant estimate](relative-lvalue-damping.md#8-fixed-cyclotomic-resultants-remove-the-exponential-relative-discriminant-loss)
give $`b_2=o(d)`$ and $`R_E=\exp(o(d))`$.

For each actual cyclic source, the
[commuting-action quotient](quaternion-auxiliary-rallis-interface.md#12-the-same-compact-frame-and-the-mass-weighted-tube-bound)
then proves

```math
r(\Omega_6(h))
\le\dim\mathop{\mathrm{span}}K_f\Psi
\le256^d\exp(o(d)).
\tag{QO12}
```

No modular-type or source-Gram dimension is multiplied in.

## 7. The exact remaining overlap budget

For the actual minimum-energy source with mean genus period two,
[QP15](quaternion-auxiliary-rallis-interface.md#13-the-actual-genus-period-source-and-its-inverse-energy)
gives $`N_{\min}\le N_*\exp(o(d))/\eta_{\rm gen}`$.
Together with QO12 and the
[actual volume/mass/source estimate](quaternion-marked-density.md#4-mass-and-source-cancellation-without-the-missing-overlap),
this yields

```math
r(h_{\min})\frac{\mathcal V_G}{m_H}N_{\min}
\le4\pi^2\rho_{\mathfrak m}D_F^{-1}
 \left(\frac{3C_H}{8\pi^4}\right)^d
 \frac{\exp(o(d))}{\eta_{\rm gen}}.
\tag{QO13}
```

The tube inequality is $`L\ge2A_5(R)`$ divided by the left side.
For an admissible collar it follows that

```math
L\ge\frac{A_5(R)}{2\pi^2\rho_{\mathfrak m}}
 D_F\eta_{\rm gen}
 \left(\frac{8\pi^4}{3C_H}\right)^d\exp(-o(d)).
\tag{QO14}
```

These formulas use the actual $`\eta_{\rm gen}`$, with its scalar
evaluation Gram and cyclic projection. The
[wider physical band](wide-elliptic-hilbert-band.md#4-the-same-coefficient-source-and-the-remaining-overlap-target)
permits $`C_H=C_w<220`$ and makes $`3C_w/(8\pi^4)<7/8`$.
Keeping the factor $`L`$ in the tube inequality, the actual lower
bound $`\eta_{\rm gen}\ge L D_F^{-1}\exp(-o(d))`$ would therefore
contradict any hypothetical Salem sequence tending to one.
That lower estimate remains unproved; it is not a consequence of
the orbit rank.

## Written-proof review

The author read the complete QO1–QO14 draft, retaining the unchanged
CT vector and the reviewed MR/RR literal line-fixer and actual-solution
counts. The coordinating and three-flow researchers independently
read the entire draft and reopened the MR/OR/RR, CT and QP/QD
dependencies. The enlarged equation count, auxiliary equal-determinant
matrix-pair image, local exponents and final budget all passed.
No new external theorem, numerical experiment or formal verification
is used in this proof.

The author read the complete saved conversion and checked all local
dependency targets, scoped Markdown and repair idempotence. The
coordinating and three-flow researchers read the complete saved proof
and its final wider-band consequence. They and the five-flow researcher
read the complete navigation changes and exact H6/QD consequence
deltas; the five-flow researcher's complete new-proof review concerned
the wider band. The source-specific lower overlap and the full
reciprocal-signature extension remain open.
