# A quaternion auxiliary source, its scalar Rallis bound, and its genus mass

A positive quaternion norm gives a parallel-weight-three source on a
rank-six orthogonal space. Its actual evaluated scalar Rallis operator
has norm $`\exp(o(d))`$ along bounded-Mahler Salem families. The proof
uses two polar-unit directions in every maximal quaternion order and
the standard value at two. The full definite quaternion genus also has
an exact mass, with which one can sum the actual closed-axis tube
inequalities.

For the fixed choice $`B_0=(-3,-1)_{\mathbb Q}`$, the separate
[marked-density calculation](quaternion-marked-density.md)
also bounds the actual volume-to-mass ratio and cancels the quaternion
discriminant factors against the source scale. The
[actual compact-orbit proof](quaternion-auxiliary-orbit-rank.md)
bounds the realized rank by $`256^d\exp(o(d))`$. With the
[wider coefficient band](wide-elliptic-hilbert-band.md),
the remaining sufficient target is the actual lower overlap
$`\eta_{\rm gen}\ge L D_F^{-1}\exp(-o(d))`$ along hypothetical
Salem sequences tending to one. The scalar bound does not give
this lower bound or bound the full coefficient operator. No Salem
gap or extension to every reciprocal signature is established.

Let $`F`$ be the totally real Salem fixed field, $`[F:\mathbb Q]=d\ge2`$,
and $`E=F(\sqrt\Delta)`$ its norm extension. Let $`\beta`$ be the
primitive primary-positive norm-one unit, $`\alpha=\beta^k`$ the
original Salem unit, and $`L=\log\beta`$. Fix a definite quaternion
algebra $`B_0/\mathbb Q`$, put $`B=B_0\otimes_{\mathbb Q}F`$, and choose
a maximal $`O_F`$-order $`O_B`$. Throughout, the Mahler ceiling and
$`B_0`$ are fixed; every $`o(d)`$ is uniform with those parameters
fixed. Write

```math
\begin{aligned}
W&=(E,N_{E/F})\perp(B,\mathop{\mathrm{Nrd}}),
&M&=O_E\perp O_B,
&P&=2O_B,
\\ G&=\mathop{\mathrm{SO}}(W),
&H&=\mathop{\mathrm{SO}}(B,\mathop{\mathrm{Nrd}}),
&R_B&=N_{F/\mathbb Q}(\mathop{\mathrm{disc}}_{\rm red}B).
\end{aligned}
\tag{H6.1}
```

The real signatures are $`(5,1)`$ at the primary place and $`(6,0)`$
at the others, so $`W`$ is anisotropic over $`F`$. The binary Schwartz
factor is the unchanged [odd vector](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector).
Its abstract finite coefficient is $`\Phi`$, with
$`\sigma^2=\|\Phi\|^2=M_{\mathfrak m}\rho_{\mathfrak m}`$. The new
seed is $`\Psi=\Phi\otimes e_0^P`$, representing the literal function
$`\phi_E\otimes1_{\widehat P}`$.

## 1. Exact lattice scales and the full holomorphic adjoint

The reduced trace-polar pairing on $`O_B`$ has relative determinant
ideal $`\mathop{\mathrm{disc}}_{\rm red}(B)^2`$. On its rank-$`4d`$
integer lattice the absolute determinant is $`D_F^4R_B^2`$. At each
real place use Hamilton coordinates in which the norm is Euclidean
squared length and its polar form is twice the Euclidean pairing.
Therefore

```math
\begin{aligned}
\mathop{\mathrm{covol}}_{\mathbb R}(O_B)
 &=2^{-2d}D_F^2R_B,
\\ c_B:=\mathop{\mathrm{covol}}_{\mathbb R}(P)
 &=4^dD_F^2R_B,
\\ |P^\#/P|&=2^{8d}D_F^4R_B^2,
\\ a_B:=\mathop{\mathrm{vol}}_{\rm sd,f}(\widehat P)
 &=16^{-d}D_F^{-2}R_B^{-1}.
\end{aligned}
\tag{QP1}
```

These formulas do not require $`O_B`$ to be free over $`O_F`$:
the determinant ideal and restriction-of-scalars identity are local
and apply to projective lattices. The trace and reduced-discriminant
identities are [Voight, *Quaternion Algebras*, v1.0.7u](https://jvoight.github.io/quat-book.pdf),
15.3.7, Lemma 15.4.7 and Theorem 15.5.5, printed pp. 238–241.

Since $`P=2O_B`$ is an integral norm lattice, $`P/2\subset P^\#`$
for the trace polar form. Its complete theta vector $`\Theta_P`$
has parallel weight two. Apply the
[midpoint–Poisson identity](maximal-order-auxiliary-source.md#1-exact-lattice-covolume-and-a-positive-poisson-identity)
in real rank $`4d`$, repeating each height four times. If $`U`$ and
$`Y`$ have blocks $`x_jI_4`$ and $`y_jI_4`$, and $`P_{\mathbb R}`$
is the Euclidean image of $`P`$, it gives

```math
\left(\prod_{j=1}^d y_j^2\right)\|\Theta_P(\tau)\|^2
=c_B\sum_{\ell,w\in P_{\mathbb R}}
 \exp\!\left[-\pi\left(
 \ell^{\mathsf T}Y\ell+
 (w-U\ell)^{\mathsf T}Y^{-1}(w-U\ell)\right)\right]
\ge c_B.
\tag{QP2}
```

The reciprocal dual covolume and Gaussian factors cancel as in that
proof; there is no additional $`2^d`$. This is a full-discriminant-vector
identity. It is not a bound for the zero component or a genus mean.

Let $`S_1`$ be the original binary evaluation-dual cusp space and
$`S_3`$ the honest parallel-weight-three cusp space of the full tensor
type. Fixed-level cusp decay and polynomial theta growth give
$`Tf=f\otimes\Theta_P\in S_3`$. On the same physical Petersson base
and with unitary coefficient metrics,

```math
T^*T\ge c_BI,
\qquad
h_f=T(T^*T)^{-1}f,
\qquad
T^*h_f=f,
\qquad
\|h_f\|^2\le c_B^{-1}\|f\|^2.
\tag{QP3}
```

The even auxiliary rank makes the total Weil representation honest;
its real lowest weight is three. No assertion is made here that the
minimum-adjoint source $`h_f`$ belongs to the smaller cyclic source.

## 2. The exact character and Rallis range

A quaternion norm has square determinant: a symbol presentation has
diagonal entries $`(1,-a,-b,ab)`$. The determinant of $`N_E`$ is
$`-\Delta`$. The signed determinant in rank six is thus

```math
\mathop{\mathrm{disc}}_{\rm signed}(W)
=(-1)^{15}\det W=\Delta\pmod{F^{\times2}},
\qquad \chi_W=\eta_{E/F}.
\tag{H6.2}
```

In [Gan–Qiu–Takeda, v3](https://arxiv.org/pdf/1207.4709v3), the base
extension for this orthogonal–symplectic pair is $`F/F`$, not the
Salem extension $`E/F`$. The parameters are
$`\epsilon_0=1`$, $`n=2`$, $`m=6`$, $`r=0`$, $`d(n)=3`$ and
$`s_{m,n}=3/2`$. Hence $`3<m\le6`$ and $`r\le n`$ are exactly in
Theorem 11.4, including its upper endpoint. The lower-tower condition
is empty because $`r=0`$. Section 2.5 gives $`\tau(O(W))=1`$ and
Theorem 7.1 gives $`c_{m,n}=1`$.

The resulting target norm is the full orthogonal probability norm.
The degree-three standard function occurs at
$`s_{m,n}+1/2=2`$, twisted by $`\eta_{E/F}`$. Its basic normalized
local factors are $`Z_v/L_v(2,\mathrm{std}\otimes\eta_E)`$; these
need not equal one at a good place. This is a use of the stated
Rallis theorem, not a proof of that external theorem.

## 3. Real Gaussian and good finite factors

In polar-orthonormal real coordinates the $`q=1`$ Kudla–Millson form
has components
$`\psi_i=\sqrt2x_i e^{-\pi|x|^2}`$, $`1\le i\le m-1`$.
Its closedness and weight $`m/2`$ use the local formula already
checked in the [quaternary construction](quaternary-km-norm-and-volume.md).
Restriction to the binary axis is the literal product with the
positive auxiliary Gaussian.

The self-dual squared norm of one component is
$`2^{-m/2}/(2\pi)`$: the distinguished coordinate contributes
$`2\int x^2e^{-2\pi x^2}dx=1/(2\pi\sqrt2)`$ and every other
coordinate contributes $`1/\sqrt2`$. Its Cartan coefficient is
this norm times $`(\cosh t)^{-m/2-1}`$. A definite Gaussian
contributes $`2^{-m/2}(\cosh t)^{-m/2}`$; the conjugate
weight-$`m/2`$ source contributes $`(\cosh t)^{-m/2}`$.
The compact characters cancel.

Use physical Cartan Haar $`4\pi\sinh(2t)\,dt`$. Since
$`\int_0^\infty\sinh(2t)(\cosh t)^{-a}dt=2/(a-2)`$,
summing all $`m-1`$ primary one-form components gives

```math
j_{\rm split}(m)=2^{2-m/2},
\qquad
j_{\rm def}(m)=\frac{2^{3-m/2}\pi}{m-2}.
\tag{H6.3}
```

For $`m=6`$ the raw real product and the physical source conversion
are

```math
J_\infty=\frac12\left(\frac\pi4\right)^{d-1},
\qquad
2J_\infty=\left(\frac\pi4\right)^{d-1}.
\tag{H6.4}
```

The second expression includes the physical source-Haar conversion
used in the earlier normalization. Finite indicator scales and
local matrices remain to be included.

At a good unramified finite place, let $`q`$ be the residue size and
$`\epsilon=\eta_E(\varpi)`$. Normalize the rank-six indicator to
norm one and the modular compact to Haar mass one. Its coefficient
at $`a_j=\mathop{\mathrm{diag}}(\varpi^j,\varpi^{-j})`$ is
$`\epsilon^jq^{-3j}`$. For a spherical source with Satake parameter
$`\alpha^2`$, the previously derived tree recurrence is

```math
\varphi_\pi(a_j)
=\frac{q^{-j}}{1+q^{-1}}
 \left[U_{2j}(x)-q^{-1}U_{2j-2}(x)\right],
\qquad x=\frac{\alpha+\alpha^{-1}}2,\quad j\ge1.
```

Multiply by the cell volume $`(1+q^{-1})q^{2j}`$. The generating
series with $`t=\epsilon q^{-2}`$ gives

```math
Z_v(3/2)
=\frac{(1-t/q)(1+t)}{(1-\alpha^2t)(1-\alpha^{-2}t)}
=\frac{L_v(2,\pi,\mathrm{std}\otimes\eta_E)}
 {\zeta_v(4)L_v(3,\eta_E)}.
\tag{H6.5}
```

Indeed, the missing middle standard factor is $`1-t`$,
$`(1-t)(1+t)=1-q^{-4}`$, and $`1-t/q=1-\epsilon q^{-3}`$.
The denominator is $`\zeta_v(3)\zeta_v(4)`$ only when the local
quadratic character is trivial. The rational identity also covers
repeated Satake parameters.

For an actual automorphic block the finite coefficient operator is

```math
R_{\pi,6}
=\frac{L_{F,\mathrm{fin}}(2,\pi,\mathrm{std}\otimes\eta_E)}
 {\zeta_{F,\mathrm{fin}}(4)L_{F,\mathrm{fin}}(3,\eta_E)}
 \bigotimes_{v\ \mathrm{bad}}Z_v^\dagger,
\qquad
Z_v^\dagger
=\frac{\zeta_v(4)L_v(3,\eta_E)}
 {L_v(2,\pi,\mathrm{std}\otimes\eta_E)}Z_v.
\tag{H6.6}
```

The factors here retain the actual finite type. No nonvanishing
theorem for all Schwartz vectors is being substituted for the
literal chosen-vector calculation.

## 4. Physical norm, scalar evaluation and the source scale

Let $`C`$ be the finite modular orbit of $`\Psi`$ and
$`V=P_CS_3`$ the actual cyclic holomorphic source. Write $`R_C`$
for the corresponding positive coefficient operator and $`J`$ for
passage to its conjugate Hilbert realization. Let $`E`$ denote
normalized scalar evaluation at $`e=\Psi/\|\Psi\|`$. The scalar
operator on its actual image is

```math
\mathcal A_6=E(JR_CJ^{-1})E^*.
\tag{QB1}
```

All automorphic multiplicities and kernels are retained. The
[cyclic scalarization](cyclic-riesz-energy-frame.md#3-exact-coefficient-riesz-identity)
is Hilbert-space algebra and applies to this finite module. Its
local kernel is

```math
A_e(\pi)
=\int_{\mathop{\mathrm{SL}}_2(F_v)}
 \langle\omega(g)e,e\rangle\pi(g)\,dg.
\tag{QB2}
```

The source conjugation convention is the one in H6.4; $`e`$ has
local self-dual $`L^2`$ norm one. The relative compact
$`\mathop{\mathrm{SL}}_2(O_v)`$ has Haar mass one. Local inner
automorphisms used below preserve this Haar normalization.

Combining QP1 with the unchanged binary embedding gives

```math
\begin{aligned}
a_6&=\frac1{16^dD_F^2R_B\sqrt{D_E}M_{\mathfrak m}},
&\kappa_6&=\left(\frac\pi4\right)^{d-1}a_6,
\\ N(h)&:=\|\Omega_6(h)\|_{\mathop{\mathrm{SO}},{\rm prob}}^2
 =\kappa_6\langle R_Ch,h\rangle_{\rm phys}.
\end{aligned}
\tag{QP4}
```

This is also the physical formula QB3. The full orthogonal-to-special-
orthogonal transfer uses the ordered-pair argument of the earlier
probability-norm proof. Anisotropy makes every rational span of at
most two independent vectors nondegenerate; its orthogonal
complement has dimension at least four. Local determinant
surjectivity kills the nontrivial determinant characters. The
transfer concerns the full probability norm before any finite
component is disintegrated.

For the original binary coefficient Riesz vector $`q=Q_\Phi`$,
the [elliptic band estimate](elliptic-hilbert-band.md#5-the-same-coefficient-source-and-the-stronger-sufficient-budget)
is $`\|q\|^2\le\sigma^2D_F^{-1/2}C_H^d`$, with $`C_H<820/3`$.
The [wider band](wide-elliptic-hilbert-band.md) improves the same
physical coefficient estimate to $`C_H=C_w<220`$. The formulas
below retain $`C_H`$ symbolically.
Consequently the source-normalized baseline is

```math
N_*:=\kappa_6c_B^{-1}\|q\|^2
\le\frac4\pi\rho_{\mathfrak m}
 \left(\frac{\pi C_H}{256}\right)^d
 D_F^{-9/2}D_E^{-1/2}R_B^{-2}.
\tag{QP5}
```

This is a baseline scale. It does not place the full-vector
minimum-adjoint source inside $`V`$.

## 5. The actual weight-three source is finite tempered

Every actual cuspidal $`\mathop{\mathrm{SL}}_2`$ constituent has lowest
holomorphic weight three at every real place. The
[finite-order central-extension argument](quaternary-tempered-scalar-bound.md#1-a-finite-order-central-extension-with-the-global-unit-issue-retained)
applies with real central value $`-1`$ at $`-1`$.

Explicitly, its character on $`\mu_2(\mathbb A_F)/\mu_2(F)`$
extends to a finite-order idele-class character. That compact image
injects into the profinite quotient by the torsion-free identity
component, and the character extends on a finite quotient.
Positive real ideles are killed; every negative real component
has the required sign. The chosen-center construction and
Theorem 5.2.2 of [Labesse–Schwermer, v2](https://arxiv.org/pdf/1812.03033v2)
then contain the actual constituent in a cuspidal $`\mathop{\mathrm{GL}}_2`$
representation with these weight-three factors and finite-order
central character.

All weights have the same parity and are at least two.
[Blasius, Theorem 1](https://arxiv.org/pdf/math/0511007v1) therefore
gives temperedness at every finite place. Restriction to
$`\mathop{\mathrm{SL}}_2`$ preserves temperedness as in the saved proof.
At good places the standard parameters are the adjoint parameters
of this actual extension, so they have absolute value one. This
does not identify standard functions of unrelated packet members.

## 6. A rank-six matrix envelope for all compact types

First take an additive character of conductor $`O`$. Let $`L_v`$
be an integral quadratic lattice of rank six with polar-dual
elementary exponents $`0\le a_1\le\cdots\le a_6`$. Put
$`A=a_6`$ and $`S=\sum_i a_i`$. The exact coset-fiber count used
in the [local matrix proof](tempered-ternary-local-matrix-bound.md#1-local-lattice-measure-and-compressed-weil-matrix)
gives, in the unnormalized coset coordinates,

```math
\|M_{L_v}(a_j)\|
=q^{-S/2-3j+\frac12\sum_{i=1}^6\min(j,a_i)}.
\tag{QB4}
```

Dividing by the common indicator mass $`q^{-S/2}`$ gives the
isometric finite-module envelope. The formula uses only the Smith
exponents of the polar inclusion, so it does not require quadratic
diagonalization, even at two.

The regular-tree bound at distance $`2j`$ is at most
$`(1+2j)q^{-j}`$, while the cell volume is
$`(1+q^{-1})q^{2j}`$. The resulting shell exponent is

```math
f(j)=-2j+\frac12\sum_{i=1}^6\min(j,a_i),
\qquad
\max_{j\ge0}f(j)=\frac{a_1+a_2}{2}.
\tag{QB5}
```

Its successive slopes are $`1,1/2,0,-1/2,-1,-3/2,-2`$.
The plateau is $`[a_2,a_3]`$, including repeated-exponent cases.
For $`j=A+t`$, $`f(j)\le\max f-2t`$. The shells through $`A`$
sum to at most $`(3/2)(A+1)^2q^{\max f}`$. For $`t\ge1`$ the
tail is at most
$`(3/2)[(2A+1)/3+8/9]q^{\max f}`$, using $`q\ge2`$.
In particular the total operator bound is

```math
16(A+1)^2q^{(a_1+a_2)/2}.
\tag{QB6}
```

This bound has no compact-type dimension factor. As in the saved
matrix argument, one first uses tempered weak containment and
matrix amplification, then domination by positive compact-biinvariant
regular convolution, and finally the tree spectral bound. A spherical
pointwise matrix-coefficient bound is not being applied to arbitrary
source vectors. The rank-six envelope belongs to $`L^{3/2}`$ and
tempered coefficients to $`L^3`$. Hölder proves absolute convergence
and identifies the truncated limit with the actual local integral.
Compression to any unit vector in the coset space preserves QB6.

The trace character adds no different factor to this scalar bound.
The exact [relative-character transport](quaternary-tempered-scalar-bound.md#4-the-actual-relative-lattice-after-trace-character-transport)
uses a local unitary isometry and conjugation by
$`\mathop{\mathrm{diag}}(c,1)\in\mathop{\mathrm{GL}}_2(F_v)`$ to replace
the character by conductor-$`O`$ data. It conjugates $`\pi`$ and
preserves Haar. This identity for $`A_e`$ does not replace the
original global source or period vector.

## 7. Two polar-unit directions in every maximal quaternion order

If $`B_v`$ is split, conjugate its maximal order to $`M_2(O)`$.
The determinant norm has unimodular polar pairing and four
exponents $`0,0,0,0`$. If $`B_v`$ is division, its maximal order is

```math
O_{B,v}=S+Sj,
\qquad j^2=\varpi,
\qquad ja=\bar a j,
\qquad
\mathop{\mathrm{Nrd}}(a+bj)=N_S(a)-\varpi N_S(b),
\tag{QB7}
```

where $`S/O`$ is the unramified quadratic order. This description
holds over dyadic extensions as well. The polar trace pairing of
$`S/O`$ is unimodular, so the four exponents are

```math
0,0,1,1.
\tag{QB8}
```

Thus every maximal quaternion order supplies two exponent-zero
directions, independently of the absolute different and absolute
dyadic ramification. The classification and maximal-order description
are [Voight, Theorem 13.3.11](https://jvoight.github.io/quat-book.pdf),
printed pp. 200–201; that theorem and its full proof were read.

## 8. The literal bad-place vector and dyadic scalar dilation

At an odd place the auxiliary support is $`O_{B,v}`$. For an
unramified or split binary extension the containing relative
lattice is $`O_E`$. At an odd ramified binary place, the actual
cutoff vector is constant on $`\mathfrak P_E`$ and supported on
$`O_E^\times`$. It belongs to the full coset space of
$`\mathfrak P_E`$, whose polar exponents are $`1,2`$;
$`B_E(O_E,\mathfrak P_E)\subset O`$ ensures dual support.
Combining either binary lattice with $`O_{B,v}`$ gives two
smallest exponents zero and largest exponent at most two.
Every bad odd place, including simultaneous ramification, therefore
satisfies

```math
\|A_e(\pi)\|\le144.
\tag{QB9}
```

At $`v\mid2`$ put $`b=v(2)`$. Apply the exact
[unitary scalar conjugation](dyadic-dilation-scalar-bound.md#1-exact-unitary-conjugation-of-a-scalar-convolution)
by $`\mathop{\mathrm{diag}}(2,1/2)`$. Up to the unitary normalizing
scalar the transformed vector is
$`e'(x_E,x_B)=\phi_E(2x_E)1_{O_B}(x_B)`$.
It is constant on
$`L'=(\mathfrak m_E/2)\perp O_B`$ and supported in $`(L')^\#`$.
Here $`\mathfrak m_E/2`$ is $`2O_E`$ or $`2\mathfrak P_E`$,
as in the literal cutoff construction. For example,
$`B_E((1/2)O_E,2\mathfrak P_E)\subset O`$; the quaternion
indicator is supported on its polar dual because its norm is integral.

The binary exponents are $`2b,2b`$ in the unramified case and
$`2b+1+b_1,2b+1+b_2`$ in the ramified case, where
$`b_1+b_2=\delta_E\le2b+1`$. The two smallest combined exponents
are still zero, and $`A'\le4b+2`$. Hence

```math
\|A_e(\pi)\|\le16(4b+3)^2.
\tag{QB10}
```

Equality of scalar operator norms before and after conjugation is
essential. It gives no such bound on the original full coefficient
operator.

## 9. The complete subexponential scalar bound

Let $`S_0`$ be the fixed rational ramification set of $`B_0`$.
Bad places lie above two, above $`S_0`$, or in the relative
discriminant of $`E/F`$. The
[small-residue-degree estimate](relative-lvalue-damping.md#2-small-residue-degrees-including-ramification)
makes the first two sets $`o(d)`$. The
[relative-discriminant bound](relative-lvalue-damping.md#8-fixed-cyclotomic-resultants-remove-the-exponential-relative-discriminant-loss)
$`\log R_E=o(d)`$ makes the last set $`o(d)`$ as well.
If $`b_2`$ counts the places above two, then $`\sum_{v\mid2}v(2)\le d`$
and Jensen gives

```math
\sum_{v\mid2}\log(v(2)+1)
\le b_2\log(1+d/b_2)=o(d).
```

Thus the product of QB9–QB10 is $`\exp(o(d))`$, uniformly on the
actual holomorphic source blocks. This does not make $`R_B`$
subexponential: the norms of its few primes can be large. The local
estimates introduced no factor $`q^{v(2)}`$.

At a good place, the scalar integral vanishes on source vectors
without invariants under the actual relative compact; otherwise it
is the spherical projection times H6.5. Temperedness gives

```math
|L_v(2,\mathrm{std}\otimes\eta_E)|\le(1-q^{-2})^{-3},
\qquad
|L_v(3,\eta_E)^{-1}|
\le1+q^{-3}\le(1-q^{-3})^{-1}.
```

Cancel all bad normalizing factors in H6.6 before estimating.
The result is the product of the good factors and the raw bad
scalar integrals. Therefore

```math
\|\mathcal A_6\|
\le\left(\prod_{v\ \mathrm{bad}}\text{the bound in QB9 or QB10}\right)
 \zeta_F(2)^3\zeta_F(3)
=\exp(o(d)).
\tag{QB11}
```

The [fixed-argument Euler estimate](relative-lvalue-damping.md#3-an-euler-product-with-subexponential-growth)
is uniform at two and three. No conductor or convexity estimate,
exceptional-zero assertion, or central-value lower bound enters QB11.
It bounds the new scalar operator QB1, not $`R_C`$ or the old
quaternary scalar operator. For $`z`$ in the actual positive range,
the available inverse comparison is

```math
\langle\mathcal A_6^\dagger z,z\rangle
\ge\exp(-o(d))\|z\|^2.
\tag{QB12}
```

## 10. The full definite genus and the marked probability density

Put $`K=\mathop{\mathrm{Stab}}_{G(\mathbb A_f)}(\widehat M)`$ and
$`K_H=H(\mathbb A_f)\cap K`$. The latter is precisely the
norm-isometry stabilizer of $`\widehat O_B`$. Since $`H`$ is
anisotropic and compact at every real place, its finite double-coset
set is finite. Write

```math
\begin{aligned}
I_H&=H(F)\backslash H(\mathbb A_f)/K_H=\{h_i\},
\\ \Gamma_i&=H(F)\cap h_iK_Hh_i^{-1},
&w_i&=|\Gamma_i|,
&m_H&=\sum_i\frac1{w_i}.
\end{aligned}
\tag{QP6}
```

The $`w_i`$ are the actual orientation-preserving integral isometry
groups of $`L_i=B\cap h_i\widehat O_B`$. They need not be equal,
and they are not the roots of unity of one quadratic field.

Fix consistent Tamagawa measures on both groups, including their
restriction-of-scalars factors. Let $`c_H`$ be the compact real
volume of $`H(F_\infty)`$. The $`i`$-th adelic patch has measure
$`c_H\mathop{\mathrm{vol}}_H(K_H)/w_i`$, so

```math
m_H=\frac{\tau(H)}{c_H\mathop{\mathrm{vol}}_H(K_H)},
\qquad \tau(H)=2.
\tag{QP7}
```

There is no substitution of an ordinary quaternion ideal-class
mass or omitted central-unit factor.

Use the positive-domain target presentation

```math
X_K=G(F)^+\backslash
 \bigl(\mathbb H^5\times G(\mathbb A_f)/K\bigr).
```

The primary time-preserving condition is essential. Rational
$`-I`$ belongs to $`K`$ and exchanges the two primary time
components, as in the [global measure proof](marked-spin-density.md#1-global-measures-and-the-principal-component).
The primary embedding is faithful, so $`G(F)^+`$ has no ineffective
generic kernel on $`\mathbb H^5`$. Each actual component has the
same probability-to-physical density, although its mass and volume
may differ:

```math
\frac{V_g}{m_g}
=\mathcal V_G
:=\frac{\tau(G)}{c_G\mathop{\mathrm{vol}}_G(K)},
\qquad \tau(G)=2.
\tag{QP8}
```

Here $`c_G`$ is the real compact-fiber measure over physical
curvature-minus-one hyperbolic volume. In particular

```math
\frac{\mathcal V_G}{m_H}
=\frac{\tau(G)}{\tau(H)}\frac{c_H}{c_G}
 \frac{\mathop{\mathrm{vol}}_H(K_H)}{\mathop{\mathrm{vol}}_G(K)}.
\tag{QP9}
```

These are identities for two distinct Haar measures. They do not
identify the actual marked compact with a maximal parahoric or
replace QP9 by a discriminant estimate.

## 11. Axis classification and disjoint collars in dimension five

For each $`i`$ take the closed oriented cyclic record
$`\gamma_i:s\bmod L\mapsto(a_sz_0,h_i)`$. It is closed because
$`\beta`$ commutes with $`H`$ and its finite component belongs to
$`K`$. Its primitive length is $`L`$: the $`E`$ intersection of
$`h_i\widehat M`$ is $`O_E`$, so a rational oriented-axis translation
is an integral primary-positive norm-one unit $`\beta^n`$.

If two records represent the same oriented axis, a rational
time-preserving element preserves the primary $`E`$-plane. Its
off-diagonal $`E/B`$ blocks vanish at the primary embedding, hence
over $`F`$. On $`E`$ it is multiplication by a norm-one $`b`$,
and on $`B`$ it is $`a\in H(F)`$. Lattice preservation forces
$`b=\beta^n`$; the remaining condition is
$`h_j^{-1}ah_i\in K_H`$. Thus exactly the same class of $`I_H`$
gives the same oriented geometric axis.

Quaternion conjugation $`r_B:x\mapsto\bar x`$ is a determinant-minus-one
norm isometry. It preserves every maximal order since
$`\bar x=\mathop{\mathrm{Trd}}(x)-x`$. Hence
$`r=(-\iota_E)\perp r_B`$ is a rational determinant-one,
time-preserving axis reverser preserving $`M`$. Its action on the
packet is the involution
$`h_i\mapsto r_Bh_ir_B^{-1}`$. This is not class inversion:
$`I_H`$ need not be a group. The involution preserves $`w_i`$,
and every rational reversal differs from it by an oriented block
element.

The residual rotation group at the $`i`$-th record is $`\Gamma_i`$,
of order $`w_i`$, acting generically freely on the normal sphere.
Dividing that plain cyclic tube's measure by $`w_i`$ counts its
oriented geometric image once. Including reversal, the weighted
union has generic covering degree at most two. The bundle action
of a reverser need not annihilate the paired period, so this factor
is retained.

At distance $`r`$ from a pure-translation axis,
$`\sinh(d(x,\beta x)/2)=\cosh r\sinh(L/2)`$. Moreover

```math
\mathop{\mathrm{tr}}\mathop{\mathrm{Ad}}(\beta\perp I_4)
=7+4(\beta+\beta^{-1}).
```

All actual lattice adjoint traces lie in $`F`$, and
$`\mathbb Q(\beta+\beta^{-1})=F`$ follows from
$`\alpha=\beta^k`$. Thus the actual adjoint trace field is $`F`$.
Apply the arithmetic Margulis theorem of
[Frączyk–Hurtado–Raimbault, v2, Theorem 3.1](https://arxiv.org/pdf/2202.13619v2)
to the fixed real group $`\mathop{\mathrm{SO}}^+(5,1)`$, with its metric
rescaled to curvature minus one. There is a fixed $`a_5>0`$ such
that elements moving a point less than $`2a_5d`$ generate a
virtually abelian group.

For $`0<L<a_5d`$, distinct packet axes in a component have disjoint
open collars of radius

```math
R_d(L)=\mathop{\mathrm{arcosh}}
 \frac{\sinh(a_5d/2)}{\sinh(L/2)}.
\tag{QP10}
```

Otherwise both pure translations move a point less than $`a_5d`$;
powers in a finite-index abelian subgroup commute and have the same
endpoint pair. Separate finite components are disjoint by definition.
This uses the fixed dimension-five theorem, not the earlier
dimension-three Jørgensen inequality. Alternatively, every fixed
radius is available for sufficiently small $`L`$ from the usual
fixed-dimensional Margulis theorem. No numerical $`a_5`$ is claimed.

## 12. The same compact frame and the mass-weighted tube bound

For $`h\in V`$, the literal contraction $`w_h`$ has a $`K`$-orbit
which is a quotient of $`\mathop{\mathrm{span}}\sigma(K)\Psi`$.
Indeed each coefficient is $`P_i\Psi`$ for a linear combination
of modular compact actions, and every $`P_i`$ commutes with $`K`$,
as in the [single-Schwartz quotient proof](quaternary-cyclic-orbit-collar.md#2-a-single-schwartz-quotient-bounds-the-realized-orbit-rank).
Let $`r(h)`$ be the realized form-orbit dimension. In the tube
inequalities assume $`\Omega_6(h)\ne0`$, equivalently $`r(h)>0`$;
every period-two application meets this condition. For
$`B_0=(-3,-1)_{\mathbb Q}`$, the separate
[rank-six compact-orbit proof](quaternion-auxiliary-orbit-rank.md#6-all-remaining-places-and-the-global-rank)
gives $`r(h)\le256^d\exp(o(d))`$ for this literal seed.

The exact compact frame has evaluation-vector squared norm $`r(h)`$
and preserves the original scalar probability norm $`N(h)`$.
On every $`\gamma_i`$, $`\beta`$ fixes the same evaluation vector:
it commutes with $`h_i`$ and fixes $`\Psi`$ and its modular orbit.
Changing representatives uses $`K_H`$ fixing $`\Psi`$ pointwise
and rational $`H`$ fixing the real axis and its tangent. Thus the
complex periods $`P_i(h)`$ use one source type, finite frame and
scalar Rallis operator.

The [closed one-form tube inequality](closed-one-form-period-tubes.md#1-the-cyclic-tube-with-rotational-holonomy)
on a plain cyclic tube is

```math
\|\omega\|_{\rm tube}^2
\ge\frac{A_5(R)}L|P_i(h)|^2,
\qquad
A_5(R)=2\pi^2\left(\frac{\sinh^2R}{2}-\log\cosh R\right).
```

Here $`\mathop{\mathrm{vol}}(S^3)=2\pi^2`$ and the radial integral is
$`\int_0^R\sinh^3r/\cosh r\,dr`$. Frame Cauchy contributes $`r(h)`$
and the weighted covering degree contributes at most two. Hence

```math
\frac{A_5(R)}{r(h)L}\sum_i\frac{|P_i(h)|^2}{w_i}
\le2\mathcal V_GN(h).
\tag{QP11}
```

Define $`P_{\rm gen}(h)=m_H^{-1}\sum_iP_i(h)/w_i`$.
Weighted Cauchy gives
$`\sum_i|P_i|^2/w_i\ge m_H|P_{\rm gen}|^2`$. If the mean period
is two, then

```math
L\ge\frac{2m_HA_5(R)}{r(h)\mathcal V_GN(h)}.
\tag{QP12}
```

No largest stabilizer, ordinary class number or extra component
count appears in this inequality.

## 13. The actual genus-period source and its inverse energy

Put $`P_i=B\cap h_i\widehat P`$. For nonzero $`z\in P_i`$,
$`\mathop{\mathrm{Nrd}}(z)\in4O_F`$ is totally positive and has
trace at least $`4d`$. The literal pullback to $`\gamma_i`$ is
$`\Theta_E\otimes\Theta_{P,i}`$. Thus for every binary cusp form
$`f`$ its Hilbert-index-one coefficient at the original seed is
unchanged:
$`a_{T_if}(\Psi,1)=a_f(\Phi,1)`$. Binary Fourier indices need
only be totally positive; their integrality is not assumed.

The finite action of $`h_i`$ identifies the coefficient modules
of $`P`$ and $`P_i`$ unitarily. It commutes with the modular Weil
action and sends zero indicator to zero indicator. All $`T_i`$
therefore have the same abstract modular type, although their
lattice sums differ. The weight-three cyclic coefficient Riesz
vector $`q_\Psi`$ satisfies $`T_i^*q_\Psi=q`$ and
$`P_i(q_\Psi)=2`$ for every $`i`$.

The probability genus theta uses weights $`(w_im_H)^{-1}`$ and
compact $`K_H`$ averaging in the full common type. Its scalar zero
component has constant term one. The compact average is redundant
on $`C`$, which $`K_H`$ fixes pointwise. Consequently the mean is
an actual functional on the unchanged cyclic source:

```math
Y_{\rm gen}=P_C(H_E\otimes\Theta_{\rm gen}),
\qquad
P_{\rm gen}(h)=L\langle Y_{\rm gen},h\rangle_{\rm phys},
\qquad
\langle Y_{\rm gen},q_\Psi\rangle=\frac2L.
\tag{QP13}
```

$`H_E`$ denotes the original binary torus period vector, not the
group $`H`$. Inner products are linear in the first slot; the
lift and its period are antilinear in $`h`$.

Every element of $`\ker R_C`$ has zero smooth theta form on all
components and hence zero periods. Thus $`Y_{\rm gen}\ne0`$ is
orthogonal to this kernel. The
[exact inverse-energy argument](one-period-inverse-energy.md#3-scalar-evaluation-and-the-inverse-identity),
with $`z_{\rm gen}=EJY_{\rm gen}`$, gives

```math
\begin{aligned}
D_{\rm gen}
&=\langle R_C^\dagger Y_{\rm gen},Y_{\rm gen}\rangle
 =\langle\mathcal A_6^\dagger z_{\rm gen},z_{\rm gen}\rangle,
\\ \min_{P_{\rm gen}(h)=2}N(h)
&=\frac{4\kappa_6}{L^2D_{\rm gen}}.
\end{aligned}
\tag{QP14}
```

Scalar evaluation is the unitary realization of the conjugate of
$`H_E(\Phi)\Theta_{{\rm gen},0}/\sigma`$. Define

```math
\eta_{\rm gen}
=\frac{L^2\|q\|^2\|z_{\rm gen}\|^2}{4c_B},
\qquad
E_{{\rm gen},\min}
=\frac{4c_B}{L^2D_{\rm gen}\|q\|^2}.
```

The actual scalar bound QB11 now proves exactly

```math
E_{{\rm gen},\min}\le\frac{\exp(o(d))}{\eta_{\rm gen}}.
\tag{QP15}
```

No lower bound for this $`\eta_{\rm gen}`$ is established. The
full-vector inequality QP2 cannot be applied after the mass average
and cyclic projection without an additional argument.

## 14. Exact mass of the proper quaternion genus

The map $`h_i\mapsto L_i=B\cap h_i\widehat O_B`$ identifies QP6
with the proper isometry classes in the genus of the norm lattice
$`O_B`$. Its stabilizer is exactly
$`\mathop{\mathrm{Aut}}^+(L_i,\mathop{\mathrm{Nrd}})`$.
Locally, an improper isometry from $`O_B`$ to a lattice in its genus
can be composed on its domain with quaternion conjugation. This
makes it proper without changing the image. Thus the local special-
orthogonal genus omits no lattice of the orthogonal genus; proper
global classes remain distinct as required.

[Kirschmer–Nebe, *Quaternary quadratic lattices over number fields*](https://www.math.rwth-aachen.de/~Markus.Kirschmer/papers/quaternary.pdf),
Section 2, Proposition 3.2 and Theorem 6.4, use exactly these proper
classes and stabilizers. Proposition 3.2 makes a maximal order a
maximal norm lattice. Theorem 6.4 gives

```math
m_H=\sum_i\frac1{w_i}
=2^{1-2d}\zeta_F(-1)^2
 \prod_{v\in S_B}\frac{(q_v-1)^2}{2},
\tag{QM1}
```

where $`S_B`$ is the finite ramification set of $`B`$. There is no
ideal-class mass substitution. The theorem and its full displayed
proof on PDF p. 8 were read; the external mass formulas it invokes
are not reproved here. Scaling lattices by two is a genus bijection
preserving isometry groups. Therefore QM1 is also the mass of the
actual supports $`P_i=2L_i`$, although they are not maximal integral
lattices for the unscaled norm.

The completed totally real zeta function satisfies

```math
\Lambda_F(s)
=D_F^{s/2}[\pi^{-s/2}\Gamma(s/2)]^d\zeta_F(s)
=\Lambda_F(1-s).
```

Evaluation at $`-1`$ and two gives
$`\zeta_F(-1)=(-1)^dD_F^{3/2}\zeta_F(2)/(2^d\pi^{2d})`$.
Hence, retaining all quaternion ramification,

```math
m_H=2D_F^3R_B^2(16\pi^4)^{-d}\zeta_F(2)^2C_B,
\qquad
C_B=\prod_{v\in S_B}\frac{(1-q_v^{-1})^2}{2}.
\tag{QM2}
```

The rational primes below $`S_B`$ lie in the fixed ramification
set of $`B_0`$. For each residue-degree cutoff $`T`$, the low-degree
places number $`o(d)`$, and the rest number at most $`d/(T+1)`$
above each rational prime. Thus $`|S_B|=o(d)`$. Since
$`8^{-|S_B|}\le C_B\le1`$ and $`\log\zeta_F(2)=o(d)`$,

```math
m_H=2D_F^3R_B^2(16\pi^4)^{-d}\exp(o(d)).
\tag{QM3}
```

Here the error is a signed real quantity of magnitude $`o(d)`$,
so the asymptotic is two-sided. It does not assert
$`R_B=\exp(o(d))`$.

QP1 and QM2 remove the unspecified auxiliary class mass from QP12.
For $`B_0=(-3,-1)_{\mathbb Q}`$, the
[actual marked-density proof](quaternion-marked-density.md#4-mass-and-source-cancellation-without-the-missing-overlap)
identifies the required local stabilizers and spinor factors and gives

```math
\frac{\mathcal V_G}{m_H}N_*
\le4\pi^2\rho_{\mathfrak m}D_F^{-1}
 \left(\frac{3C_H}{2048\pi^4}\right)^d\exp(o(d)).
```

All $`R_B`$ powers cancel in this estimate for the actual compact
stabilizing $`O_E\perp O_B`$. Its proof retains the connected-parahoric
comparison and physical Haar conversion. Combining it with the
[actual orbit bound](quaternion-auxiliary-orbit-rank.md#7-the-exact-remaining-overlap-budget)
and the scalar estimate gives

```math
r(h_{\min})\frac{\mathcal V_G}{m_H}N_{\min}
\le4\pi^2\rho_{\mathfrak m}D_F^{-1}
\left(\frac{3C_w}{8\pi^4}\right)^d
\frac{\exp(o(d))}{\eta_{\rm gen}},
\qquad \frac{3C_w}{8\pi^4}<\frac78.
```

The [wider-band consequence](wide-elliptic-hilbert-band.md#4-the-same-coefficient-source-and-the-remaining-overlap-target)
proves that $`\eta_{\rm gen}\ge L D_F^{-1}\exp(-o(d))`$
would suffice along hypothetical Salem sequences tending to one.
This is the remaining actual weighted-product lower bound, not a
consequence of multiplying the baseline by the volume and rank.

## Written-proof and source review

This note combines the complete H6 normalization, QB scalar bound,
QP source/packet proof and QM mass calculation. The coordinating
researcher and author read all four complete drafts. The three-flow
researcher independently read H6, QB and QM; the five-flow researcher
independently read H6 and QP, including the explicit nonzero-form
condition before division by the realized rank. These are written
proof and dependency reviews, not formal verification.

The actual primary reads include GQT v3 Section 2.5, Theorem 7.1
and Sections 11.1–11.7 including the proof of Theorem 11.4;
Voight's Theorem 13.3.11 and proof, printed pp. 200–201, and the
trace/discriminant statements and proofs on pp. 238–241;
Labesse–Schwermer's chosen-center construction and Theorem 5.2.2
with proof; Blasius's Theorem 1 and Section 2.2; the FHR arithmetic
Margulis theorem and its proof; and Kirschmer–Nebe Section 2,
Proposition 3.2 with proof, and Theorem 6.4 with its full displayed
proof. The external theorems are used as established inputs; no
whole-book or whole-paper proof audit is claimed. The Bruinier–Funke
local formula is reused through the previously source-reviewed
quaternary construction.

The author, coordinating researcher, three-flow researcher and five-flow
researcher read the complete saved integration and both navigation
diffs. The separate marked-density draft received full coordinating,
tensor and five-flow proof/source review; its link and consequence
above are a subsequent explicit integration delta. The later
compact-orbit and wider-band links use independently reviewed proofs;
their stated consequences retain the unproved lower overlap.
No numerical experiment, Lean proof or quantitative genus-product
lower bound is claimed.
