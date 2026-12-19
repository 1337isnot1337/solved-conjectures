# Marked orthogonal density and the maximal auxiliary norm order

**Reviewed research, 2026-12-01.** This computes the actual marked
special-orthogonal density by Spin compact volumes. For
$`M=O_E\perp O_{F(\sqrt{-3})}`$, it proves
$`\mathcal V_M/V_{\max}\le R_E^7=\exp(o_B(d))`$ at bounded Mahler
measure. The literal source orbit under this compact and its theta
energy remain separate. The cycle construction is Salem-only.

Retain the [normalized auxiliary construction](diagonal-auxiliary-plane-optimization.md#8-a-canonical-fractional-ideal-at-three):
```math
 W=(E,N_{E/F})\perp\langle1,3\rangle,\qquad
 L=O_E\perp O_F\perp I_3,\qquad
 K_0=\mathop{\mathrm{Stab}}_{SO(W)(\mathbb A_f)}(\widehat L).
```
Put $`K=F(\sqrt{-3\Delta})`$ and
$`\mathcal B=C^0(W)=(-3,-1)_K`$. The center has one complex
place and $`2d-2`$ real places. Write
```math
 G=SO(W),\qquad H=\mathop{\mathrm{Spin}}(W)
       =\mathop{\mathrm{Res}}_{K/F}SL_1(\mathcal B),\qquad p:H\longrightarrow G.
```
The kernel is $`\mu_2`$. Physical hyperbolic volume has curvature
$`-1`$. If the principal time-oriented component at $`K_0`$ has
volume $`V_0`$ and full $`SO`$ probability mass $`m_0`$, put
$`\mathcal V_0=V_0/m_0`$. The comparison is
[CV3's norm-one maximal-order volume](quaternary-km-norm-and-volume.md#12-the-auxiliary-maximal-order-volume),
without a quaternion-normalizer quotient.

## 1. Global measures and the principal component

Choose a nonzero $`F`$-rational invariant top form $`\omega_G`$
and put $`\omega_H=p^*\omega_G`$. Both groups have dimension six
over $`F`$. Their semisimple Tamagawa measures use the same
global factor $`D_F^{-3}`$ and no convergence factors. Distribute
that common factor identically in both products. On each local
analytic chart where $`p`$ is injective, the measures agree by
change of variables. Replacing $`\omega_H`$ by a matrix-coordinate
form over $`K`$ would require its determinant factor.

The established Tamagawa values are
```math
                         \tau(G)=2,\qquad \tau(H)=1.
 \tag{JV1}
```
[Ono, *On Tamagawa Numbers*, PSPM IX, printed pp. 122–124 and 128](https://www-fourier.univ-grenoble-alpes.fr/~panchish/ETE%20LAMA%202018-AP/Borel_Algebraic%20Groups%20and%20Discontinuous%20Subgroups.pdf)
was actually read. Sections 1–2 give semisimple convergence,
measure normalization and restriction-of-scalars compatibility;
Section 4, Example (1), states these orthogonal and Spin values
over a number field. Those established values are invoked here.

Let $`G_\infty^+`$ be the primary time-preserving component,
with the whole compact group at every other real place, and
$`c_G`$ its compact-fiber measure over $`\mathbb H^3`$.
There is no generic finite kernel for $`G(F)`$ on this space:
a rational matrix whose primary real matrix is the identity is
itself the identity. Nonidentity elliptic fixed sets have physical
measure zero, with their usual orbifold weights.

The principal patch is $`G(F)G_\infty^+K_0`$. The rational
$`-1`$ belongs to $`K_0`$ and interchanges the primary real
components. Choosing the positive component therefore gives the
whole principal patch without an extra factor two. Integrating
over a fundamental domain for $`G(F)\cap(G_\infty^+K_0)`$,
then over $`K_0`$, gives
```math
 m_0=\frac{c_G\mathop{\mathrm{vol}}_G(K_0)V_0}{\tau(G)},
 \qquad
 \mathcal V_0=\frac{\tau(G)}{c_G\mathop{\mathrm{vol}}_G(K_0)}.
 \tag{JV2}
```
This uses neither strong approximation for $`SO`$ nor equality
of component volumes. All actual component distinctions remain
in $`m_0`$.

## 2. The norm-one maximal-order comparison

Choose local maximal orders whose norm-one groups contain
$`\widetilde K_{0,v}=p^{-1}(K_{0,v})`$. A compact subgroup of a
split $`SL_2`$ fixes a vertex of its tree: vertex type is
preserved, so an edge cannot be inverted. For a division algebra,
the whole norm-one group is the maximal-order compact. Use the
common unramified order almost everywhere. These local choices
patch to a global maximal order $`\mathcal O_{\mathcal B}`$.
Set
```math
 K_{H,\max}=\widehat{\mathcal O}_{\mathcal B}^{\,1},
 \qquad j_v=[K_{H,\max,v}:\widetilde K_{0,v}].
 \tag{JV3}
```
Both factors above $`v`$ are included when $`K_v`$ splits.

Strong approximation holds for $`H`$ away from infinity,
because $`\mathcal B`$ splits at the complex place of $`K`$.
Thus $`H(\mathbb A)=H(F)H_\infty K_{H,\max}`$.
[Voight, *Quaternion algebras*, v1.0.7u, printed pp. 473–474](https://jvoight.github.io/quat-book.pdf),
Definition 28.5.1, Theorem 28.5.3 and Corollary 28.5.12, were
actually read for this application. No audit of the entire
external proof is claimed.

Let $`c_H`$ be the compact-fiber measure of $`H_\infty`$.
The local spin map has two sheets at every real place, so
```math
                              c_H=2^dc_G.
 \tag{JV4}
```
The norm-one rational lattice has generic physical kernel
$`\{1,-1\}`$. These are the only elements acting identically
at the primary complex place, since $`K`$ embeds faithfully
in $`\mathbb C`$. Its compact fiber has measure $`c_H/2`$.
Consequently
```math
 \tau(H)=\mathop{\mathrm{vol}}_H(K_{H,\max})\frac{c_H}{2}V_{\max},
 \qquad
 V_{\max}=\frac{2\tau(H)}
                 {c_H\mathop{\mathrm{vol}}_H(K_{H,\max})}.
 \tag{JV5}
```
This is CV3's norm-one volume, independent of the maximal-order
type. No full quaternion normalizer has been used.

## 3. The finite spinor factor

Let $`\theta_v:G(F_v)\to F_v^\times/F_v^{\times2}`$ be the
spinor norm and $`t_v=|\theta_v(K_{0,v})|`$. Its kernel is
$`p(H(F_v))`$. The local cover has two points per fiber, so
```math
 \mathop{\mathrm{vol}}_G(K_{0,v})
   =\frac{t_v}{2}\mathop{\mathrm{vol}}_H(\widetilde K_{0,v}).
 \tag{JV6}
```
This includes residue characteristic two: the derivative of
$`p`$ already occurs in $`p^*\omega_G`$. An extra absolute
value of two would count it twice. Almost everywhere $`t_v=2`$
and $`j_v=1`$. Thus JV1–JV6 give
```math
 J_0:=\frac{\mathcal V_0}{V_{\max}}
     =\frac{2^d}{\prod_{v<\infty}(t_v/2)}\prod_{v<\infty}j_v.
 \tag{JV7}
```
No additional class-number or spinor-genus factor is dropped.

Let $`u_v=|O_v^\times/O_v^{\times2}|`$. Every norm of an
$`O_{E,v}`$-unit is represented in $`L_v`$ by a vector
$`x`$ of unit norm. Its reflection is integral, since
$`B(y,x)/Q(x)\in O_v`$ for $`y\in L_v`$. The first auxiliary
unit vector $`e`$ has norm one, so $`r_xr_e\in K_{0,v}`$
has spinor norm $`Q(x)`$. Hence the spinor image contains the
square classes of $`N(O_{E,v}^\times)`$.

Unit norms are surjective at unramified and split quadratic
places. At a ramified quadratic place they have index at most
two by the local norm theorem; a norm of valuation zero has a
unit preimage. Thus
```math
 t_v\ge u_v\quad\text{if }E_v/F_v\text{ is unramified or split},
 \qquad t_v\ge u_v/2\quad\text{otherwise}.
 \tag{JV8}
```
The square map on units has two-element fibers and derivative
of absolute value $`|2|_v`$. Change of variables gives
$`u_v=2/|2|_v`$, equal to two at odd places and $`2q^e`$
at a dyadic place with $`e=v(2)`$. Therefore
```math
 \prod_{v<\infty}(u_v/2)=2^d,\qquad
 J_0\le2^{b_{\rm rel}}\prod_vj_v.
 \tag{JV9}
```
Here $`b_{\rm rel}`$ counts relative ramified primes.
[RC3](relative-lvalue-damping.md#8-fixed-cyclotomic-resultants-remove-the-exponential-relative-discriminant-loss)
gives $`2^{b_{\rm rel}}\le R_E=\exp(o_B(d))`$. The independent
archimedean factor cancels, while all compact indices remain.

## 4. The canonical enlargement at an unramified dyadic place

Work locally with arbitrary $`e=v(2)`$, residue size $`q`$,
and unramified or split $`E/F`$. Put $`A=F(\sqrt{-3})`$,
also unramified or split. Then
```math
 L=O_E\perp O[\sqrt{-3}],\qquad M=O_E\perp O_A,\qquad
 O[\sqrt{-3}]=O+2O_A.
 \tag{JV10}
```
The polar form on $`M`$ is unimodular, and
```math
                      M=\{y\in L^\vee:Q(y)\in O\}.
 \tag{JV11}
```
The forward inclusion is immediate. Conversely, the unramified
norm plane makes $`y_E`$ integral. Then $`N_A(y_A)`$ is
integral, and pairing with the auxiliary vector one makes
$`\mathop{\mathrm{Tr}}_A(y_A)`$ integral. Integral trace and
norm force $`y_A\in O_A`$. This also works in the split
algebra, where both coordinates satisfy that monic polynomial.
Hence $`K_0`$ preserves $`M`$.

In the basis $`1,\vartheta`$, with
$`\vartheta=(1+\sqrt{-3})/2`$, the auxiliary norm is
$`a^2+ab+b^2`$ and the polar matrix is
$`\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)`$.
For $`v=(-1/3,2/3)`$, one has $`Q(v)=1/3`$ and
$`B(a+b\vartheta,v)=b`$. Thus
```math
                         L=\{x\in M:B(x,v)\in2O\}.
 \tag{JV12}
```
Its stabilizer in $`SO(M)`$ is the stabilizer of the free line
$`Rv`$ for $`R=O/2O`$. The scalar on that line satisfies
$`s^2=1`$. There are exactly $`q^{\lfloor e/2\rfloor}`$
such scalars, because $`(s-1)^2=0`$ in this possibly
nonreduced characteristic-two ring.

## 5. The exact dyadic Spin indices

The center $`K_v`$ splits when $`E`$ and $`A`$ have the
same unramified type, and is an unramified field otherwise.
The quaternion algebra $`(-3,-1)`$ splits over $`\mathbb Q_2`$.

In the split-center case, $`M`$ is the determinant lattice
$`M_2(O)`$. If both norm planes are nonsplit, choose a unit
of norm $`-1`$ and obtain a primitive isotropic vector.
An integral polar-unit partner can be made isotropic by
subtracting its norm times that vector. The binary complement
is split because the total discriminant is a square.
Unimodularity gives a second integral hyperbolic pair.

Spin acts by $`X\mapsto gXh^{-1}`$. Its lattice preimage is
$`SL_2(O)^2`$: the four matrix units force both Cartan
exponents to vanish. Reduction onto $`SL_2(R)`$ is surjective
by lifting a primitive column and solving the determinant
equation. Left multiplication is transitive on matrices of
fixed unit determinant. Dividing their number by the exact
scalar count in JV12 gives
```math
 j_v=[p^{-1}(K_M):p^{-1}(K_0)]
       =q^{3e-\lfloor e/2\rfloor}(1-q^{-2})
                  \quad(K_v\text{ split}).
 \tag{JV13}
```

In the nonsplit-center case, exactly one norm plane is split.
Write $`Q=xy+N_K(z)`$ and choose a unit $`t`$ with
$`N_K(t)=-1`$. The matrix
$`\left(\begin{smallmatrix}x&tz\\\overline{tz}&y\end{smallmatrix}\right)`$
has determinant $`Q`$. Spin acts by $`X\mapsto gXg^*`$;
its lattice preimage is $`SL_2(O_K)`$ by the diagonal
Cartan test.

Over $`R_K=O_K/2O_K`$, this group is transitive on invertible
Hermitian matrices of fixed unit determinant. A vector of unit
norm exists modulo the residue field: if both diagonal entries
vanish, the cross coefficient has a nonzero trace pairing.
Lift that vector, split its perpendicular line and normalize
using the surjective unit norm. Equal determinants leave a
norm-one determinant for the change of basis; correct it with
a diagonal unitary isometry. The same argument works over
the finite local ring.

The stabilizer is $`SU_2(R)`$. Its residue group has order
$`q(q^2-1)`$, from the $`q^3-q`$ unit vectors of a
two-dimensional Hermitian space. Each further congruence
layer has size $`q^3`$: the trace-zero unitary Lie algebra
has dimension three and the unramified trace map is onto.
Consequently
```math
 |SL_2(R_K)|=q^{6e}(1-q^{-4}),\qquad
 |SU_2(R)|=q^{3e}(1-q^{-2}),
```
and division by the scalar count gives
```math
             j_v=q^{3e-\lfloor e/2\rfloor}(1+q^{-2})
                         \quad(K_v\text{ nonsplit}).
 \tag{JV14}
```
These are compact indices, not source-orbit bounds. Their
order is already $`q^3`$ when $`e=1`$. The following
sections use $`K_M`$ itself as the base compact instead.

## 6. The global maximal auxiliary order

Now set $`A=F(\sqrt{-3})`$ globally and
```math
 M=O_E\perp O_A,\quad
 K_M=\mathop{\mathrm{Stab}}_{SO(W)(\mathbb A_f)}(\widehat M),\quad
 J_M=\frac{\mathcal V_M}{V_{\max}},\quad
 \mathcal V_M=\frac{V_M}{m_M}.
```
The mass $`m_M`$ is still the actual full $`SO`$ probability
mass.

The order $`J=O_F+I_3\sqrt{-3}`$ is integral and
multiplicatively closed because $`3I_3^2`$ is integral.
At odd places its discriminant exponent is zero, except
above three where it is $`v(3)-2\lfloor v(3)/2\rfloor`$,
either zero or one. A nontrivial maximal-order index would
reduce that exponent by at least two, so $`J`$ is maximal
at odd places. At two, $`(1+\sqrt{-3})/2`$ satisfies
$`X^2-X+1`$ with unit discriminant. Thus
```math
 \mathfrak d_{A/F}=3I_3^2,\qquad N\mathfrak d_{A/F}=R_3,\qquad
 [O_A:J]=2^d,\qquad D_A=D_F^2R_3.
 \tag{MO1}
```
The ramified auxiliary places lie above three and have
discriminant exponent one, with arbitrary absolute
ramification in $`F`$.

## 7. Maximal Spin compacts when one norm plane is unramified

Suppose at least one norm algebra is unramified or split.
Choose a unit of norm $`-1`$ there and the vector one in
the other factor. The resulting primitive isotropic vector
has a polar-unit partner, since the unramified pairing is
unimodular. Subtracting the partner's norm times the
isotropic vector produces an integral hyperbolic plane:
```math
                              M=H_O\perp C.
 \tag{MO2}
```

If both factors are unramified or split, the complement
$`C`$ is polar-unimodular. In the field-center case write
its form as $`\lambda N_K`$. Absorb an even valuation
into the variable, leaving $`v(\lambda)=0`$ or one.
Integrality places $`C`$ inside $`O_K`$. Valuation one
would give discriminant exponent at least two, a
contradiction. Thus the scalar is a unit, and equal
discriminants force $`C=O_K`$. In the split case a
primitive isotropic vector and a polar-unit partner give
$`H_O`$.

If exactly one factor ramifies, the center is its
unramified quadratic twist and has the same discriminant
exponent. Unramified twisting preserves the conductor of
a ramified quadratic character. The complement in MO2
has that exponent. Write its form as $`\lambda N_K`$.
Ramified norm valuations attain every integer, so rescale
to make $`\lambda`$ a unit. Integrality then embeds
$`C`$ in $`O_K`$, and equal discriminants force index one.
Hence
```math
 C\text{ is a unit-scaled maximal quadratic norm-order lattice}.
 \tag{MO3}
```
These are the local norm and conductor-discriminant inputs
already reviewed in [CT](odd-twisted-km-period.md).
Every pairing and discriminant here is relative to $`O_F`$.

The spin factors split in these cases. The quaternion
$`(-3,-1)`$ can ramify only above three. If $`A`$ ramifies
there while $`E`$ does not, the ramified quadratic center
extension kills its possible invariant $`1/2`$. If $`A`$
is unramified above three, $`v(3)`$ and therefore
$`[F_v:\mathbb Q_3]`$ are even, so the invariant is already
zero. At other finite primes the rational algebra is split.

For split center, MO2 is the determinant lattice with Spin
preimage $`SL_2(O)^2`$. For field center it is the
Hermitian determinant lattice, up to an overall unit
scalar and a unit change of one diagonal coordinate.
Its preimage is $`SL_2(O_K)`$: Cartan decomposition
changes the diagonal entries by opposite powers of
$`N(\varpi_K)`$, forcing exponent zero. Therefore
```math
 j_v(K_M)=1\quad
 \text{unless both }E_v/F_v\text{ and }A_v/F_v\text{ ramify}.
 \tag{MO4}
```
An overall scalar leaves the orthogonal group, lattice
stabilizer and Spin cover unchanged. No ramified unit
norm-surjectivity was assumed.

## 8. Every exceptional odd-prime case

If both factors ramify, the prime lies above three and
both discriminant exponents are one. An integral basis
gives
```math
                 M=\langle1,1,-\varpi u,-\varpi v\rangle,
                           \qquad u,v\in O^\times.
 \tag{MO5}
```
Put $`U=\langle1,1\rangle`$ and
$`C_0=\langle-u,-v\rangle`$. Each is split or an
unramified anisotropic norm plane; these residue alternatives
lift at this odd prime.

If both are split, use the determinant lattice
```math
 \left\{\begin{pmatrix}a&\varpi b\\c&d\end{pmatrix}
                         :a,b,c,d\in O\right\}.
```
It lies between $`\varpi M_2(O)`$ and $`M_2(O)`$.
The two level-$`\varpi`$ principal congruence subgroups
of $`SL_2(O)`$ preserve it by left and right multiplication.

If $`U`$ is split and $`C_0=tN_K`$ is an unramified
norm plane with $`t`$ a unit, the form
$`xy+\varpi tN_K(z)`$ is $`-\varpi t`$ times determinant on
```math
 \left\{\begin{pmatrix}x&z\\\bar z&-y/(\varpi t)\end{pmatrix}
                         :x,y\in O,\ z\in O_K\right\}.
```
The level-$`\varpi`$ subgroup of $`SL_2(O_K)`$
preserves it. In $`gXg^*`$, off-diagonal changes from the
$`\varpi^{-1}`$ diagonal entry are integral; its contribution
to the opposite diagonal has two factors of $`\varpi`$.
The inverse has the same property.

If $`U`$ is anisotropic and $`C_0`$ split, the lattice
is a unit scalar times a Hermitian determinant lattice
with diagonal ideals $`\varpi O,O`$ and off-diagonal ideal
$`O_K`$. It lies between $`\varpi\mathop{\mathrm{Herm}}_2(O_K)`$
and $`\mathop{\mathrm{Herm}}_2(O_K)`$, so the same congruence
subgroup preserves it.

If both are anisotropic, they are unit-scaled norms of
the same unramified field $`K_0/F`$. The lattice is
the norm lattice of the division order
```math
 \mathcal O_D=O_{K_0}+O_{K_0}\Pi,\qquad \Pi^2=\varpi t,\qquad
 N_D(x+y\Pi)=N_{K_0}(x)-\varpi tN_{K_0}(y).
```
The two terms have valuations of different parity.
The norm is integral exactly when both coordinates are
integral. This ring contains every element of integral
reduced norm and is the maximal order. Both norm-one
Spin factors preserve it, giving index one.

The congruence subgroups exhibited in the other cases have
indices $`q^6(1-q^{-2})^2`$ and $`q^6(1-q^{-4})`$ in a
maximal Spin compact. All maximal norm-one compacts have
the same Haar volume: their vertex stabilizers are
conjugate under $`PGL_2`$, whose induced adjoint determinant
has absolute value one. The inclusion therefore bounds
the actual volume ratio even if another maximal compact
contains the full lattice preimage. In all cases
```math
                              j_v(K_M)\le q^6.
 \tag{MO6}
```
Only primes in $`\mathfrak d_{E/F}`$ are charged; no
absolute dyadic ramification exponent appears.

## 9. The actual subexponential marked density

Apply JV7–JV9 to $`K_M`$. Reflections from either norm
plane give every unit square class if one factor is
unramified or split. If both ramify, the unit-index
loss is at most two. Each exceptional prime has exponent
one in $`\mathfrak d_{E/F}`$. Thus
```math
 \begin{aligned}
 J_M
 &=\frac{2^d}{\prod_v\bigl(|\theta_v(K_{M,v})|/2\bigr)}
                       \prod_vj_v(K_M)
 \\ &\le\prod_{\substack{v:\ E_v/F_v,\ A_v/F_v
                       \\ \text{both ramified}}}2q_v^6
 \le R_E^7=\exp(o_B(d)).
 \end{aligned}
 \tag{MO7}
```
This uses the full $`SO`$ probability measure and actual
principal component. No mass has been replaced by an
assumed equal share. The comparison volume remains CV3's
norm-one maximal-order volume.

## 10. Axis normalizer and the unchanged-energy frame

The intersection $`M\cap E=O_E`$ keeps translation
subgroup $`\beta^{\mathbb Z}`$, by
[QG's rational block argument](quaternary-km-norm-and-volume.md#7-the-integral-rotational-kernel).
The auxiliary oriented kernel is
```math
 C_A=\{z\in O_A^\times:N_{A/F}(z)=1\}=\mu(A).
 \tag{MO8}
```
Every embedding of such an integer has modulus one.
Its powers have bounded integral polynomial coefficients,
so two powers coincide. Conversely roots of unity have
norm one under CM conjugation. If $`m=|\mu(A)|`$, then
$`\varphi(m)\le2d`$. The prime-power product gives
$`\varphi(m)^2/m\ge1/2`$: only the factor for $`2^1`$
is below one, and it equals $`1/2`$. Hence $`m\le8d^2`$.

The map $`-\iota`$ on $`E`$, together with conjugation
on $`A`$, is an integral time-preserving axis reversal
of determinant one and order two. The exact full
normalizer degree modulo $`\beta^{\mathbb Z}`$ is
```math
                          \nu_M=2m\le16d^2.
 \tag{MO9}
```
For $`L_*\le1/10`$, the
[pure-translation tube proof](quaternary-km-norm-and-volume.md#8-disjoint-tubes-for-these-pure-hyperbolics)
still applies. The bundle retains the unitary fiber
actions of rotations and reversal.

For an unchanged cyclic source with period two, let
$`N_\omega`$ be its original probability energy and
$`r_M=\dim\mathop{\mathrm{span}}\sigma(K_M)\Psi`$. The
[equivariant compact-frame argument](quaternary-cyclic-orbit-collar.md#2-a-single-schwartz-quotient-bounds-the-realized-orbit-rank)
gives
```math
 L_*\ge\frac{4A_3(1)}{\nu_M r_M\mathcal V_MN_\omega}.
```
At relatively ramified places $`K_M`$ need not contain
$`K_0`$. Containment is unnecessary: the same adelic
form has an open stabilizer inside $`K_M`$, whose normal
core gives the bundle. The evaluation vector is still
fixed by $`\beta`$.

MO7 controls the density for this maximal norm lattice.
It does not transfer the earlier $`K_0`$ orbit bound
to $`K_M`$, or bound the source energy. A change of
Schwartz support requires its own normalization and
actual orbit proof. The all-reciprocal goal still
requires a higher-signature cycle argument.

## Written-proof review

The tensor researcher wrote and read the complete JV1–JV14
and MO1–MO9 drafts. The coordinating, five-flow and three-flow researchers
independently read both entire actual proofs and passed them.
Their JV reviews included the specified Ono and Voight
passages, CV3, the pulled-form factors and both local indices.
Their MO reviews checked the order discriminant, all
ramified cases, marked spinor cancellation and polynomial
normalizer. The author, coordinating reviewer and three-flow
reviewer then read the complete saved proof and passed its
final mathematical review; the coordinating and three-flow
reviewers also read the joint navigation. No uniform energy
or new orbit-rank bound, formal verification or numerical
test is claimed here.
