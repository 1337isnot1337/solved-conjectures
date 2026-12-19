# Quaternion ramification choices with subexponential finite discriminant

**Reviewed conditional source improvement, 2026-12-01.** The quaternion
auxiliary can be chosen with $`R_B=\exp(o(d))`$ whenever the Salem
trace field has even degree, or has odd degree and its quadratic norm
extension ramifies at some finite place. The actual source, marked
density, proper genus mass and $`256^d\exp(o(d))`$ orbit bound
are checked for these choices.
The sufficient lower covariance target improves from
$`(1/4)^d\exp(-o(d))`$ to $`(1/16)^d\exp(-o(d))`$.
This lower bound remains unproved. Odd-degree fields whose norm
extension is unramified at every finite place are not covered by
the improvement. The original full reciprocal-signature objective
remains open.

## 1. The two global choices and their actual sources

Let $`F`$ be the totally real Salem trace field, $`d=[F:\mathbb Q]`$,
and $`E/F`$ its quadratic norm extension. Put
$`R_E=N_{F/\mathbb Q}(\mathfrak d_{E/F})`$.
Along the bounded-Mahler families in use,
[the proved relative-discriminant estimate](relative-lvalue-damping.md#8-fixed-cyclotomic-resultants-remove-the-exponential-relative-discriminant-loss)
is $`R_E=\exp(o(d))`$.

If $`d`$ is even, choose $`B/F`$ ramified at every real place and
at no finite place. If $`d`$ is odd and $`E/F`$ ramifies at a
finite place $`v_0`$, choose $`B`$ ramified at every real place
and exactly at $`v_0`$. Both choices exist by
[Voight, *Quaternion Algebras*, v1.0.7u](https://jvoight.github.io/quat-book.pdf),
Main Theorem 14.6.1, printed p. 223: finite even-cardinality sets
of noncomplex places are precisely the ramification sets of
quaternion algebras. The prescribed cardinalities are $`d`$ and
$`d+1`$, respectively. The classification gives uniqueness up to
$`F`$-algebra isomorphism. Its full external proof is not reaudited.

Choose any maximal order $`O_B`$ and use the literal source

```math
W=N_{E/F}\perp\mathop{\mathrm{Nrd}}_B,\qquad
M=O_E\perp O_B,\qquad P=2O_B,\qquad
\Psi=\phi_E\otimes1_{\widehat P}.
\tag{RQ1}
```

Here $`\phi_E`$ is the unchanged
[binary cutoff and character vector](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector).
At each split finite place, the maximal-order norm is isometric
to the determinant on $`M_2(O_v)`$. These are local isometries;
no global free basis or matrix-algebra identification is assumed.
The finite reduced discriminant satisfies

```math
R_B=
\begin{cases}
1,&d\text{ even},
\\ Nv_0\le R_E,&d\text{ odd and }v_0\mid\mathfrak d_{E/F}.
\end{cases}
\tag{RQ2}
```

This constructs new actual sources and covariances. It does not
identify their product norms with the former fixed
$`(-3,-1)_{\mathbb Q}`$ source.

## 2. The actual division-order isometry image

The odd-degree choice has just one finite division place.
The following calculation includes residue characteristic two.
Let $`O`$ be the local integer ring, with uniformizer
$`\varpi`$ and residue size $`q`$. Write the division maximal
order as

```math
O_D=S+Sj,\qquad j^2=\varpi,\qquad ja=\overline a j,
\tag{DI0}
```

where $`S/O`$ is the unramified quadratic integer ring.
This is the maximal-order description used in
[QB7](quaternion-auxiliary-rallis-interface.md#7-two-polar-unit-directions-in-every-maximal-quaternion-order).
Its norm polar exponents are $`(0,0,1,1)`$, including at two.

For $`m\ge1`$ put $`R_m=O_D/\varpi^mO_D`$ and
$`A_m=O/\varpi^mO`$. The residue field of the division order
has $`q^2`$ elements. Hence

```math
|R_m^\times|=q^{4m}(1-q^{-2}),\qquad
|A_m^\times|=q^m(1-q^{-1}).
```

Reduced norm onto $`A_m^\times`$ is surjective already on
$`S^\times`$. For completeness, the residue-unit norm is the
surjective finite-field norm. Lifting from depth $`k`$ to
$`k+1`$ uses

```math
N(1+\varpi^kz)
=1+\varpi^k\mathop{\mathrm{Tr}}(z)
\pmod{\varpi^{k+1}},\qquad k\ge1.
```

The residue trace of the unramified extension is onto even at two,
and successive lifts converge. In particular the norm map
$`1+\varpi^mS\to1+\varpi^mO`$ is onto.

Equal-norm pairs $`(a,b)\in(R_m^\times)^2`$ act by
$`X\mapsto aXb^{-1}`$. The action kernel consists exactly of
simultaneous scalar units. Indeed, evaluating at $`X=1`$ gives
$`a=b`$. Choose $`\theta\in S`$ with
$`\theta-\overline\theta`$ a unit. Commuting with $`\theta`$
forces the $`Sj`$ coefficient of $`a`$ to vanish modulo
$`\varpi^m`$. Commuting with $`j`$ then forces
$`a-\overline a=0`$ modulo $`\varpi^m`$. Expressing $`a`$
in the basis $`1,\theta`$ shows $`a\in A_m`$.
Thus the center of $`R_m`$ is exactly $`A_m`$.

Every equal-norm residue pair lifts to an equal-norm integral pair.
After arbitrary unit lifts, correct their norm ratio in
$`1+\varpi^mO`$ using a unit in $`1+\varpi^mS`$.
The residue action is unchanged. These integral pairs preserve
$`O_D`$ and $`2O_D`$, and have determinant one because left and
right multiplication have determinants $`\mathrm{Nrd}(a)^2`$
and $`\mathrm{Nrd}(b)^{-2}`$.
The actual integral reduction image therefore has exact size

```math
\frac{|R_m^\times|^2}{|A_m^\times|^2}
=q^{6m}(1+q^{-1})^2.
\tag{DI1}
```

It is at least the split-block image
$`q^{6m}(1-q^{-2})^2`$ used in QO6.

## 3. A marked-compact comparison paid by relative ramification

At the chosen place, $`E/F`$ is ramified with discriminant
exponent $`\delta\ge1`$. The lattice
$`M=O_E\perp O_D`$ has relative polar determinant valuation
$`\delta+2`$. Its polar dual over $`O`$ satisfies

```math
[M^\sharp:M]=q^{\delta+2}.
```

Choose a maximal integral norm lattice $`L\supset M`$.
Such a lattice exists: polarization shows every integral
enlargement lies in $`M^\sharp`$, and the latter has only finitely
many intermediate modules over $`M`$. A finite $`O`$-module of
length at most $`\delta+2`$ is annihilated by
$`\varpi^{\delta+2}`$. Consequently

```math
M\subset L\subset M^\sharp,\qquad
\varpi^{\delta+2}L\subset M.
```

The kernel of reduction from $`\mathop{\mathrm{Stab}}(L)`$ to
$`\mathrm{GL}(L/\varpi^{\delta+2}L)`$ preserves $`M`$ in both
directions. Its index is at most $`q^{36(\delta+2)}`$. With any
common Haar normalization,

```math
\mathop{\mathrm{vol}}\mathop{\mathrm{Stab}}(M)
\ge q^{-36(\delta+2)}
 \mathop{\mathrm{vol}}\mathop{\mathrm{Stab}}(L)
\ge q^{-108\delta}
 \mathop{\mathrm{vol}}\mathop{\mathrm{Stab}}(L).
\tag{DI2}
```

No nesting of the two full stabilizers is asserted. The same
kernel-index argument holds on inverse images in Spin.
No absolute different or $`v(2)`$ enters this exponent.

## 4. The literal orbit rank retains its exponent

For the even-degree choice all finite quaternion blocks split.
The [complete QO argument](quaternion-auxiliary-orbit-rank.md)
therefore applies unchanged, including every relatively ramified
binary place above two. The exact binary cutoff, auxiliary support
$`2O_B`$ and equal-determinant matrix-pair action have the same
local forms.

For the odd-degree choice this also handles every place other than
$`v_0`$. If $`v_0`$ is odd, $`2O_D=O_D`$ and QO11's
principal subgroup $`K(\varpi)`$ fixes the literal seed. Its
$`q^{36}`$ bound is at most $`q^{500\delta}`$.

Suppose $`v_0`$ is dyadic and set $`e=v(2)`$.
If $`\delta>e`$, the QO10 entry count still applies:
$`K(\varpi^{2e+1})`$ fixes the vector, and

```math
\dim\mathop{\mathrm{span}}K\Psi
\le q^{36(2e+1)}
\le q^{8e+500\delta}.
```

This only uses integral quadratic norms and the actual additive
cutoff. It requires no unimodularity of the auxiliary polar form.

If $`\delta\le e`$, the binary norm's Eisenstein-basis calculation
gives $`\delta=2s`$, with $`s\ge1`$ and $`2s\le e`$.
Its polar inverse has denominator $`\varpi^s`$, while the
division block has denominator $`\varpi`$. The full polar inverse
therefore has denominator at most $`\varpi^s`$, so the
[QO8 actual-solution count](quaternion-auxiliary-orbit-rank.md#4-an-actual-solution-count-with-relative-loss)
applies.

Put $`m=e+s+1`$. QO9's binary-block congruences show that
$`K(\varpi^m)`$ fixes the seed's line. The norm-preservation
equation uses only the integrality of the auxiliary norm, so
the division block changes none of the three coefficient
congruences. The auxiliary support is preserved in both
directions. The binary norm-one torus has at least $`q^{e-s}`$
distinct reductions, and DI1 supplies the independent auxiliary
image. Thus

```math
\begin{aligned}
\dim\mathop{\mathrm{span}}K\Psi
&\le\frac{q^{15m+882s+21}}{q^{e-s}q^{6m}}

\\ &=q^{8e+892s+30}\le q^{8e+500\delta}.
\end{aligned}
\tag{RQ3}
```

The last inequality uses $`\delta=2s`$ and $`s\ge1`$.
All other local estimates are the existing QO ones, using local
bases and requiring no global freeness. Multiplication gives

```math
r(\Omega(h))
\le\dim\mathop{\mathrm{span}}K_f\Psi
\le256^dR_E^{500}8^{b_2}
=256^d\exp(o(d)).
\tag{RQ4}
```

Here $`b_2=o(d)`$ counts dyadic places by
[LF6](relative-lvalue-damping.md#2-small-residue-degrees-including-ramification).
No modular-type dimension or automorphic multiplicity is added.

## 5. Source, marked density and proper mass

The [QP lattice and source scales](quaternion-auxiliary-rallis-interface.md#1-exact-lattice-scales-and-the-full-holomorphic-adjoint)
apply to any totally definite quaternion algebra:

```math
c_B=4^dD_F^2R_B,\qquad
a_B=16^{-d}D_F^{-2}R_B^{-1}.
\tag{RQ5}
```

The signed rank-six character remains $`\eta_{E/F}`$, since a
quaternion norm has square determinant. The real Gaussian factor
remains $`\tfrac12(\pi/4)^{d-1}`$, with standard value at two
and good denominator $`\zeta_F(4)L_F(3,\eta_E)`$.
The new space has the same signatures and is anisotropic.
These formulas concern each new actual finite module; no isometry
with the old full source is needed.

The weight-three finite-tempered argument in QB is independent of
a rational model for $`B`$. At a split place its local scalar
bounds are unchanged. At an odd division place the auxiliary
exponents $`(0,0,1,1)`$ and the ramified binary cutoff's
$`(1,2)`$ still give the QB9 constant $`144`$.
At a dyadic division place, the exact scalar dilation by
$`\mathrm{diag}(2,1/2)`$ puts the auxiliary support at $`O_D`$.
There are still two zero polar exponents; QB10's largest-exponent
bound $`4e+2`$ is unchanged.
Thus

```math
\|\mathcal A_{6,B}\|\le\exp(o(d)).
\tag{RQ6}
```

The bad places are supported above two, in the relative
discriminant, and at the selected place already in that
discriminant. The former polynomial depth factors have logarithmic
sum $`o(d)`$; a selected odd varying prime contributes a fixed
local constant. A fixed rational ramification set is unnecessary.

At every split place the actual marked lattice is
$`H_O^2\perp O_E`$, maximal by the GHY (6.5) classification
already used in
[QD](quaternion-marked-density.md#1-actual-local-maximality-and-the-exceptional-enlargement).
This includes dyadic ramified $`E`$.
In the even-degree case no enlargement is needed.
In the odd-degree case DI2 compares the one exceptional actual
lattice with a maximal lattice at cost at most $`R_E^{108}`$.
The rank-six relatively ramified row of GHY Table 3 has
special-orthogonal factor $`1/2`$; QD's connected-cover comparison
makes its Spin factor at most one.
The local classification and maximal-parahoric facts remain external
inputs with the recorded QD review scope.

Reduced norms of maximal-order units surject onto local units,
through diagonal matrices in the split case and $`S^\times`$
in the division case. The integral unit-vector reflection products
in QD therefore give the same spinor-image cancellation, including
at two. No real-cover or class-count factor is discarded.
The actual marked volume satisfies

```math
V_{G,B}\le
2\pi^3D_F^{15/2}R_B^4
\left(\frac3{128\pi^9}\right)^d\exp(o(d)).
\tag{RQ7}
```

For even degree $`R_B=1`$ and no exceptional comparison occurs;
for odd degree the extra $`R_E^{108}`$ is absorbed in the displayed
subexponential factor.

The [exact proper genus mass](quaternion-auxiliary-rallis-interface.md#14-exact-mass-of-the-proper-quaternion-genus)
is still

```math
m_H=2D_F^3R_B^2(16\pi^4)^{-d}\zeta_F(2)^2
\prod_{v\in S_B}\frac{(1-q_v^{-1})^2}{2}.
\tag{RQ8}
```

The finite product is empty for even degree and has one factor for
the odd-degree choice. Its inverse is at most eight in the latter
case. This is the full proper special-orthogonal genus mass, not
an ordinary quaternion ideal-class count.

## 6. The new covariance and its sufficient target

Quaternion conjugation preserves every maximal order, since
$`\overline x=\mathrm{Trd}(x)-x`$. It remains the auxiliary
determinant-minus-one norm isometry. The QP/JP axis stabilizers,
class weights, reversal involution and degree-at-most-two weighted
tubes therefore carry over. Every nonzero auxiliary index from
$`2O_B`$ has trace at least $`4d`$, so the original unit-index
period proof also carries over.

Use the [full mass-weighted class covariance](quaternion-class-covariance.md)
for this new source, denoting it by $`K_B=T_B^*T_B`$.
The source-space fixer and geometric frame remain those of this
source. RQ2--RQ8 give the exact PN/QV multiplication

```math
L\,\mathrm{Cost}_B
\le
\frac{8\pi^2\rho_{\mathfrak m}R_B}
{h_EL\,\lambda_{\max}(K_B)}
\left(\frac3{2\pi^3}\right)^d\exp(o(d)).
\tag{RQ9}
```

Since $`R_B=\exp(o(d))`$, it is sufficient to prove

```math
h_EL\,\lambda_{\max}(K_B)
\ge(1/16)^d\exp(-o(d)).
\tag{RQ10}
```

Indeed RQ9 would then give a right side at most
$`8\pi^2\rho_{\mathfrak m}(24/\pi^3)^d\exp(o(d))`$,
and $`24/\pi^3<24/27=8/9`$. This tends to zero, contrary
to the fixed positive tube bound
$`L\,\mathrm{Cost}_B\ge2A_5(R)`$.
This is a conditional implication along hypothetical Salem
sequences tending to one, not a proof of RQ10.

The two choices cover even-degree fields and odd-degree fields with
finite relative ramification. For odd degree with no such
ramification, these improved choices give no conclusion.
The new covariance has not been compared to the old one, and no
largest-eigenvalue lower bound or Salem gap has been proved.

## Written-proof and source review

This combines the complete EQ1--6 draft at SHA-256
`d11f1a8e7eb5526e39a66ac26f25fbed3d69187d5e1b9b33e7d358faa3193352`,
the complete DI1--2 local proof at
`14ad2deb1bae30486b3529061da078190d033fb2829d7a483b1c2cab37ff6146`,
and the complete OQ1--6 draft at
`5417323685c302030d4667d42ae5dcf4e5ff3a341dd631a5cb5aabe93c60620f`.
The author and coordinating researcher independently derived the
division-image and compact-comparison arguments and each read
all three complete proofs. The five-flow reviewer independently
read and passed every draft and its used dependencies.

Actual reads included Voight's Main Theorem 14.6.1 on printed
p. 223 and its proof pointer, not the full external global
classification proof. The complete QD local/volume proof,
QO1--11, QB7--12, QP scales, QM2 and QV12 were reopened.
GHY and the proper-mass theorem retain their earlier source-review
scope; no new external norm theorem is invoked.
The author, coordinating and five-flow reviewers each read and passed
the complete saved proof and both navigation diffs. All local targets
and scoped Markdown and repair-idempotence checks passed. These
reviews retain the new-source distinction and both explicit remaining
gaps. No formal verification is claimed.
