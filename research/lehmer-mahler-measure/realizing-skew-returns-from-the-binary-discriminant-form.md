# Realizing skew Salem perpendiculars from the binary discriminant form

In the principal binary slice of the full-level Salem packet, a proposed rank-two quaternion projection can be tested without searching the quaternion records. An archimedean positivity condition and an isometry test on a finite binary quadratic module suffice for existence. Every admissible projection occurs at some record of **each** marked spinor component, with the same conditional mean multiplicity. One skew arc also supplies a common-unit-tangent height on every component. This gives a geometrical interpretation of one of the two arithmetic parameters in the skew count.

## The exact test at the finite places

Use the totally real field $`F`$ of even degree $`d`$, its Salem extension $`E/F`$, and the totally definite quaternion algebra split at all finite places. Write $`P=O_E`$ with quadratic form $`N=N_{E/F}`$, full polar dual $`P^\#=\mathfrak D_{E/F}^{-1}`$ and relative discriminant ideal $`\mathfrak d`$. Let $`M_i`$ run through the proper quaternion genus with its reciprocal-stabilizer probability. Consider a binary map and its residual quadratic form
```math
 Cx=ax+b\bar x,\qquad a,b\in O_E,\qquad q_C(x)=N(x)-N(Cx).
```
Keep maps for which $`q_C`$ is positive definite at every real place and $`C`$ maps the future timelike cone into the future cone at the primary place. These are directly testable on binary real matrices. Then the following three conditions are equivalent.

1. The map $`C`$ occurs as the binary projection of a principal marked lift into some $`P\perp M_i`$.
2. The form $`q_C`$ takes values in $`O_F`$ on $`P^\#`$.
3. The endomorphism induced by $`C`$ on $`P^\#/P`$ preserves its quadratic form $`x\mapsto N(x)\bmod O_F`$.

The integral coefficient condition on $`a,b`$ is necessary for every actual lift by IPR1. Conversely it implies that $`C`$ and its polar adjoint $`C^\dagger x=\bar a x+b\bar x`$ both preserve $`P`$ and $`P^\#`$. Thus the finite module map is well-defined. Its polar form is a perfect pairing with values in $`F/O_F`$, so any form-preserving endomorphism of this finite module is an automorphism. This gives the equivalence of conditions 2 and 3, with a finite test only at primes dividing $`\mathfrak d`$. [Separate integrality of the two coefficients](integral-binary-coefficients-and-coplanar-axis-counts.md). [Rank-two projection parameters](rank-two-short-perpendicular-incidence.md).

Write a candidate full embedding as $`f=(C,Z)`$. On a specified target the exact criterion is an isometric representation
```math
                  Z:(P^\#,q_C)\longrightarrow (M_i,N_B).              \tag{SK1}
```
Indeed the integral adjoint condition $`Z^\dagger M_i\subset P`$ is equivalent to $`Z(P^\#)\subset M_i`$ by polar unimodularity of $`M_i`$. This already implies $`Z(P)\subset M_i`$ since $`P\subset P^\#`$. An actual lift therefore implies condition 2. A representation in (SK1) gives both an integral isometry on $`P`$ and an integral adjoint; their composition on $`P`$ is the identity. The image splits off. Witt cancellation identifies its rational complement with the norm space of the quaternion algebra. Locally the complementary lattice is polar-unimodular by cancellation of the two binary determinants. A primitive integral isotropic vector and a partner of pairing one split a hyperbolic plane, correcting the partner by its integral quadratic norm. Repeating splits the second plane, also above two. A local basis swap corrects the orientation if necessary. Thus the image is an actual marked lift at full level. [Full-level completion and multiplicities](endpoint-distribution-of-all-parallel-tangent-perpendiculars.md#an-exact-sum-over-binary-projection-maps).

It remains to show some $`M_i`$ represents every lattice passing condition 2. Rationally the totally definite binary space $`q_C`$ is a totally positive scalar times the norm of a CM quadratic field. That field embeds in the quaternion algebra by the quadratic embedding theorem: no ramified place of the algebra splits in the CM field. The scalar is a quaternion norm by the reduced-norm theorem. This gives a rational isometric embedding. At each finite place take an integral basis of $`P^\#`$, writing its quadratic form as $`A X^2+BXY+C_0Y^2`$. An integral embedding into the split determinant lattice is
```math
    (X,Y)\longmapsto
          \begin{pmatrix}X&Y\\-C_0Y&AX+BY\end{pmatrix}.
```
Local Witt extension moves this lattice embedding to the fixed rational embedding. A reflection in the rational complement can correct the determinant. At almost every place the rational embedding already maps into the original integral lattice, so keep it there. Gluing the resulting proper local quaternion lattices gives a member of the stated proper genus and proves sufficiency. [Voight, *Quaternion Algebras*, Proposition 14.6.7 and Main Theorem 14.7.4](https://doi.org/10.1007/978-3-030-56694-4_14).

Let $`r_i(C)`$ count the maps in (SK1) without quotienting them by target rotations. For the rank-two incoming count $`n_{2,i}(H)`$ modulo the pure translations of the target, one has
```math
              2n_{2,i}(H)=\sum_{[C]} r_i(C).                           \tag{SK2}
```
Sum over exactly the maps passing the tests above and the height cutoff, modulo pure source and target translations. At fixed cutoff the bounds on the two relative norms and their ideal divisors give finitely many such orbits by RT2. Each image plane has two future-preserving parametrizations modulo source pure translations, differing by binary reversal. Target pure translations act freely on distinct incoming planes. The stabilizer of a binary map under both translation actions is trivial: with $`ab\ne0`$ its two factors require both exponents' sum and difference to vanish. These are the two-to-one and stabilizer counts in ED3, and they apply unchanged to (SK1).

For each fixed $`C`$, the proper-genus mean of $`r_i(C)`$ is the same on every **marked** spinor component. To see this, fix an ordered rational basis of $`P^\#\otimes F`$. The isometric representations form one rational proper orthogonal orbit by Witt extension and a reflection in the complement. The finite tests $`Z(P^\#_v)\subset M_{i,v}`$ are compact lattice tests in these two vector variables, including when $`P^\#`$ has no global integral basis. Unfold the count twisted by a nontrivial marked component character. Its quadratic character field splits at the primary real place by the Salem sign. The pair stabilizer instead contains conjugations of a CM quadratic field, transported by a quaternion similitude. At a finite place split in this CM field and inert in the character field, the stabilizer contains an element of nontrivial character, obtained from a uniformizer in the split torus. Right translation by that element kills the inner stabilizer integral. This is precisely the two-vector orbit argument of SCV2 with a joint lattice test. Fourier inversion gives equality of the conditional means. The mean is strictly positive by (SK1) and local-global existence, so each component represents every admissible projection. This statement concerns existence somewhere on a component, not a uniform lower bound on the fraction of its records. [Pair stabilizers and the marked component characters](spinor-component-energy-of-the-quaternion-period.md#the-salem-sign-excludes-the-quadratic-stabilizer-fields).

## From a skew arc to a common-unit-tangent height

Put $`U=N(a),V=N(b),w=U-V`$ and
```math
 j=\det(1-C^\dagger C)=(1+w)^2-4U .
```
At the primary embedding let $`h=\cosh\Delta`$ and let $`\theta`$ be the angle between the transported tangent lines. Then $`|w_0|=h|\cos\theta|`$ and $`j_0=-(h^2-1)\sin^2\theta<0`$. At every compact embedding $`0<j_\sigma<1`$, since $`1-C^\dagger C`$ is positive definite there, $`C^\dagger C`$ is nonnegative, and $`C`$ is nonzero. Polarizing condition 2 gives $`(1-C^\dagger C)P^\#\subset P`$, hence
```math
                         (j)\subset\mathfrak d .                         \tag{SK3}
```
Locally the index ideal of $`P`$ inside $`P^\#`$ is the polar determinant ideal of $`P`$, namely $`\mathfrak d`$. Taking determinants of the displayed inclusion proves (SK3) without a freeness assumption over $`O_F`$.

Let $`\mathfrak r`$ be the product of primes of odd valuation of $`(\lambda-\lambda^{-1})^2`$. Each ramifies in $`E/F`$, so $`\mathfrak r\mid\mathfrak d`$. Thus $`k=-j`$ is integral, positive at the primary place, strictly between minus one and zero elsewhere, and $`\mathfrak r\mid(k)`$. These are sufficient for the exact common-unit-tangent genus mean at height $`1+2k_0`$ to be positive. Its two-vector component identity gives an actual such perpendicular on every marked component, at height
```math
                         1+2(h^2-1)\sin^2\theta .                       \tag{SK4}
```
In particular, if $`H_{\rm unit}`$ is the smallest realized common-unit height over the principal packet, every rank-two return satisfies $`(h^2-1)\sin^2\theta\ge(H_{\rm unit}-1)/2`$. A ramified dyadic prime excludes perpendicular transported tangents at every distance: $`w=0`$ would give $`j=1-4U\equiv1`$ there, contradicting (SK3). [Height congruence, norm ideal and first moment UT2](saturated-unit-orthogonal-perpendiculars.md#exact-integral-parametrization). [Realization on every component](spinor-component-energy-of-the-quaternion-period.md#finite-radius-counts-on-each-component).

The two integer parameters also give a quadratic integer $`z=(1+w+\sqrt j)/2`$, since its monic polynomial has trace $`1+w`$ and norm $`U`$ over $`F`$. The two values over the primary place are nonreal. At each compact place the two real roots lie in $`(0,1)`$: writing $`u=\sqrt{U_\sigma},v=\sqrt{V_\sigma}`$, one has $`u,v>0`$ and $`u+v<1`$, and the quadratic takes positive values $`U_\sigma,V_\sigma`$ at zero and one with its midpoint inside that interval. The field $`F(\sqrt j)`$ has only one complex place, so $`z`$ generates it over $`\mathbb Q`$: the complex embedding of $`\mathbb Q(z)`$ cannot extend to two different complex places over the same embedding. At that place $`h=|z|+|1-z|`$, since these two moduli are $`\sqrt{U_0},\sqrt{V_0}`$. This parametrizes the heights and angles; the two coefficients must still be relative norms and pass the finite quadratic-module test.

## A bound near the parallel and perpendicular angles

Let $`D=|\mathrm{disc}(F)|`$. Count principal ordered skew arcs with their usual reciprocal stabilizer weights, restricting $`h\le H`$, $`|w_0|\le X`$ and $`-j_0\le J`$ where $`1\le X\le H`$ and $`J\ge1`$. Write $`m_H`$ for the proper quaternion mass. At a fixed $`j`$, all possible $`w`$ lie in a single coset of $`2O_F`$. In fact $`(1+w)^2\equiv j\bmod4O_F`$. Locally two roots whose difference has valuation strictly below $`v(2)`$ have a sum with that same valuation, so their squares could not agree modulo $`4`$. Apply the interval Vandermonde bound IPR3 first to $`j\in\mathfrak d`$ and then to this coset of $`w`$. The compact interval widths are respectively one for $`j`$ and two for $`w`$. The number of $`(j,w)`$ is at most
```math
 d^2\left(1+\frac{8(d+1)J}{4^d N\mathfrak d}\right)
      \left(1+\frac{8(d+1)X}{4^d}\right).                              \tag{SK5}
```
For each pair, $`U=((1+w)^2-j)/4`$ and $`V=((1-w)^2-j)/4`$. Their norms are at most $`H^2`$ for each coefficient because the compact values lie in $`(0,1)`$. On the principal slice the coefficient ideals are integral. Their divisor bounds therefore leave at most $`H^\epsilon\exp(o_{B,\epsilon}(d))`$ binary-map orbits per parameter pair, after adjusting the arbitrary exponent. Here and below the original Salem number is bounded by $`B`$. Evaluation on the two integral elements $`1,\lambda`$, which form an $`F`$-basis as in RT3, determines the representation in (SK1). The quaternion Gram discriminant of this ordered pair is $`(\lambda-\lambda^{-1})^2j`$ and its absolute norm is at most $`J\exp(o_B(d))`$. Hence IG13 bounds the normalized skew count by (SK5) times
```math
 (8\pi^3)^d D^{-5/2+\epsilon}H^\epsilon J^{1/2+\epsilon}
                       \exp(o_{B,\epsilon}(d)).                         \tag{SK6}
```
Division by the binary stabilizer factor only lowers this bound. In particular at $`H\ge4^d`$, taking $`X=H,J=H^2`$ gives $`(\pi^3/2)^d D^{-5/2+\epsilon}H^{4+3\epsilon}\exp(o_{B,\epsilon}(d))`$, since $`N\mathfrak d\ge1`$. [Vandermonde count and its congruence version IPR3](integral-binary-coefficients-and-coplanar-axis-counts.md#how-many-signed-coplanar-heights-can-occur). [Rank-two Gram discriminant RT3](rank-two-short-perpendicular-incidence.md#one-quaternion-gram-matrix-per-binary-map). [Genus mean IG13](integral-gram-pairs-in-the-quaternion-genus.md#6-a-uniform-upper-bound-on-bounded-salem-families).

There is a discriminant-scale improvement at a right angle. In that case only $`w=0`$ occurs. The translated ideal-box bound GI1 gives at most $`C^d(1+H+H^2/\sqrt D)`$ possible $`j`$. For $`H\ge\sqrt D`$, (SK6) therefore bounds the normalized orthogonal count by $`C_{B,\epsilon}^d D^{-3+\epsilon}H^{3+3\epsilon}`$. Its $`d`$th root tends to zero for $`H\le D^{1-\eta}`$ for each fixed $`0<\eta<1`$ when $`D^{1/d}\to\infty`$, using monotonicity below $`\sqrt D`$. More generally at $`H=D`$ and $`|\sin\theta|\le D^{-\alpha}`$ for fixed $`1/6<\alpha<1/2`$, take $`J=D^{2-2\alpha}`$. GI1 bounds the two parameter counts by $`C^dJ/\sqrt D`$ and $`C^d\sqrt D`$. The normalized count is at most $`D^{1/2-3\alpha+O(\epsilon)+o(1)}`$, with vanishing degree-root on taking $`\epsilon`$ small enough. Generic angles and the collar-weighted absolute period remain uncontrolled at the scale required for a uniform gap. [Gaussian lattice count GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates).

## An explicit skew return in the icosian example

Use $`\phi=(1+\sqrt5)/2`$, $`t=\phi^2`$, $`y=\lambda-\lambda^{-1}`$ with $`y^2=\delta=t^2-4=3\phi-2`$, and take
```math
                 a=\phi^8,\qquad b=-a+\phi^2y .
```
The prime $`(\delta)`$ has norm eleven and $`\phi\equiv8\bmod(\delta)`$. The order $`O_F[\lambda]`$ is maximal since its relative discriminant is squarefree. Thus $`P^\#=y^{-1}P`$ and the only nontrivial local module is the one-dimensional residue space at this ramified prime. There $`C(z/y)=(az-b\bar z)/y`$ acts by $`a-b\equiv 2a\equiv-1\bmod y`$. It preserves the discriminant form. At the compact embedding $`|\sigma(a)|<0.022`$ and $`|\sigma(b)|<0.752`$, so the positivity test holds. At the primary place $`N(a+b)=-\phi^4\delta<0`$, hence $`q_C(1)>0`$. The Gram determinant of $`q_C`$ has positive sign since $`j_0<0`$ and the source binary polar determinant there is negative. Also $`a-b=2\phi^8-\phi^2y>0`$ at the chosen primary embedding, giving the future-sheet sign. Exact arithmetic gives
```math
   w=9\phi+5,\qquad j=-3759\phi-2323,\qquad
   h=\sqrt{987\phi+610}+\sqrt{978\phi+605}.
```
Here $`93<h<94`$ and $`0<|w_0|/h<1`$, so the realized return is neither parallel nor orthogonal. The icosian proper genus has one record, making this a self-return. The companion unit-marked height $`7518\phi+4647`$ has effective ideal $`(k(k+1))/(\delta)`$. Its prime factors have norms $`5,49,29,139`$, all to exponent one. The exact icosian formula therefore gives **151,200,000 distinct feet** at that height. [Icosian model and arithmetic shell formula](saturated-unit-orthogonal-perpendiculars.md#a-first-shell-in-the-icosian-example).

The [PARI/GP verifier](verify_unit_marked_shells.gp) computes the residual Gram form on the full polar dual and factors the effective ideal for the companion height.
