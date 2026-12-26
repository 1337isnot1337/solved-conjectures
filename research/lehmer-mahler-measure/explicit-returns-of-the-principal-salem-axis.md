# Explicit returns of the principal Salem axis

For a Salem number $`\lambda`$ put $`E=\mathbb Q(\lambda)`$, $`F=\mathbb Q(\lambda+\lambda^{-1})`$ and $`d=[F:\mathbb Q]`$. Let $`m`$ be any positive integer such that $`\lambda^{2m}=1`$ modulo $`2O_E`$. In the marked quaternion model the principal axis has a distinct lift at distance **exactly** $`2m\log\lambda`$. Consequently every common radius $`s`$ of disjoint open tubes about all the packet lifts satisfies
```math
 s\le m\log\lambda.                                                   \tag{ER1}
```
The primary hyperbolic space has dimension five. The trace degree varies. The marking is the full finite stabilizer of the lattice, with the original coefficient local system. [Marked quotient](quaternion-auxiliary-rallis-interface.md). [Principal axis and joint packet](joint-binary-quaternion-packet.md).

## The integral isometry

The half trace $`a=(\lambda^m+\lambda^{-m})/2`$ is integral precisely under the stated congruence, since $`\lambda`$ is a unit and the residue ring has characteristic two. As $`a\in F`$ this gives $`a\in O_F`$. Put $`y=\lambda^m-a\in O_E`$. Relative conjugation satisfies $`\bar y=-y`$ and $`N(y)=1-a^2`$. In the lattice $`M=O_E\perp O_B`$ use the vectors
```math
 v=(y,a1_B),\qquad w=(0,1_B),\qquad Q(v)=Q(w)=1.
```
For any integral norm-one vector $`z`$, reflection acts by $`r_z(x)=x-B_Q(x,z)z`$ with $`B_Q`$ the full polar form. The polar form is integral on the entire lattice since the maximal order has integral reduced norm. Each reflection is an involution preserving the lattice. At the primary place both reflections are in spacelike vectors and preserve the chosen sheet. Their product $`g=r_vr_w`$ has determinant one and belongs to the principal component's arithmetic group. The construction uses the rational unit of the marked maximal order.

Write $`u=m\log\lambda`$. At the primary place $`a=\cosh u`$ and $`y=\sinh(u)e`$, where $`e`$ has norm minus one. Choose the sheet containing $`e`$, or reverse both timelike endpoints. With the half-polar inner product, $`g`$ fixes the unit spacelike vector $`b=1_E`$ and sends
```math
 e\longmapsto e'=\cosh(2u)e+\sinh(2u)w .
```
Thus the two axes have parametrizations $`\cosh(t)e+\sinh(t)b`$ and $`\cosh(t')e'+\sinh(t')b`$. The hyperbolic cosine of their point-to-point distance is
```math
 \cosh(t-t')+(\cosh(2u)-1)\cosh t\cosh t'\ge\cosh(2u).
```
Equality is attained at $`t=t'=0`$. This proves ER1 for two distinct lifts of the very same principal axis. The norm-one primitive generator may differ from $`\lambda`$. The return distance above uses the displayed $`\lambda`$.

## A two-sided constraint on a bounded Salem family

Take $`d=2^j`$ and the Salem generator $`\lambda_d`$ from the Eisenstein family in GU. With $`t=\lambda_d+\lambda_d^{-1}`$ its defining equation says $`(\lambda_d^d+\lambda_d^{-d})/2=U_{d-1}(t/2)\in O_F`$. Moreover $`m=d`$ is the least exponent of ER1 for this presentation. Indeed $`\lambda_d-1`$ is a uniformizer of the unique dyadic completion of $`E`$ by the Eisenstein polynomial in DF, and $`v_E(2)=2d`$. In $`O_E/2O_E`$,
```math
 \lambda_d^{2^i}-1=(\lambda_d-1)^{2^i}.
```
The order of $`\lambda_d`$ modulo two therefore equals $`2d`$. [Salem family and limit](global-upper-bound-for-the-genus-multiplication-norm.md#5-toric-spectrum-and-an-explicit-family). [Shifted Eisenstein polynomial](dyadic-conductor-and-smaller-orthogonal-frame.md#3-realization-and-cost).

Let $`s_*`$ be the supremum of common disjoint tube radii for the entire packet. Monotonicity and continuity of the physical energy factor $`A_5`$ allow its evaluation at this supremum. AX supplies a lower bound and ER1 an upper bound. Since $`\lambda_d\to1+\sqrt2`$ and $`A_5(s)\sim(\pi^2/4)e^{2s}`$ as $`s\to\infty`$, we obtain
```math
 \sqrt5\le \liminf_d A_5(s_*)^{1/d}
 \le \limsup_d A_5(s_*)^{1/d}\le(1+\sqrt2)^2=3+2\sqrt2.              \tag{ER2}
```
Here the upper asymptotic for $`A_5`$ uses $`A_5(s)=2\pi^2(\sinh^2(s)/2-\log\cosh(s))`$. [Physical factor and integral lower collar](integral-norm-plane-projections-and-explicit-collars.md).

On this same family MC2 gives full normalized covariance at most $`6000^{-d}`$. To bring the exponential coefficient $`3/(16\pi^3)`$ of the DF4 cost bound down to that covariance ceiling by varying its common disjoint radius alone would require a tube-factor base at least $`6000\cdot3/(16\pi^3)>36`$. ER2 caps that base below $`5.83`$, even if one knows the optimal disjoint radius. This compares the specified cost estimate with the actual available covariance. The family has limiting measure $`1+\sqrt2`$. Fields permitting a much longer congruence return, or estimates with different weights on different axes, require their own analysis. [Frame and cost](dyadic-conductor-and-smaller-orthogonal-frame.md). [Full covariance ceiling](discriminant-decay-of-the-full-multiplication-packet.md).

Taking the full upper unipotent gives the fixed-radius coefficient $`c=3/(64\pi^3)`$ for the DF source with $`S=o(d)`$. Against the known covariance ceiling the required tube-factor base is $`6000c\simeq9.071`$. ER2 still leaves a factor of base at least $`6000c/(3+2\sqrt2)>1.55`$ between this sufficient comparison and the available covariance. [Current compact estimate SC4–SC5](split-quaternion-comparison-with-the-binary-compact-gram.md#2-averaging-the-entire-upper-unipotent).

## Testing unequal radii on the joint packet

Let $`j=(a,i)`$ run through the joint binary and quaternion records with probability weights $`\nu_j=1/(h m_H w_i)`$. Choose radii $`s_j\ge0`$ whose open tubes about all distinct lifts are disjoint, using one radius for coincident axes. A record of radius zero contributes nothing. Let $`D_A`$ act diagonally on the joint coefficient space by $`A_j=A_5(s_j)`$. Keep the original physical-to-probability transport of the scalar Rallis operator $`\mathcal R`$, and put
```math
 C=\frac{\kappa_6\sigma^2 r_{\max}V_{\rm tgt}}{m_HV_{\rm src}} .
```
The variable-radius form of AX7 is
```math
 hL\,\mathcal T D_A\mathcal T^*\preceq C\mathcal R.                  \tag{ER3}
```
For a unit vector $`u`$ in the weighted coefficient space, take the period functional of the coefficients $`D_A^{1/2}u`$. Weighted Cauchy followed by the tube integral on each record gives for every geometric input $`b`$
```math
 |P_{D_A^{1/2}u}(b)|^2
 \le\frac1{hm_H}\sum_{a,i}\frac{A_j|P_j(b)|^2}{w_i}
 \le\frac{2r(b)L V_{\rm tgt}N(b)}{hm_H}.
```
The unitary character phases in the original period disappear from this inequality. Disjointness at the chosen radii retains the same rotation weights and at most twofold reversal multiplicity. For a nonzero product $`z=\mathcal T D_A^{1/2}u`$, the exact minimum under the period-two constraint is $`N_{\min}=2\kappa_6\sigma^2/(L^2V_{\rm src}\langle\mathcal R^\dagger z,z\rangle)`$. Thus $`hL\langle\mathcal R^\dagger z,z\rangle\le C`$. For zero products it holds as well. Since $`z`$ lies in the positive range of $`\mathcal R`$, the square-root factorization of AX7 proves ER3. Linearity in $`D_A`$ extends ER3 to convex averages of admissible diagonal weights. [Joint period functionals and weights](all-binary-genus-covariance.md#7-compatibility-with-the-unchanged-joint-tube-functional). [Exact inverse and common-radius derivation](integral-norm-plane-projections-and-explicit-collars.md#5-the-part-of-the-packet-in-a-small-rallis-eigenspace).

There is a concrete restriction on which classes can improve the **ordinary weighted covariance** comparison. On the even-degree DF source with $`S=o(d)`$, let $`D_{\rm small}`$ retain just the diagonal entries of $`D_A`$ at most $`a^d`$, with $`a>0`$ fixed. MC2 gives
```math
 0\preceq hL\mathcal T D_{\rm small}\mathcal T^*
 \preceq a^d hL\mathcal T\mathcal T^*,\qquad
 hL\|\mathcal T D_{\rm small}\mathcal T^*\|\le(a/6000)^d.             \tag{ER4}
```
At the comparison scale $`c^d`$ above, removing these records changes every ordered covariance eigenvalue by $`o(c^d)`$ whenever $`a<6000c`$. This follows by the variational characterization of the eigenvalues. In particular the principal record on the explicit family can be discarded at that scale, even for unequal or averaged disjoint radii, since ER1 bounds its own radius in every such system. The remaining ordinary covariance would have to come from records with larger tube factors and enough synthesis mass on those same records. ER4 does not control an inverse-Rallis-weighted error. [Full packet bound MC2](discriminant-decay-of-the-full-multiplication-packet.md).

## An arithmetic upper radius for any individual record

Write the lattice at a record in its rational coordinates as $`I\perp J`$. Here $`I`$ is the fractional binary $`O_E`$-ideal specified by the norm-one class, and $`J`$ is the quaternion class lattice. Both are locally isometric to the original integral lattices. Suppose their norm forms represent the same nonzero totally positive $`\nu\in O_F`$, via $`x\in I`$ and $`b\in J`$. For every positive $`m`$ with
```math
 \lambda^{2m}\equiv1\pmod{2\nu O_E},
```
this record has a distinct self-translate at distance exactly $`2m\log\lambda`$. In particular, a radius assigned to this record in **any** simultaneous disjoint system satisfies
```math
 s_{I,J}\le m\log\lambda .                                            \tag{ER5}
```

Use $`a,y`$ as in the principal calculation. Since $`\lambda`$ is a unit, the congruence gives $`y\in\nu O_E`$. Thus $`a=\lambda^m-y\in O_F`$ and $`a^2\equiv1\pmod{\nu O_F}`$ by $`1-a^2=N(y)`$. Put $`v=(yx,ab)`$ and $`w=(0,b)`$. Both have norm $`\nu`$, with $`B_Q(v,w)=2a\nu`$ and $`v\equiv aw\pmod{\nu(I\perp J)}`$. Although division by a nonunit appears in the individual reflections, their product is integral. In fact, writing $`B_z=B_Q(\,\cdot\,,z)`$,
```math
 r_vr_w=1+\nu^{-1}
   \bigl(-w\otimes B_w-v\otimes B_v+2a v\otimes B_w\bigr).
```
The expression in parentheses sends the lattice into $`\nu(I\perp J)`$ by the two congruences and the integrality of its polar form. At each finite place the product has determinant one and hence preserves the lattice bijectively. At the primary place use $`x/\sqrt{\nu_0}`$, $`yx/(\sinh(m\log\lambda)\sqrt{\nu_0})`$ and $`b/\sqrt{\nu_0}`$ for the spacelike, timelike and quaternion directions, respectively, where $`\nu_0`$ denotes the primary value. The first two are orthogonal since $`\bar y=-y`$. Dividing both reflection vectors by $`\sqrt{\nu_0}`$ recovers the same boost and common perpendicular as in ER1. The product belongs to the actual marked stabilizer in this component.

Every record admits a pair for this test. Choose a positive integer $`c_1`$ large enough in divisibility that $`c_1\,1_E\in I`$ and $`c_1\,1_B\in J`$ by commensurability of the lattices. Their common norm is $`\nu=c_1^2`$, and the image of $`\lambda`$ in the unit group of the finite quotient $`O_E/(2\nu)`$ has finite order. One may minimize the bound over better common representations. In particular, all records representing a common totally positive unit satisfy the same return bound as the principal record. On the explicit Eisenstein family ER4 can therefore discard **all** those records at once at the stated comparison scale. The [common-norm count and covariance comparison](covariance-outside-the-unit-return-sector.md#common-represented-norms-up-to-a-growing-cutoff) bounds the probability of an early ER5 return and shows where the leading ordinary covariance is carried as the root discriminant grows. Other geometric returns still require control.

## Written-proof review

Independent readers checked ER1–ER2 at SHA-256 a71376ef9e6c518d09bbded2664aedc9b3944e34751b13df6526ca882660c475, including the marked group, the least congruence exponent on the explicit family and the exact distance. An independent reader checked the revised cost and the full variable-radius argument ER3–ER4 at SHA-256 5c35c1efea2209f4f38d34119755740e542212b4639f452fab218f4fbfd78898.

A reader checked ER5 at SHA-256 6b0ec1622097ef3719853b9925b720dc38a9a821512675f26bb0d8a8890d91a0, including integrality of the reflection product, the actual class stabilizer, and the joint truncation for records representing a common unit.
