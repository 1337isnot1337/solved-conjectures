# Reversible perpendiculars in binary classes of small effective norm

Use the even-degree Salem model with the quaternion algebra split at every finite place. Bound the Salem measure by $`B`$, let $`d=[F:\mathbb Q]`$, $`D=|\mathop{\mathrm{disc}}F|`$, and use the original disjoint-tube convention and quaternion probabilities $`\pi_i`$. For a binary class $`a`$ let $`\bar A_a=\sum_i\pi_i A_5(s_{a,i})`$. Write $`m(a)`$ for the first effective ideal norm of its first-frequency-subgroup coset, as in VP5. For every class with finite $`m(a)`$ one has
```math
 \Pr_i(s_{a,i}\ge r)\le
 \min\!\left(1,\frac{C_B^dD^2 m(a)^2}{\sinh^3r}\right)\quad(r\ge2),
 \qquad \bar A_a\le C_B^dD^{4/3}m(a)^{4/3}.                         \tag{BSP1}
```
The quaternion classes may receive different radii, and inverse binary classes may receive different assignments consistent with the geometric marking. In particular, if $`d\to\infty`$ and $`D^{1/d}\to\infty`$, the full weighted **quaternion genus-mean** synthesis satisfies
```math
               hL\|TJ D_A^{1/2}\|^2\le D^{-1/4+o_B(1)} .             \tag{BSP2}
```
The same discriminant exponent holds after applying the inverse square root of the scalar Rallis operator on the output. The proof also bounds the weighted unrestricted pure-row Gram by $`D^{-7/16+o_B(1)}`$. [Volume packing and arithmetic frequency cutoff VP1–VP6](volume-packing-and-the-weighted-genus-mean.md). [Principal-class packing PK1](sphere-packing-for-selected-principal-records.md).

## A rational direction with controlled integral content

Write $`I\bar I=O_E`$ for the norm-one fractional ideal in the class $`a`$, and $`y=\lambda-\lambda^{-1}`$. At the first effective index let $`J`$ be the integral denominator ideal of the finite shell, $`\mathfrak t`$ the cusp ideal and $`\eta=N_{E/F}(x_\eta)`$ the totally positive rational norm index. The integral $`E`$-ideal $`\mathfrak l`$ in the orbital formula satisfies
```math
 \mathfrak l=J\mathfrak t O_E(x_\eta)I^{-1},\qquad
 N_{E/\mathbb Q}\mathfrak l=m(a),\qquad
 N_{E/F}(\mathfrak l)=N_{E/F}(J)\,\mathfrak t^2(\eta).
```
If the row contains a different label in the coset, multiply $`\mathfrak t`$ by $`\mathfrak t_0`$ and $`x_\eta`$ by $`x_0`$ with $`\mathfrak t_0^2(Nx_0)=O_F`$ as in FSH4. This translates the ideal by the desired subgroup element with the same $`J,\mathfrak l`$. A rational norm-one factor can be absorbed into $`x_\eta`$ to obtain the chosen representative $`I`$. The incidence proof only uses this ideal identity. [Ideal rows and shell denominators (4)–(9)](sharp-period-scale-from-the-dyadic-weil-action.md). [The first-frequency subgroup FSH4](two-torsion-in-the-first-cusp-frequency.md).

Put $`v=yx_\eta`$, $`s=N_{E/F}v`$, $`\mathfrak b=(I/v)\cap F`$, and $`\mathfrak p=(s)\mathfrak b^2`$. Here $`s_0<0`$ and $`s_\sigma>0`$ at the other embeddings. The line $`Fv`$ meets $`I`$ in $`\mathfrak b v`$, so $`\mathfrak p`$ is integral. Since $`y`$ and $`\mathfrak l`$ are integral, $`\mathfrak b\supseteq \mathfrak t(J\cap F)`$. Consequently
```math
 N_F\mathfrak p\ \le
 \ |N_{F/\mathbb Q}(y^2)|\ m(a)\,
        \frac{N_F(J\cap F)^2}{N_{E/\mathbb Q}J}\ \le\ C_B^d m(a).   \tag{BSP3}
```
The last quotient equals one for extended base ideals. The shell choices use extended ideals except at split dyadic primes, where the two exponents can differ by one; there the quotient is at most the residue size each. Their product is at most $`2^d`$. At the compact embeddings $`|y_\sigma|\le2`$, and the primary value is bounded by $`B`$. Neither estimate uses the norm of a smallest representative of the base cusp class.

## A symmetric family on the same binary class

Fix this rational direction in the chosen ideal throughout. The argument in this section applies to any nonzero $`v`$ with the indicated signs. In $`\Lambda=I\perp M_i`$ use the integral full polar form $`B_Q`$. For $`u\in\mathfrak b^2`$ put
```math
               w=1-2su,\qquad c=u(1-su)=(1-w^2)/(4s).
```
Impose $`w_0>1`$ and $`|w_\sigma|<1`$ at the compact places, so $`c`$ is totally positive and belongs to $`\mathfrak b^2`$. To each $`b\in\mathfrak b M_i`$ of exact norm $`c`$ associate the isometry on the rational binary plane fixing $`v^\perp\cap E`$ and taking $`v`$ to $`v'=wv+2s b`$. Indeed $`Q(v')=w^2s+4s^2c=s`$. Explicitly
```math
 e(\alpha)=\alpha-uB_Q(v,\alpha)v+B_Q(v,\alpha)b,\qquad
 e^*(x,z)=x-uB_Q(v,x)v+B_Q(b,z)v .
```
Both maps preserve the indicated lattices: $`\mathfrak b v\subseteq I`$, $`B_Q(v,I)\subseteq\mathfrak b^{-1}`$, $`B_Q(\mathfrak b M_i,M_i)\subseteq\mathfrak b`$. Now $`e^*e=1`$ gives the integral orthogonal splitting $`\Lambda=e(I)\perp M'`$. Its quaternion complement has the same rational space by Witt cancellation. At every finite place $`M'`$ is unimodular for the polar form, by the two decompositions of $`\Lambda`$. It is split rationally, so one splits off two integral hyperbolic planes, including at dyadic places, by successive primitive isotropic vectors paired to units. The proper determinant can be corrected by a basis swap. The rational marking can be chosen proper by a reflection in the complement, and the primary binary isometry preserves time since $`w_0>1`$. This realizes another record of the same binary class $`a`$ in the stated full-level marking. [Integral complements and source marking LR2](realized-rank-one-perpendiculars.md).

Fix the future foot on the line of $`v`$ and the oriented unit tangent in $`v^\perp\cap E`$. Both corresponding tangents are equal. The new foot is on the line of $`v'`$, and its radial height is $`w_0`$. The new plane determines its foot, then $`w`$ and $`b`$, so distinct $`(u,b)`$ give distinct lifts at the fixed target foot. Reversing the incidence uses the same $`u,w,c,\mathfrak b`$ and the quaternion vector
```math
       b'=\frac{v-wv'}{2s}=2c v-wb,\qquad Q(b')=c .
```
It lies in $`\mathfrak b\Lambda`$, is orthogonal to $`e(E)`$, and hence belongs to $`\mathfrak b M'`$. It recovers $`v`$ from $`v'`$. The common tangent fixes the same orientation of the binary plane on both ends.

Count oriented labels at fixed $`a`$. Pure translations move the chosen foot along its axis, so the based lift count modulo them at norm $`c`$ is the number of actual $`b`$. The remaining finite rotation group at a record has order $`w_i`$ and permutes these vectors. On dividing by rotations, each edge orbit has weight the reciprocal of its stabilizer by orbit-stabilizer. The reversal just constructed interchanges its endpoints with the same weight. In particular for every set of selected records in the slice the mean number of incoming selected lifts equals the mean number based at the selected targets, with weights $`\pi_i=1/(m_H w_i)`$. This uses orientation throughout; coincident underlying axes have the same chosen radius. [Oriented records and stabilizers JP2–JP4](joint-binary-quaternion-packet.md).

## The determinant ideal in the quaternion count

For a fixed right order $`R`$, the exact formula BM3 and centered bound BM4 for $`r_i(c;\mathfrak b)=\#\{b\in\mathfrak b M_i: N_Bb=c\}`$ hold with ideal $`\mathfrak n=(c)\mathfrak b^{-2}`$:
```math
 \mathbb E_R r_i=\frac{\sigma_1(\mathfrak n)}{M},\qquad
 \frac{\mathrm{Var}_R(r_i)}{(\mathbb E_Rr_i)^2}
       \le M |R^1|\,\frac{\tau_F(\mathfrak n)^2}{N_F\mathfrak n},
 \quad M=\frac{D^{3/2}\zeta_F(2)}{(4\pi^2)^d}.                      \tag{BSP4}
```
Choose a rational quaternion of norm $`c`$ by the reduced norm theorem and use it for the rational conjugation in BM3. Replace the finite determinant shell by the elements $`z\in\mathfrak b\widehat R`$ of exact norm $`c`$. At each finite place division by a central generator $`b_v`$ of $`\mathfrak b_v`$ gives the integral determinant shell of determinant $`c/b_v^2`$. Its cosets are the sublattices of index $`N(\mathfrak n_v)`$. Central division leaves the conjugated stabilizer and homothety class of the shifted tree vertex unchanged. Thus the orbit count and the local tree norm in BM3–BM4 yield BSP4 without requiring a principal ideal $`\mathfrak b`$. The right-order mixture preserves the common mean. [Exact Brandt correspondence and local norm BM2–BM5](brandt-mixing-for-realized-rank-one-returns.md).

Fix the field and class when taking the height limit. Impose $`H/2\le w_0\le H`$ and $`|w_\sigma|\le1/2`$ at the other embeddings. For the embedding lattice of $`\mathfrak b^2`$, the product of the $`u`$-box half-widths divided by $`N_F(\mathfrak b^2)`$ is $`H/(2\cdot4^d N_F\mathfrak p)`$. Thus the translated-box estimate gives at least $`C^{-d} H/(\sqrt D\,N_F\mathfrak p)`$ indices once $`H`$ is large enough. Throughout this box $`N_F\mathfrak n\ge C^{-d} H^2/(N_F\mathfrak p)`$ because $`c=(1-w^2)/(4s)`$. With the field fixed, $`\tau_F(\mathfrak n)\ll_{F,\epsilon}(N_F\mathfrak n)^\epsilon`$ and the finitely many atoms of the right-order spaces have positive minimum probability. Thus BSP4 gives $`r_i(c;\mathfrak b)\ge(\mathbb E_Rr_i)/2`$ on every atom eventually, uniformly over this box. The sum of the representation counts at each record is therefore at least
```math
                    C^{-d}\frac{H^3}{D^2(N_F\mathfrak p)^2}.         \tag{BSP5}
```
The threshold in $`H`$ may depend on the field and the direction. [Translated-box estimate LR3](realized-rank-one-perpendiculars.md#a-uniform-lower-estimate-in-a-translated-box).

Every incoming plane has the same spacelike unit tangent at the two feet. Its new foot lies in the perpendicular hyperbolic four-space at radius $`\mathop{\mathrm{arcosh}}w_0`$ about the target foot. The shell has radial thickness below one for large $`H`$. For incoming records of radius at least $`r\ge2`$, distinct lifts have feet separated by at least $`2r`$. The hyperbolic cosine law gives angular separation at least $`c_0\sinh r/H`$ in the spherical chord metric. Packing caps on the unit three-sphere bounds the number of selected lifts at every target by $`C(1+H^3/\sinh^3r)`$. Reversing incidences and using BSP5 gives
```math
 \Pr_i(s_{a,i}\ge r)\,C^{-d}\frac{H^3}{D^2(N_F\mathfrak p)^2}
                       \le C(1+H^3/\sinh^3r).
```
Let $`H\to\infty`$ with the field, class and radius fixed. Combine with the trivial probability bound, integrate $`\Pr(\sinh s_{a,i}>t)`$ against $`2t\,dt`$, and use $`A_5(s)\le\pi^2\sinh^2s`$ and BSP3. This proves BSP1. [Spherical cap packing and moment integral PK1](sphere-packing-for-selected-principal-records.md#packing-selected-endpoints-in-one-hyperbolic-four-space).

## A parallel-tangent self-return on every record

For every quaternion atom $`i`$ in a binary class with finite $`m(a)`$ there is a parallel-tangent common perpendicular between distinct lifts of its own marked axis, of height at most
```math
 C_B^d\left(\frac{D^2m(a)^2}{\pi_i}\right)^{2/3}
                  \le C_B^dD^{10/3}m(a)^{4/3}.                       \tag{BSP6}
```
To see the first bound select only incoming lifts labeled $`(a,i)`$ in the reversible count. If every two of their feet at each target were separated by at least $`2r`$, the same cap packing and fieldwise height limit would imply $`\pi_i\sinh^3r\le C_B^dD^2m(a)^2`$. Choose $`\sinh^3r`$ larger by a factor of two. A closer pair of distinct lifts of this very label therefore exists. Both feet are orthogonal to the same fixed spacelike tangent. The geodesic segment between them is a common perpendicular, and their positively oriented tangents agree by parallel transport; its height is at most $`\cosh(2r)=1+2\sinh^2r`$.

For the second bound, the full proper quaternion genus has $`m_H\le C^d D^3`$ by the finite-split mass formula. We also have $`w_i\le C^d`$ uniformly. At each real embedding realize its integral rotations as orthogonal four-by-four matrices in an orthonormal frame. The tuples of matrices have Frobenius norm $`2\sqrt d`$ in dimension $`16d`$. For distinct group elements $`g,h`$, the integral trace of $`g^{-1}h`$ is strictly below four at each real embedding: equality in one would make it the identity at that embedding and thus rationally. The nonzero totally positive algebraic integer $`4-\mathop{\mathrm{tr}}(g^{-1}h)`$ therefore has absolute trace at least $`d`$. Distinct tuples are separated by at least $`\sqrt{2d}`$ in Frobenius norm. Euclidean ball packing gives $`w_i\le(1+2\sqrt2)^{16d}`$. Substitution of $`\pi_i=1/(m_Hw_i)`$ proves the asserted uniform bound. [Quaternion mass PN7](direct-probability-norm-budget.md#3-multiplication-of-the-proved-constants).


## Weighting the unrestricted genus-mean operator

In the normalization $`A=hLT^*T`$, write $`P_{\rm all}`$ for the unrestricted pure-row approximation. Its error satisfies $`\|A-P_{\rm all}\|\le D^{-5/2+o_B(1)}`$. On labels of effective norm at least $`V`$, the compression of $`P_{\rm all}`$ has norm at most $`D^{-2+o_B(1)}V^{-1}`$ uniformly for $`1\le V\le D`$. Indeed the rows of index $`<V`$ vanish, and summing the high rows gives $`D^{-2+o_{B,\epsilon}(1)}V^{-1+\epsilon}`$ for every fixed $`\epsilon>0`$. Taking the degree limit and then $`\epsilon\downarrow0`$ gives the uniform exponent. For $`V=1`$ use the full pure-row bound. [Pure-row norm, ideal cutoff and global approximation](sharp-period-scale-from-the-dyadic-weil-action.md).

The weighted joint-input squared norm of the genus-mean synthesis uses the diagonal binary weight $`\bar D=J D_AJ^*=\mathop{\mathrm{diag}}(\bar A_a)`$. Split into dyadic intervals $`V\le m(a)<2V`$ up to $`U=D^{11/16}`$, then take all remaining labels together, including $`m(a)=\infty`$. On one interval the weighted pure squared norm is at most
```math
 D^{-2+o_B(1)} V^{-1}
          \min\!\left(D^{9/4},D^{4/3}V^{4/3}\right).
```
Here VP1 bounds the first weight and BSP1 the second. Above $`U`$ use the first bound and the pure compression at $`U`$. The powers match at $`V=D^{11/16}`$, giving $`D^{-7/16+o_B(1)}`$ on every part. Output covariances add on disjoint input sets, and summing over $`O(\log D)`$ pieces does not change the exponent. The cost to replace the weighted pure Gram by the actual weighted mean is at most
```math
 \|\bar D\|\,\|A-P_{\rm all}\|\le D^{9/4-5/2+o_B(1)}.
```
This proves BSP2. The inverse square root of the scalar Rallis operator multiplies squared norms on its positive period range by at most $`4^d\exp(o_B(d))=D^{o_B(1)}`$. The same discriminant exponent follows for the inverse-weighted genus mean. A weighted joint contribution of size $`c^d`$ at fixed $`c>0`$ would therefore have to come from the quaternion-centered synthesis at that scale. [Scalar support and inverse weighting RF2](the-flat-binary-frame-at-all-ramified-dyadic-places.md).
