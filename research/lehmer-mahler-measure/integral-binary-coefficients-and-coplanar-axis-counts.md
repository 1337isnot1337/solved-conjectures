# Integral binary coefficients and the count of coplanar Salem axes

Let two marked binary planes in the same full-level Salem lattice be identified with the norm plane of $`E/F`$. The binary orthogonal projection from one to the other has the form $`C(x)=a x+b\bar x`$. For every pair of binary ideal classes in the model with polar-unimodular integral quaternion complement, the two summands are separately integral. In particular
```math
 U=N_{E/F}(a),\qquad V=N_{E/F}(b)\quad\text{belong to }O_F.             \tag{IPR1}
```
This removes the relative different from the coefficient bounds for actual lifted planes. It also gives unconditional disjointness of distinct lifts and an exponential saving in the upper count of coplanar perpendiculars. [Full lattice and projector hypotheses](integral-norm-plane-projections-and-explicit-collars.md#1-integral-maps-between-the-two-planes).

## A local calculation on the quaternion complement

Write $`p,p'`$ for the two integral self-adjoint binary projectors, $`M=(1-p)\Lambda`$ for the target quaternion lattice, and $`J`$ for its full polar matrix over a finite local ring of integers $`O`$. The quadratic form $`Q`$ is integral and $`J`$ is unimodular, including above two. The endomorphism $`K=(1-p)p'|_M`$ is integral, self-adjoint and has rank at most two. Moreover
```math
                   B(x,Kx)=B(p'x,p'x)=2Q(p'x)\in 2O .
```
Choose a column basis $`S`$ for the saturation in $`M`$ of the image of $`K`$. Then $`S^t J`$ is surjective onto $`O^r`$ for $`r=\mathop{\mathrm{rank}}K`$, since a primitive submodule over a discrete valuation ring is a direct summand. Self-adjointness gives $`\ker K=\ker(S^t J)`$. Thus $`K=S H S^t J`$ with $`H`$ integral symmetric. The preceding identity and surjectivity make its diagonal even. The Gram matrix $`G=S^t J S`$ also has even diagonal. The characteristic polynomial on the image span is that of $`HG`$.

For rank two, write the off-diagonal entries of $`H,G`$ as $`b_0,f_0`$. Direct expansion gives
```math
 \frac{\mathop{\mathrm{tr}}(HG)}2\equiv b_0 f_0\pmod{2O},\qquad
 \det(HG)\equiv b_0^2 f_0^2\pmod{4O}.
```
Consequently the trace is in $`2O`$ and the discriminant of the quadratic characteristic polynomial is in $`16O`$. For rank one, pad by a zero eigenvalue. Both scalar matrices $`H,G`$ have entries in $`2O`$, so the nonzero-slot trace lies in $`4O`$ and the same discriminant assertion holds. Rank zero gives both congruences directly.

The two-slot polynomial is that of $`1-C^\dagger C`$ on the source plane. Indeed, for its projection $`Z`$ to the target quaternion space, the two products are $`K=ZZ^\dagger`$ and $`Z^\dagger Z=1-C^\dagger C`$. The identity for characteristic polynomials of rectangular products gives the statement with multiplicities. The two roots of the polynomial of $`C^\dagger C`$ have sum $`2(U+V)`$ and squared difference $`16UV`$. Its discriminant is unchanged on subtracting from the identity. Thus $`U+V`$ and $`UV`$ are integral at every finite place. Both $`U,V`$ lie in $`F`$ and solve the resulting monic quadratic, which proves (IPR1). [Binary compression polynomial AX3](integral-norm-plane-projections-and-explicit-collars.md#1-integral-maps-between-the-two-planes).

For the claim on maps, normalize the two local binary ideals to $`O_{E,v}`$ by their norm-one generators. The norms of the transformed coefficients remain $`U,V`$. At a nonsplit place, integrality of a field norm forces integrality of the element by its valuation. At a split place the two integral idempotents isolate the coefficients of the linear map in the two coordinates. Undoing the normalizations gives $`aI_{\rm src}\subset I_{\rm tgt}`$ and $`b\overline{I_{\rm src}}\subset I_{\rm tgt}`$. In particular $`a,b\in O_E`$ on the principal binary slice.

## Distances at every degree

Distinct planes have $`UV\ne0`$ by AX3 and positivity of the quaternion complement. At all compact embeddings, $`\sqrt{U_\sigma}+\sqrt{V_\sigma}\le1`$, so $`U_\sigma V_\sigma\le1/16`$. At the primary place, write $`\alpha,\gamma`$ for the two eigenvalues of $`C^\dagger C`$. The integral norm of $`UV`$ gives
```math
                        \alpha-\gamma\ge 4^d,\qquad d=[F:\mathbb Q].
                              \tag{IPR2}
```
At an intersection $`\alpha=1`$ and $`0\le\gamma\le1`$, contradicting (IPR2). Asymptotic axes would give a rational null line in a binary field norm plane. Thus all distinct lifts are ultraparallel at every relative discriminant. For separation $`\Delta`$ and transported tangent angle $`\theta`$ one has $`\cosh^2\Delta\ge4^d+\cos^2\theta`$. The stronger polynomial bounds of AX1 and RV3 now also hold with no bounded-measure condition: use the same polynomials there with integral $`U,V`$. In the $`\gamma=1`$ case the element $`(1+U-V)/2`$ is integral since its square equals $`U`$. In particular $`\cosh\Delta\ge16^{1/5}5^{(d-1)/2}`$, and along growing degrees the lower limit of its $`d`$th root is at least $`t_{\mathbb Z}([0,1])^{-1}`$. These are lower bounds on the actual separations. [AX1 polynomial estimates](integral-norm-plane-projections-and-explicit-collars.md#3-a-uniform-gain-in-both-angular-cases). [RV3 integer Chebyshev estimates](self-returns-as-reversible-closed-geodesics.md#a-larger-separation-for-the-whole-marked-family).

## A period-sensitive separation from arithmetic reflection groups

There is also a bound in terms of the common translation length $`L=\log\lambda`$ when the trace degree is at least eight. For every coplanar pair in the full-level model,
```math
                       \sinh(L/2)\sinh(\Delta/2)>1.                    \tag{IPR5}
```
The earlier general iteration gives the constant $`1/2`$. Here the degree enters through Linowitz's theorem that an arithmetic hyperbolic plane reflection group of finite coarea has defining field of degree at most seven. [Iteration TS5](transferring-parallel-perpendiculars-to-self-returns.md#the-endpoint-inequality-on-the-whole-rank-one-locus). [Linowitz, *Bounds for Arithmetic Hyperbolic Reflection Groups in Dimension 2*](https://digitalcommons.oberlin.edu/faculty_schol/3901/).

The two binary planes span a rational ternary quadratic space. On its hyperbolic plane the canonical integral involutions act as mirrors in the two axes $`A,B`$. Both pure translations of length $`L`$ preserve the ternary lattice, acting trivially on the orthogonal complement of their respective binary planes. Start with the group generated by these two translations and the two axial mirrors. Extend it by the mirror $`r`$ in the common perpendicular and by the mirror $`s`$ that interchanges the two axes across the midpoint of that perpendicular. Both added mirrors normalize the starting group: each preserves or interchanges the axes and takes any translation generator to a generator or its inverse. The two added mirrors commute. The extension is therefore discrete. It is generated by reflections, since the product of the translation along either axis with $`r`$ is again a mirror. If it has finite coarea, its original integral subgroup has finite index in the arithmetic ternary lattice: both have finite coarea and one contains the other. The extension is then arithmetic as well. Its orientation-preserving invariant trace field contains $`\mathop{\mathrm{tr}}(\widetilde a^2)=2\cosh L=\lambda+\lambda^{-1}`$ for a lift of the translation along $`A`$ to $`\mathrm{SL}_2(\mathbb R)`$. Its degree is at least $`d`$, contradicting Linowitz in the finite-coarea case. [Ternary arithmetic group](primitive-ternary-period.md#1-the-arithmetic-group-and-the-exact-source).

Four of these mirrors bound a finite-area region if $`\sinh(L/2)\sinh(\Delta/2)\le1`$. At the foot on $`A`$ use hyperboloid coordinates $`(x_0,x_1,x_2)`$ of norm $`-x_0^2+x_1^2+x_2^2=-1`$. In Klein coordinates $`u=x_1/x_0,v=x_2/x_0`$ the four lines are $`u=0,v=0,u=\tanh(L/2),v=\tanh(\Delta/2)`$. The last two are the mirror of $`ar`$, for the appropriately oriented translation $`a`$, and the median mirror $`s`$. Their corner lies in the closed Klein disk exactly under the proposed inequality, with an ideal vertex in the equality case. A Dirichlet domain based inside the resulting quadrilateral lies in its four half-planes, by comparison with the reflected images of its center. It has finite area even if other mirrors cut through the quadrilateral. The degree contradiction proves (IPR5).

The same rectangle gives $`\sinh(L/2)\sinh(\ell/2)>1`$ for the length $`\ell`$ of **any** integral transverse boost in the ternary construction of ICR3, in trace degree at least eight. Start with the two translations on perpendicular axes. Reflection in either axis preserves or inverts each generator, so adjoining both mirrors gives a discrete finite extension. The two half-step mirrors come from multiplying each translation by the mirror perpendicular to it at the intersection. The same finite-area and trace-field argument applies. This estimate constrains short represented-norm periods without imposing a particular sufficient congruence on the boost. It supplies no upper bound on such periods as the field varies. [Integral transverse boosts ICR3–ICR5](individual-collars-from-quaternion-fourier-coefficients.md#which-congruence-periods-can-be-short).

## How many signed coplanar heights can occur?

For parallel transported tangents put $`w=U-V`$, so $`|w_0|=\cosh\Delta`$, $`|w_\sigma|\le1`$ at the compact places, and $`(1\pm w)^2/4`$ are the two integral coefficient norms. Thus $`k=(w-1)/2\in O_F`$ at all primes. Its compact coordinates belong to $`[-1,0]`$. This holds for all coplanar perpendiculars and both signs, including those whose common tangent has no unit marking.

Here is a counting bound for any such set of integers in a totally real field. If $`m\ge2`$ distinct elements have primary coordinates in an interval of length $`X`$ and every compact coordinate in an interval of length one, then
```math
                 X\ge \frac{4^d}{4^{d/m}m^{d/(m-1)}}.                 \tag{IPR3}
```
The product of their pairwise differences is a nonzero algebraic integer. In an interval of length one its absolute Vandermonde product is at most $`m^{m/2}2^{-(m-1)^2}`$. Indeed, use the columns of the shifted Chebyshev polynomials $`T_j(2x-1)`$, $`0\le j<m`$, on the unit interval. Their leading coefficients multiply to $`2^{(m-1)^2}`$ and Hadamard's bound on the determinant is $`m^{m/2}`$. Translation preserves the product and scaling the interval multiplies it by $`X^{m(m-1)/2}`$. Taking the field norm and rearranging proves (IPR3).

Take $`m=d+1`$. Every interval of length $`4^d/[8(d+1)]`$ contains at most $`d`$ admissible primary coordinates. For $`|w_0|\le H`$ the primary $`k`$ interval has length $`H`$. Partitioning it gives at most $`d(1+8(d+1)H/4^d)`$ signed heights, uniformly in the field and all the marked records.

The count also respects finite congruence conditions. For elements in one residue class modulo an integral ideal $`\mathfrak q`$, the Vandermonde belongs to $`\mathfrak q^{m(m-1)/2}`$. This multiplies the lower bound in (IPR3) by $`N\mathfrak q`$. For example the unit-marked condition $`k(k+1)\in\mathfrak r`$ permits $`2^{\omega(\mathfrak r)}`$ residue classes, so its number of signed heights is at most $`2^{\omega(\mathfrak r)}d(1+8(d+1)H/(4^d N\mathfrak r))`$. This finite-height estimate precedes any count of the feet at one height. [Unit-marked height congruence UT2](saturated-unit-orthogonal-perpendiculars.md#exact-integral-parametrization).

For the even-degree finite-split principal packet, retain the hypotheses and stabilizer weights of RI1, including $`\lambda\le B`$. Write $`D=|\mathrm{disc}(F)|`$, $`L`$ for its primitive pure period and $`m_H`$ for the proper quaternion mass. For $`H\ge1`$ and fixed $`\epsilon>0`$ this gives
```math
 \frac{N_1(H)}{m_H}\le
 (4\pi^2)^d D^{-3/2}\sinh^2 L\, H^{2+\epsilon}
 \left(1+\frac{H}{4^d}\right)\exp(o_{B,\epsilon}(d)).                 \tag{IPR4}
```
For each signed height the binary coefficient ideal norms may now be taken as $`(k)^2,(k+1)^2`$. The divisor count RI4 bounds the number of resulting binary maps up to translations, with its unchanged absolute factor eight. RI5 bounds the effective quaternion norm, RI6 gives the exact genus mean, and the fixed-exponent divisor bound following RI6 absorbs the divisor factors into $`H^\epsilon\exp(o_{B,\epsilon}(d))`$. Using (IPR3) in that sum gives (IPR4), absorbing the degree polynomial into the subexponential factor. For $`H\ge4^d`$ the coefficient of $`D^{-3/2}H^{3+\epsilon}\sinh^2L`$ is therefore $`(\pi^2)^d\exp(o_{B,\epsilon}(d))`$. For $`4^d\le H\le A^d`$ with $`A`$ fixed, taking arbitrarily small fixed $`\epsilon`$ further gives the same exponential coefficient at $`H^3`$ with $`\exp(o_{A,B}(d))`$. This saves a factor $`8^d`$ in the displayed exponential coefficient of RI1 at the same fixed exponent. It bounds only the parallel-tangent count. Skew perpendiculars and the weighted period estimate required for the Mahler gap remain. [One-vector counts RI1–RI6](rank-one-short-perpendicular-incidence.md).
