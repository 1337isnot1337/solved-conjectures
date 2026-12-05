# Spinor components of the unit-marked Salem lattices

Let $`F`$ be the totally real trace field, $`E=F(\lambda)`$ the Salem quadratic extension, $`y=\lambda-\lambda^{-1}`$ and $`\delta=y^2`$. At the primary real place $`E`$ is split and $`\delta>0`$. At the other real places $`\delta<0`$. Use the totally definite quaternion algebra $`B/F`$ split at every finite place, with norm $`N_B`$ and a fixed lattice $`M`$ in the proper genus of maximal orders for the norm. Equip $`V=E\perp B`$ with $`N_{E/F}\perp N_B`$ and take $`\Lambda=O_E\perp M`$ with its distinguished vector $`1\in O_E`$. Write $`W=1^\perp=Fy\perp B`$, $`J=\mathrm{SO}(W)`$ acting as the identity on $`1`$, and $`H_0=\mathrm{SO}(N_B)\subset J`$. The compact group in this calculation is $`K=J(\mathbb A_f)\cap\mathrm{Stab}(\widehat\Lambda)`$. This retains the gluing between the unit line and its integral perpendicular, including at primes above two.

For each proper quaternion record $`M_i`$ put $`\Lambda_i=O_E\perp M_i`$. Two records have the same component when a proper rational isometry fixes the unit vector, preserves the primary hyperbolic sheet, and carries one full lattice to the other. Let $`\mathfrak r`$ be the product of the primes where $`v_{\mathfrak p}(\delta)`$ is odd. The component set, with the base record as identity, is the following finite elementary abelian group:
```math
 C=\mathrm{Cl}^{+}(F)\big/
 \left(\mathrm{Cl}^{+}(F)^2
       \langle[\mathfrak p]:\mathfrak p\mid\mathfrak r\rangle\right).
```
Every component has proper-genus probability $`1/|C|`$. In the endpoint distribution of the embeddings carrying $`1`$ to $`1`$, a target samples precisely its own component with the conditional genus probabilities. [Saturated embeddings and endpoint counts](saturated-unit-orthogonal-perpendiculars.md).

## The spinor norm of the local marked stabilizer

Use the spinor norm $`\theta`$ for which reflection in a nonsingular vector $`x`$ has class $`Q(x)`$ modulo squares. At a finite place $`v`$ the quaternion lattice is the determinant form on integral two-by-two matrices, isometric to two integral hyperbolic planes $`H\perp H`$ with $`Q(ae+bf)=ab`$. Every unit $`a\in O_v^\times`$ is represented by an integral vector, for instance $`e+af`$ of norm $`a`$. Its reflection is integral because the formula subtracts $`B_Q(x,e+af)(e+af)/a`$, with $`B_Q`$ the polar form. Pair it with a reflection of norm one in the quaternion space. This proper isometry fixes $`O_E`$ pointwise and has spinor class $`a`$. Thus all unit squareclasses occur already in $`K_v\cap H_0(F_v)`$, also at dyadic places.

If $`v(\delta)`$ is odd, conjugation of $`E_v`$ fixes $`1`$ and acts as the reflection in $`y`$, of norm $`-\delta`$. It preserves $`O_{E,v}`$. Compose it with a quaternion reflection of norm one to preserve the determinant. This gives an element of the actual marked stabilizer with odd valuation of its spinor class. Together with the units this gives all of $`F_v^\times/F_v^{\times2}`$.

If $`v(\delta)=2b`$, the lattice $`\Lambda_v\cap W_v`$ is $`H\perp H\perp\langle u\rangle`$ with $`u\in O_v^\times`$. Indeed $`y/\varpi_v^b`$ is a unit of $`O_{E,v}`$ since its square is a unit of $`O_v`$. It generates $`F_v y\cap O_{E,v}`$ locally, including in the split quadratic algebra, and its norm is a unit. Every element of $`K_v`$ preserves this perpendicular lattice.

Here is the unit-spinor assertion for the full integral orthogonal group of $`H^j\perp\langle u\rangle`$, for $`j=1,2`$. A primitive isotropic vector has a unit coefficient in some hyperbolic pair. Otherwise its coefficient on the unit line must be a unit and its norm cannot vanish. Swapping $`e,f`$ within a pair is reflection in $`e-f`$ of unit norm. A change of basis by $`A\in\mathrm{GL}_j(O_v)`$ on the span of the $`e`$'s and by its inverse transpose on the $`f`$'s has unit spinor norm as well. Elementary shears are squares over the local field. Diagonal unit scalings of a hyperbolic pair are products of two reflections in vectors of unit norm, and these operations generate the integral general linear group. Thus we may move the unit coefficient to the first $`e`$ and scale it to one.

Write a vector as $`(a,b,w)`$ with norm $`ab+Q(w)`$. For every integral perpendicular vector $`t`$ use the isometry
```math
 (a,b,w)\longmapsto
  (a,\ b-B_Q(w,t)-aQ(t),\ w+at).
```
These transformations add their parameters under composition, so each is a square over $`F_v`$ and has trivial spinor norm. The displayed operation for integral $`t`$ preserves the lattice without division by two. Taking $`t=-w/a`$ for a unit $`a`$ removes the perpendicular coordinate, and isotropy forces the remaining opposite coefficient to be zero. Apply this to the image of $`e`$ under an integral isometry to make it $`e`$. The image of $`f`$ now has $`f`$-coefficient one. The same operation with $`e,f`$ interchanged fixes $`e`$ and makes this image $`f`$. Repeat on the remaining pairs. The only possible proper or improper operation left on the unit line is the identity or its unit-norm reflection. The original isometry consequently had unit spinor class. This proves at every finite place
```math
 \theta(K_v)=
 \begin{cases}
   O_v^\times F_v^{\times2}/F_v^{\times2} & v\nmid\mathfrak r,
   \\ F_v^\times/F_v^{\times2} & v\mid\mathfrak r .
 \end{cases}                                                         \tag{UCQ1}
```

## From the local calculation to the record probabilities

Let $`J(F)^+`$ require preservation of the primary sheet. The rational spinor classes of this subgroup are exactly the totally positive elements modulo squares. They are positive at every compact place by definiteness and at the primary place by the sheet condition on a proper isometry of a Lorentz space. Conversely any totally positive $`a\in F^\times`$ is the reduced norm of a nonzero quaternion in $`B(F)`$. Composing reflection in that quaternion with reflection in a norm-one quaternion realizes spinor class $`a`$ by a rational member of $`H_0`$, hence preserves the sheet. [Voight, Main Theorem 14.7.4 on reduced norms](https://doi.org/10.1007/978-3-030-56694-4_14).

The spin double cover has image the kernel of the spinor norm, locally and over the ground field. Strong approximation away from the archimedean places applies to $`\mathrm{Spin}(W)`$: the group is simply connected and absolutely almost simple in dimension five and is noncompact at the primary place. Hence the proper sheet-preserving double cosets
```math
   J(F)^+\backslash J(\mathbb A_f)/K
```
are distinguished exactly by their finite spinor ideles modulo finite idele squares, totally positive rational scalars, and the classes in (UCQ1). In detail, equal classes allow correction by a rational isometry and an element of $`K`$ to make the difference lift to the finite adelic spin group. Approximate this lift by a rational spin element closely enough to lie in the same open transporter to the required $`K`$-coset. Rational spin elements preserve the primary sheet. The converse follows immediately from multiplicativity of the spinor norm. Locally $`H_0(F_v)`$ realizes every spinor class using the same two reflections in the split quaternion space, and the integral choices suffice at almost every place. Thus the finite spinor norm is surjective already on $`H_0(\mathbb A_f)`$. Passing to the ideal of an idele identifies the displayed double cosets with $`C`$. In particular
```math
 |C|=2^{s-t},\qquad
 s=\dim_{\mathbb F_2}\big(\mathrm{Cl}^+(F)/\mathrm{Cl}^+(F)^2\big),
 \qquad
 t=\dim_{\mathbb F_2}\langle[\mathfrak p]\bmod\mathrm{Cl}^+(F)^2:
                                       \mathfrak p\mid\mathfrak r\rangle .
```
[Schulze-Pillot, strong approximation for the spin group, Theorem 9.15](https://www.math.uni-sb.de/ag/schulze/rsp_lecturenotes_quadraticforms.pdf#page=134).

Every pointed double coset occurs from a proper quaternion record, because $`H_0(\mathbb A_f)`$ reaches every class. Normalized Haar measure on the compact quotient $`H_0(F)\backslash H_0(\mathbb A_f)`$ pushes forward to the usual genus weights $`\pi_i\propto1/|\mathrm{SO}(M_i)|`$. Right translation by a finite adelic quaternion isometry moves the spinor class by its image in $`C`$ and preserves Haar measure. Hence the pushforward onto $`C`$ is uniform even if the individual record probabilities differ.

Let $`P(i,j)`$ be the fixed-field limiting row-normalized endpoint matrix for the saturated unit-marked embeddings. The [endpoint orbit count](spectral-tail-of-the-unit-marked-perpendicular-count.md) assigns mass proportional to $`\pi_j`$ to each source record in the target's pointed component. Writing $`c(i)\in C`$ for its class, the exact normalization is therefore
```math
                  P(i,j)=|C|\,\pi_j\,\mathbf1_{c(i)=c(j)} .              \tag{UCQ2}
```
For sets $`A,B`$ of proper records the limiting joint probability is $`|C|\sum_{c\in C}\pi(A\cap c)\pi(B\cap c)`$. In particular the probability that both ends belong to $`A`$ is at least $`\pi(A)^2`$ by Cauchy–Schwarz. All pairs of positive-mass sets have positive joint probability exactly when $`C`$ is trivial. Otherwise any nontrivial character $`C\to\{1,-1\}`$ bisects the proper-genus mass exactly, and there are no unit-marked endpoints between the halves, even before taking a limit. These probabilities count embeddings fixing the specified unit vector.

For the principal binary class, geometric reversal preserves each component. To see this, take a maximal order as the quaternion base record. Quaternion conjugation $`r_B`$ preserves that order because $`r_B(x)=\mathop{\mathrm{Trd}}(x)-x`$ and the reduced trace of every element of an order is integral. Thus it normalizes the order's compact stabilizer. In the binary block the proper time-preserving reversal acts as minus conjugation, so the principal binary class is fixed and the marked tangent changes sign. The induced involution on quaternion labels sends $`h_i`$ to $`r_Bh_i r_B^{-1}`$ and preserves $`w_i`$. At each finite place a reflection in a vector is conjugated to reflection in a vector of the same norm, so these two labels have the same spinor class. Changing the base record translates all component labels together. Consequently (UCQ2) and the exact bisection hold for the pushforward of the ordered unit-marked count to geometric labels, with each reversal orbit assigned the sum of its proper-record probabilities. [Geometric reversal and stabilizer weights, JP4](joint-binary-quaternion-packet.md#2-joint-axes-on-the-actual-compact-quotient).
