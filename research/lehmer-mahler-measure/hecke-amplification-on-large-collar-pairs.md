# Hecke amplification on pairs of quaternion ideal classes with a large collar

On the principal binary slice, a unit output whose centered adjoint is a rank-one Hecke projector on each contributing spinor label can have weighted squared norm at least $`c^d`$ only if a unit Hecke eigenfunction has fourth moment at least $`D^{1-o(1)}`$. The measure in this fourth moment is the reciprocal-stabilizer probability on the actual quaternion ideal classes. More generally the same lower bound applies to the product of the effective rank and the second moment of the normalized spectral diagonal in (HA6). Both statements hold after projecting away all norm ideals through $`D^{1/4-\epsilon}`$.

Assume the finite-split Salem quaternion model in even trace degree $`d`$, measure at most $`B`$, and trace-field discriminant $`D`$ with $`d,D^{1/d}\to\infty`$. Fix a fine quaternion spinor label $`b`$. The principal records on it are the measured image of $`(x,y)\in Y_b^2`$ with independent ideal-class probabilities $`\mu_x=1/(M u_x)`$, where $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$ and $`u_x\le 2\max(60,16d^2)`$. Write $`s(x,y)`$ for an assigned embedded tube radius on the image record, with zero for omitted axes, and $`W(x,y)=A_5(s(x,y))`$. All bounds are uniform over admissible assignments. [Product probability and Hecke kernels BP1–BP2](brandt-projectors-in-the-principal-period-adjoint.md#two-ideal-coordinates-on-a-quaternion-spinor-label). [Normalization and volume bound](volume-packing-and-the-weighted-genus-mean.md).

## A finite amplifier determined by geometric norm shells

For $`H>1`$ let $`E_H=\{(x,y):\cosh s(x,y)>H\}`$. Choose a finite nonempty list of fractional norm labels $`j`$ such that every representation in shell $`j`$ gives an incoming perpendicular of distance cosine at most $`H`$ on its principal target. Even when the geodesic at the other end is omitted, reflection across it doubles the perpendicular to a self-return. Hence the corresponding exact-norm Brandt matrices vanish on $`E_H`$. One concrete finite list consists of the shells in LR2 with $`w=1+2(\lambda-\lambda^{-1})^2k`$, $`1<w_0\le H`$ and $`|w_\sigma|<1`$ at the compact embeddings. Repeated shells may be retained just once. [Realized shells LR2 and their height](realized-rank-one-perpendiculars.md). [Doubling and the individual embedded radius](individual-collars-from-quaternion-fourier-coefficients.md#doubling-any-perpendicular).

Write $`P_j=T_j/v_j`$ for the normalized self-adjoint matrix, where $`v_j=\sigma_1(\mathfrak n_j)`$ is the common row sum of the original matrix. Let $`P_0`$ be the constant projector and $`P_\alpha`$ the nonconstant simultaneous projectors of the full Brandt algebra. Write their probability kernels as $`1,k_\alpha(x,y)`$ and let $`\eta_{\alpha j}`$ be the real eigenvalue of $`P_j`$ on that eigenspace. Define
```math
 \epsilon_b(H)=\min_{\sum_j a_j=1}\ \max_{\alpha\ne0}
                     \left|\sum_j a_j\eta_{\alpha j}\right|.                 \tag{HA1}
```
Real coefficients of either sign are allowed. The minimum exists because the image of the feasible affine space is a finite-dimensional closed affine space. It is the least $`\|P-P_0\|`$ for $`P=\sum_j a_j P_j`$ with the prescribed row sum. If $`\epsilon_b(H)>0`$, its reciprocal has the exact dual formula
```math
 \frac{1}{\epsilon_b(H)}
  =\min\left\{\sum_{\alpha\ne0}|w_\alpha|:
          \sum_{\alpha\ne0}w_\alpha\eta_{\alpha j}=1\text{ for every }j\right\}.     \tag{HA2}
```
Indeed on the image of $`a\mapsto(\sum_j a_j\eta_{\alpha j})_\alpha`$ the functional $`a\mapsto\sum_j a_j`$ is well-defined precisely when no zero image has nonzero sum. In that case its norm for the maximum norm is $`1/\epsilon_b(H)`$. A real norm-preserving extension to the full coordinate space gives (HA2). If the minimum in (HA1) is zero, $`P=P_0`$ on this label and $`E_H`$ is empty. At every missing pair the numbers $`-k_\alpha(x,y)`$ give a feasible dual vector, since each $`P_j`$ has zero kernel there. The projectors are real by simultaneous diagonalization of the commuting real self-adjoint matrices. In particular $`\sum_{\alpha\ne0}|k_\alpha(x,y)|\ge1/\epsilon_b(H)`$ at every such pair.

For the concrete list above, at every $`H_0=C_0^dD\le H\le D^2`$ and all sufficiently large degrees,
```math
                       \epsilon_b(H)\le C_B^d/H.                         \tag{HA3}
```
In fact the inner box of LR3 contains an integral $`k`$ at *each* such height, with $`H/2\le w_0\le H`$ and compact $`|w_\sigma|\le1/2`$. Its totally positive $`\nu=k(1+(\lambda-\lambda^{-1})^2k)`$ has $`C_B^{-d}H^2\le A=|N\nu|\le C_B^dH^2`$. This follows by taking norms in $`4(\lambda-\lambda^{-1})^2\nu=w^2-1`$ and using $`1\le|N((\lambda-\lambda^{-1})^2)|=\exp(o_B(d))`$. For this single shell the norm on the complement of the constants is at most $`\sqrt A\,\tau_F((\nu))/v_j\le C_B^d/\sqrt A`$. Here $`v_j\ge A`$ and the ideal-divisor bound holds in every fixed polynomial discriminant range. This proves (HA3) and the reciprocal lower bound $`C_B^{-d}H`$ in the preceding paragraph. [Translated-box estimate in LR3](realized-rank-one-perpendiculars.md#a-uniform-lower-estimate-in-a-translated-box). [Tempered Brandt norm](brandt-mixing-for-realized-rank-one-returns.md#tempered-spectrum-and-the-local-norm). [Uniform ideal divisor bound](second-moment-of-realized-rank-one-returns.md).

## Rows, rectangles and the high-radius operator

For each $`x`$ write $`E_H(x)=\{y:(x,y)\in E_H\}`$. The following statements also hold with rows and columns exchanged. If $`A\times B'\subseteq E_H`$ and $`a=\mu(A),\ b'=\mu(B')`$, then
```math
 \mu(E_H(x))\le\epsilon_b(H)^2(\mu_x^{-1}-1),\qquad
 ab'\le\epsilon_b(H)^2(1-a)(1-b').                                    \tag{HA4}
```
The first inequality follows by applying the optimal centered operator to the centered evaluation vector $`\mathbf1_x/\mu_x-1`$. Its squared norm is $`\mu_x^{-1}-1`$ and its image takes the value $`-1`$ at all missing positions, by self-adjointness. For the rectangle, the matrix coefficient of $`P-P_0`$ between the two centered indicators is $`-ab'`$. Their squared norms are $`a(1-a)`$ and $`b'(1-b')`$. This yields (HA4), including the zero-measure cases.

Let $`K_b`$ be the operator with probability kernel $`W(x,y)\mathbf1_{E_{H_0}}(x,y)`$. There is a uniform bound
```math
              \|K_b\|_{\ell^2(\mu)\to\ell^2(\mu)}
                 \le C_B^d M(1+\log D)=D^{3/2+o_B(1)}.                  \tag{HA5}
```
Indeed (HA3)–(HA4) bound each row and column mass of $`E_H`$ by $`C_B^d M/H^2`$ throughout the stated range. At $`H=D^2`$ this is smaller than the least atom $`1/(2\max(60,16d^2)M)`$ for large $`d`$. Thus $`E_{D^2}`$ is empty. The tube inequality $`A_5(s)\le\pi^2\sinh^2 s`$ bounds each high-weight row integral by $`\pi^2`$ times the sum of $`H_0^2\mu(E_{H_0}(x))`$ and $`\int_{H_0}^{D^2}2H\mu(E_H(x))\,dH`$. The same bounds on columns give (HA5) by Schur's test, even for an assignment whose weight kernel is asymmetric. The low-radius kernel has the elementary pointwise weight bound $`\pi^2 H_0^2`$. Geometrically, (HA4) controls the missing mass separately at each ideal class, and an entire rectangle of missing pairs costs no inverse atom in that bound.

## Effective rank and fourth moments for an actual period

Let $`S_1`$ be the normalized centered principal synthesis of GB1, and $`p=S_1^*g`$ for a unit output. One may also replace $`p`$ by its orthogonal projection onto the complement of the norm rows through any fixed cutoff on this field. On each fine label the resulting vector has the unique expansion $`p_b(x,y)=\sum_{\alpha\ne0}c_\alpha k_\alpha(x,y)`$. The mean of its conditional squared norms $`V_b`$ over the spinor labels is at most $`D^{-5/2+o_B(1)}`$. Write $`r_\alpha=\mathrm{rank}(P_\alpha)`$. On labels with $`V_b>0`$ put
```math
 \begin{aligned}
 V_b&=\sum_\alpha r_\alpha|c_\alpha|^2,&
 \ell_b&=\sum_\alpha r_\alpha|c_\alpha|,&
 s_b&=\ell_b^2/V_b,
 \\ f_b(x)&=\ell_b^{-1}\sum_\alpha |c_\alpha| k_\alpha(x,x),&
 B_b&=\sum_x\mu_x f_b(x)^2 .
 \end{aligned}                                                          \tag{HA6}
```
Here $`s_b`$ is the squared ratio of the trace norm to the Hilbert–Schmidt norm, and $`f_b`$ is a probability density. Give $`s_bB_b`$ weight zero whenever $`V_b=0`$. Every admissible assignment satisfies
```math
 \mathbb E_\pi W|p|^2
 \le \pi^2 H_0^2\,\mathbb E_b V_b
       + C_B^d M(1+\log D)\,\mathbb E_b[V_b s_bB_b].                   \tag{HA7}
```
Positivity of each orthogonal projector and Cauchy–Schwarz in the index $`\alpha`$ give $`|p_b(x,y)|^2\le\ell_b^2 f_b(x)f_b(y)`$. Thus the high-collar energy is at most $`\ell_b^2\langle f_b,K_b f_b\rangle_\mu`$, bounded by (HA5). On the complementary radii use the pointwise weight bound and the unweighted norm. Integration on the product probability and over spinor labels gives (HA7). [Range of the actual adjoint and the energy norm GB9–GB11](period-energy-on-growing-brandt-norm-ideals.md#what-the-full-principal-period-requires-at-both-ideal-classes).

In particular the low-radius term is at most $`D^{-1/2+o_B(1)}`$. If $`\mathbb E_\pi W|p|^2\ge c^d`$ for fixed $`c>0`$, the average of $`s_bB_b`$ with weights proportional to $`V_b`$ is at least $`D^{1-o_B(1)}`$. This also applies to the residual of a full principal witness after deleting the genus mean and norm ideals through $`D^{1/4-\epsilon}`$ for fixed $`0<\epsilon<1/4`$, by GB9. If $`s_b\le D^\sigma`$ on all contributing labels, at least one occupied eigenspace has a unit eigenfunction $`\phi`$ satisfying
```math
     \|\phi\|_{L^4(\mu)}^4\ge D^{1-\sigma-o_B(1)},\qquad
     \|\phi\|_\infty\ge D^{(1-\sigma)/2-o_B(1)} .                        \tag{HA8}
```
Indeed $`B_b`$ is bounded by the corresponding convex average of $`\int(k_\alpha(x,x)/r_\alpha)^2\,d\mu(x)`$, by Jensen. For any orthonormal basis $`\phi_1,\ldots,\phi_{r_\alpha}`$ of an occupied eigenspace, its normalized projector diagonal is the average of $`|\phi_j|^2`$. Jensen again makes its squared integral at most the average of $`\|\phi_j\|_4^4`$. Finally $`\|\phi\|_2=1`$. In particular a single rank-one projector on each active label has $`s_b=1`$.

There is a constraint on the physical ideal classes supporting this eigenfunction. Let $`\Sigma`$ be the group of totally positive squareclasses with even finite valuations acting by degree-one Brandt permutations. Each orbit $`O`$ has mass at least $`|\Sigma|/(2\max(60,16d^2)^2 M)`$ by orbit–stabilizer and (GB2). Each permutation is scalar on a simultaneous eigenspace, so $`|\phi|`$ is constant on its orbits. Set $`m_O=\int_O |\phi|^2\,d\mu`$. Then $`\|\phi\|_4^4=\sum_O m_O^2/\mu(O)`$ and $`\max_O m_O\ge\sum_O m_O^2`$. Consequently an eigenfunction as in (HA8) concentrates squared mass at least $`|\Sigma|D^{-1/2-\sigma-o_B(1)}`$ on a single orbit of actual ideal classes. [Squareclass stabilizers on individual ideal classes](period-energy-on-growing-brandt-norm-ideals.md#all-squareclasses-over-one-ideal).

The inverse estimates allow large effective rank or a concentrated eigenfunction, and give no assertion of an attained weighted lower bound. Known quaternionic sup-norm estimates in the volume aspect fix the totally real base field, whereas the trace field and its degree vary here. A bound excluding the remaining alternatives would require additional uniform input on the principal adjoint spectrum. [Blomer and Michel, *Hybrid bounds for automorphic forms on ellipsoids over number fields*](https://arxiv.org/abs/1110.4526).

## A shifted Hecke sum forced by any principal witness

There is a necessary correlation even when the effective rank is unrestricted. Put $`\delta=(\lambda-\lambda^{-1})^2`$ and let $`\mathcal B_H`$ be the inner box of (HA3), with $`n=|\mathcal B_H|`$. At $`H_0\le H\le D^2`$ the LR3 lower bound and the GI1 upper bound for the possible distinct $`w=1+2\delta k`$ give
```math
 C_B^{-d}H/\sqrt D\le n\le C_B^dH/\sqrt D .
```
For $`t\in O_F`$ totally positive write $`\Lambda_\alpha(t)`$ for the eigenvalue of the exact determinant matrix $`T(t,O_F)`$ on $`P_\alpha`$, divided by $`\sqrt{|N t|}`$. This retains all squareclass information. If there is even one pair in $`E_H`$ on label $`b`$, then
```math
 \max_{\alpha\ne0}\left|
  \sum_{k\in\mathcal B_H}\Lambda_\alpha(k)\Lambda_\alpha(1+\delta k)\right|
       \ge C_B^{-d} H n/M .                                               \tag{HA9}
```
In fact $`1+\delta k=(1+w)/2`$ is totally positive, as is $`k=(w-1)/(2\delta)`$ by the opposite signs of $`\delta`$ at the primary and compact places. The ideals $`(k)`$ and $`(1+\delta k)`$ are coprime. Thus (BP2) gives $`T(\nu,O_F)=T(k,O_F)T(1+\delta k,O_F)`$ for $`\nu=k(1+\delta k)`$. Form the positive linear combination of $`T(\nu,O_F)/\sqrt{|N\nu|}`$ over the box, and divide by its common row sum $`Z`$. It has constant eigenvalue one and vanishes on $`E_H`$. Its centered norm is the left side of (HA9) divided by $`Z`$. Each summand in $`Z`$ is at least $`\sqrt{|N\nu|}\ge C_B^{-d}H`$ and at most $`C_B^dH`$ by the divisor bound. Apply the rectangle part of (HA4) to $`\{x\}\times\{y\}`$ at a missing pair. This particular amplifier must have centered norm at least $`\sqrt{\mu_x\mu_y}\ge1/(2\max(60,16d^2)M)`$. This proves (HA9), including when several $`k`$ give the same matrix. [Ideal multiplication BP2](brandt-projectors-in-the-principal-period-adjoint.md#the-algebra-of-all-fractional-norm-rows). [Lattice box GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates).

One can also use a smooth weight $`0\le\omega_H(k)\le1`$ in this box. Replace $`n`$ by $`n_\omega=\sum\omega_H(k)`$ and the shifted sum by its weighted version. The same positive matrix combination with coefficients $`\omega_H(k)/\sqrt{|N\nu|}`$ proves (HA9) for every such weight. In particular take the product of fixed smooth cutoffs in $`w_0/H`$ and the compact $`w_\sigma`$, supported in the stated box, equal to one on $`5H/8\le w_0\le7H/8`$ and all $`|w_\sigma|\le1/4`$. LR3 applied to this smaller translated box gives $`C_B^{-d}H/\sqrt D\le n_\omega\le C_B^dH/\sqrt D`$ after increasing $`C_0`$. Thus the following threshold holds separately for this fixed smooth weight as well as for the original box.

For a sequence of principal witnesses at weighted squared norm at least $`c^d`$, the centered part has weighted squared norm $`\mathcal W\ge c_1^d`$ for some fixed $`c_1>0`$ by CTP1. Its unweighted squared norm is $`V\le D^{-5/2+o_B(1)}`$. Choose $`H=\min(D^{5/4},\sqrt{\mathcal W/(2\pi^2 V)})=D^{5/4+o_B(1)}`$. At least one assigned height exceeds $`H`$ because $`W\le\pi^2\cosh^2s`$. Thus some actual nonconstant simultaneous eigenspace has
```math
 \left|\sum_{k\in\mathcal B_H}\Lambda_\alpha(k)\Lambda_\alpha(1+\delta k)\right|
       \ge n^{2/3-o_B(1)},\qquad n=D^{3/4+o_B(1)}.                       \tag{HA10}
```
This uses (HA9) on a single missing pair and makes no sparsity assumption about the adjoint's Hecke spectrum. The eigenspace witnessing (HA10) can differ from those supporting the adjoint.

Conversely, suppose these sums are uniformly at most $`D^{o_B(1)} n^{1-\gamma}`$ on all labels and nonconstant eigenspaces throughout the range of (HA9), for a fixed $`1/3<\gamma\le1/2`$. Then each nonempty $`E_H`$ requires $`Hn^\gamma\le D^{3/2+o_B(1)}`$. The box count bounds every assigned height by $`D^{(3+\gamma)/(2(1+\gamma))+o_B(1)}`$, since heights below $`H_0`$ already satisfy this bound and there are no heights above $`D^2`$. The full principal weighted squared norm is consequently at most $`D^{(1-3\gamma)/(2(1+\gamma))+o_B(1)}`$ by the centered estimate and CTP1. Square-root cancellation would give height exponent $`7/6`$ and weighted squared norm exponent $`-1/6`$. The needed cancellation concerns a variable totally real field and the anisotropic boxes above, for which the same test allows smooth weights. Existing spectral decompositions of Hilbert shifted sums permit dependence on a fixed base field. [The unweighted bound and genus-mean removal CTP1–CTP2](the-centered-period-on-large-disjoint-geodesic-tubes.md). [Blomer and Harcos, *Twisted L-functions over number fields and Hilbert's eleventh problem*](https://arxiv.org/abs/0904.2429).
