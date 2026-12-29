# The nonconstant spectrum of the signed common-tangent overlap

In the finite-split principal packet, prescribe a vector at every physical center whose oriented common tangent is the marked unit. At distance cutoff cosine $`H=D^2`$, the signed off-diagonal operator on these vectors differs by bounded operator norm from an explicit multiple of projection onto the componentwise invariant means. The bound uses the separation of the actual point sources. At this critical height the absolute operator error is at most $`2^{-d/2+o_B(d)}`$ by (CTO7). The continuous operator has a logarithmic enhancement at Laplace eigenvalue two.

## The discrete operator in physical normalization

Use the components $`O_C=\Gamma_C\backslash\mathbb H^4`$, with physical volumes $`m_C/c_F`$, stabilizer orders $`w_i`$, $`m_C=\sum_{i\in C}w_i^{-1}`$, $`m=\sum_C m_C`$, and $`\pi_i=(mw_i)^{-1}`$. Each vector $`v_i`$ is fixed by its center stabilizer. Put $`\|v\|_\pi^2=\sum_i\pi_i\|v_i\|^2`$. The orthogonal projection $`P`$ first projects to parallel sections and then takes their conditional weighted mean in each component. We allow scalar coefficients and finite-dimensional unitary local systems trivialized by a congruence cover. In the latter case scalar Laplace bounds on that cover apply to each coefficient and then to the equivariant subspace. The constants are independent of the rank, level and component count. [Physical orbifolds, centers and spectra](spectral-tail-of-the-unit-marked-perpendicular-count.md).

Let $`S_R(v)`$ be the quadratic form from (OT10), the signed sum over distinct centers with both axes oriented by this same tangent, divided by $`m A_R`$. Here $`H=\cosh(2R)`$, $`T=R+2`$, $`A_R=2\pi^2(\tfrac12\sinh^2 R-\log\cosh R)`$. Write $`b=\tfrac12\mathop{\mathrm{arcosh}}\sqrt{1+4^d N\mathfrak r}`$ for the available disjoint center-ball radius. For $`b\ge3`$ and $`R\ge1`$,
```math
 \left| S_R(v)-c_F A_R\!\left(\int_{-T}^T\cosh^{-4}\tau\,d\tau\right)
                    \|Pv\|_\pi^2\right|
   \le C\bigl(1+e^{-b}\log(2H)\bigr)\|v\|_\pi^2 .                  \tag{CTO1}
```
At $`H=D^2`$, the error constant stays bounded as $`d\to\infty`$ with bounded Salem number. Indeed $`b\ge d\log(2)/2`$ and $`\log D=O_B(d\log(2d))`$. In the principal Salem families of (OT7) the coefficient of $`P`$ has degree-root limit $`2\pi^2/3`$. Thus all eigenvalues on its orthogonal complement have bounded magnitude; the same operator bound controls the cross term between the two subspaces by polarization. The statement concerns the marked unit tangent. Other tangent directions and the projection of a given coefficient vector onto the invariant fiber enter separately. [Signed physical normalization OT8–10](overlapping-tubes-and-the-principal-genus-period.md#the-signed-common-unit-contribution-on-the-discrete-quotient). [Center separation UT3](saturated-unit-orthogonal-perpendiculars.md). [Trace-discriminant bound](second-moment-of-realized-rank-one-returns.md).

## The two scalar transforms

In the warped coordinates of (OT9) write $`c=\cosh\tau`$, $`s=\sinh\tau`$, $`S=\sinh R`$, $`V=S/c`$, $`L=\mathop{\mathrm{arsinh}}V`$. The center distance in $`\mathbb H^4`$ is $`l`$. The orthonormal normal and horizontal radial coefficients of $`\mathbf1_{r\le R}\,ds_A`$ on this slice are
```math
 k(l)=\frac{\cosh l}{1+c^2\sinh^2 l},\qquad
 q(l)=\frac{-s\sinh l}{1+c^2\sinh^2 l},\qquad 0\le l\le L.          \tag{CTO2}
```
The sign follows by differentiating $`\mathop{\mathrm{artanh}}(\tanh\tau/\cosh l)`$ and dividing the spatial derivative by $`c`$. The horizontal vector points along $`\nabla_y l`$. Write $`\omega=2\pi^2`$, $`a(l)=\sinh^3 l`$. For a scalar Laplace eigenvalue $`\lambda>0`$, let $`\phi=\phi_\lambda`$ be the regular spherical function, with $`(a\phi')'=-\lambda a\phi`$, $`\phi(0)=1`$. The two eigenmode amplitudes, with the gradient normalized by $`\sqrt\lambda`$, have magnitudes
```math
 |K_\lambda|=\omega\left|\int_0^L k\phi a\,dl\right|,\qquad
 |Q_\lambda|=\frac{\omega}{\sqrt\lambda}
              \left|\int_0^L q\phi' a\,dl\right|.                      \tag{CTO3}
```
Indeed the horizontal convolution is the gradient of scalar convolution with the compactly supported continuous primitive of $`q\mathbf1_{l\le L}`$ vanishing at $`L`$. Integration by parts gives the second formula. Scalar convolution acts by its spherical average, also componentwise after lifting a flat bundle. Orthogonality of normalized gradients identifies the squared multiplier with the integral of $`c^4(|K_\lambda|^2+|Q_\lambda|^2)`$ in $`\tau`$. At zero the horizontal term vanishes and the normal coefficient is $`A_R c^{-4}`$.

For the estimates on point data take a fixed smooth radial factor $`\chi(l)`$, zero on $`[0,1]`$, one on $`[2,\infty)`$, with bounded derivative, and multiply both kernels in (CTO3) by it. Write $`M_R^\chi(\lambda)`$ for the squared multiplier integrated over $`|\tau|\le T`$. In curvature minus one, uniformly for this fixed choice,
```math
 M_R^\chi(2)\ll H\log(2H),\qquad
 \sup_{\lambda\ne0,2} M_R^\chi(\lambda)\ll H,\qquad
 M_R^\chi(9/4+t^2)\ll H t^{-5}\quad(t\ge1).                            \tag{CTO4}
```
The supremum uses the actual congruence spectrum. The spatial cutoff near zero will be restored directly for the centers.

For the first two estimates recall that $`\lambda=0,2`$ or $`\lambda\ge9/4-(1/2-1/26)^2`$. For bounded positive $`\lambda\ne2`$ in that set the regular spherical integral gives
```math
 |\phi(l)|+|\phi'(l)|/\sqrt\lambda\ll(1+\cosh l)^{-1-\eta},
 \qquad \eta=1/52 .
```
Indeed write $`\lambda=z(3-z)`$ with $`1+1/26\le\Re z\le3/2`$ and average $`(\cosh l-\xi_1\sinh l)^{-z}`$ on the unit three-sphere. The logarithmic derivative of the parenthesis has modulus at most one. Symmetry about $`3/2`$ and convexity for real exponents bound the positive majorant by the average at $`1+\eta`$. Its bound follows by integrating $`(1-|\xi_1|)^{-1-\eta}`$, whose spherical integral is finite. At $`\lambda=2`$ the exact function $`2/(1+\cosh l)`$ gives the same estimate with $`\eta=0`$. [Bergeron and Clozel, Theorem 1.2](https://arxiv.org/pdf/1004.1085#page=2). [Spherical integral and the congruence-cover reduction](spectral-tail-of-the-unit-marked-perpendicular-count.md#spherical-averaging-and-a-two-set-existence-bound).

On $`l\ge1`$, the absolute values and first derivatives of $`k,q`$ are bounded by $`C c^{-2}(\sinh l)^{-1}`$ and $`C |s|c^{-2}(\sinh l)^{-1}`$, respectively. Substituting $`v=\sinh l`$ in the two integrals bounds their sum by $`C c^{-2}(1+|s|)V^{1-\eta}`$ when $`V\ge\sinh1`$; otherwise both vanish. Squaring, multiplying by $`c^4`$ and integrating gives $`O(S^{2-2\eta}\int_{c\le S/\sinh1}c^{2\eta}\,d\tau)=O(S^2)`$ for fixed positive $`\eta`$. At zero exponent the bound acquires $`\log(2H)`$.

For $`\lambda=9/4+t^2`$, $`t\ge1`$, a uniform spherical estimate away from the origin is
```math
 |\phi(l)|+t^{-1}|\phi'(l)|\ll t^{-3/2}(\sinh l)^{-3/2}\quad(l\ge1).
```
At $`l=1`$, change variables to $`u=\log(\cosh1-\xi_1\sinh1)`$ in the spherical integral. The resulting Fourier amplitude vanishes to square-root order at both endpoints, with a smooth factor, also for the derivative divided by $`t`$. Endpoint intervals of width $`t^{-1}`$ contribute $`O(t^{-3/2})`$ and two integrations by parts on the remainder give the same order, including boundary terms. For larger $`l`$, the conjugated function $`h=(\sinh l)^{3/2}\phi`$ satisfies $`h''+t^2 h=3h/(4\sinh^2 l)`$. Variation of constants and integrability of the potential propagate the bound for $`|h|+|h'|/t`$.

Use $`(a\phi')'=-\lambda a\phi`$ once in the normal integral, and integrate the horizontal integral once against $`\phi'`$. The upper endpoint terms are retained. Since $`a'/a`$ is bounded on the support, the preceding estimates on the kernels and their derivatives give
```math
 |K_\lambda^\chi|+|Q_\lambda^\chi|
       \ll t^{-5/2} c^{-2}(1+|s|) V^{1/2}\mathbf1_{V\ge\sinh1}.
```
Here the interior integral of $`(\sinh l)^{1/2}`$ and its endpoint value are both $`O(V^{1/2})`$. The squared integral is $`O(t^{-5} S\int_{c\ll S}c\,d\tau)=O(Ht^{-5})`$, proving (CTO4).

## The continuous endpoint and the discrete spectral mass

For the full spatial kernel, the exceptional mode has the exact leading asymptotic on the same truncated slab,
```math
 M_R(2)\sim\omega^2 H\log H.                                          \tag{CTO5}
```
Indeed for $`V\ge1`$, insertion of $`\phi=2/(1+\cosh l)`$ shows that the magnitude of the horizontal amplitude equals $`\sqrt2\,\omega |s|c^{-2}(V+O(\log(2V)))`$. In the $`v`$ variable its integrand after removing this prefactor is
```math
 \frac{c^2v^5}{(1+c^2v^2)\sqrt{1+v^2}\,(1+\sqrt{1+v^2})^2}.
```
It is bounded for $`v\le1`$ and equals $`1+O(v^{-1})`$ above one. The leading squared integral is $`2\omega^2 S^2\int_{c\le S}\tanh^2\tau\,d\tau=4\omega^2 S^2\log S+O(S^2)`$. The integrated relative error terms $`\log(2V)/V`$ and its square cost $`O(S^2)`$, by substituting $`V=S/c`$ for $`|\tau|\ge1`$. The normal amplitude for $`V\ge1`$ is $`O(c^{-2}V)`$, giving $`O(S^2)`$ after squaring and integration. When $`V\le1`$, both amplitudes are dominated by the absolute integral of the one-form norm, at most $`C/c`$ by integrating $`(c\sinh l)^{-1}`$ over $`l\le1`$. On $`|\tau|\le T`$ that region costs $`O(S^2)`$. This proves (CTO5) since $`H=1+2S^2`$.

Let $`\mu=\sum_i v_i\delta_i/w_i`$ in physical volume on the component quotients, and put $`N=\sum_i\|v_i\|^2/w_i`$. For the scalar flat Laplacian spectral projections,
```math
 \|\mathbf1_{[0,9/4+K^2]}(\Delta)\mu\|^2\ll K^4 N\quad(K\ge1),
 \qquad \|\mathbf1_{\{2\}}(\Delta)\mu\|^2\ll e^{-b}N.                \tag{CTO6}
```
To prove the first inequality smear each point with the indicator of its radius-$`\delta_0/K`$ ball divided by the universal ball volume. The resulting squared norm is $`N/V_4(\delta_0/K)`$ by separation and isotropy. On the stated window its ball multiplier has real part at least $`1/2`$ for a sufficiently small absolute $`\delta_0`$. This follows directly from the spherical integral, since its logarithmic coordinate has absolute value at most $`l`$. For the second inequality use the unnormalized radius-$`b`$ ball instead. Its squared norm is $`N V_4(b)`$ and its multiplier at two is $`\omega\int_0^b 2\sinh^3 l/(1+\cosh l)\,dl\asymp e^{2b}`$, while $`V_4(b)\asymp e^{3b}`$. Parallel transport within each lifted ball defines the construction for the local system; the stabilizer fixes its assigned vector. These arguments apply to the point masses by duality against the smooth eigensections.

Combine (CTO4) with (CTO6) by Parseval. A spectral band $`K\le t\le2K`$ for $`K=2^j\ge1`$ contributes at most $`CH K^{-1}N`$. Summing those bands, the bounded spectrum away from zero and two, and the two-eigenspace yields at most $`CH(1+e^{-b}\log(2H))N`$ for the nonparallel-section output energy of the far kernel. The spectral expansion for point measures follows by testing against eigenfunctions: the radial kernels have compact support at fixed slice, and the horizontal primitive is continuous with weak gradient (CTO2). Thus the periodized fields of the point measures are square-integrable on the truncated slab, and the summable bound applies to their actual coefficients.

The remaining kernels with factor $`1-\chi`$ have disjoint spatial supports around the centers. Their entire squared norm is at most $`CHN`$: the pointwise squared one-form norm is $`(1+c^2\sinh^2 l)^{-1}`$ and its integral over $`l\le2`$ is at most $`C/c^2`$. The integral of $`c^2`$ through $`T=R+2`$ is $`O(H)`$. Adding the near and far fields by the triangle inequality now controls the projection of the full output perpendicular to parallel normal sections at each slice. Horizontal outputs are gradients, hence orthogonal to one another across distinct scalar eigenmodes.

Finally the entire truncated diagonal costs $`O(HN)`$. At fixed $`\tau`$ its radial integral per unit input is at most
```math
 \omega c^{-2}\int_0^V\frac{v\,dv}{\sqrt{1+v^2}}\le\omega c^{-2}V .
```
After multiplication by $`c^4`$ the integral is bounded by $`\omega S\int_{-T}^T c\,d\tau=O(H)`$. All off-diagonal intersections already occur in this slab by (OT10). The parallel normal energy is exactly $`m c_F A_R^2(\int_{-T}^T c^{-4}d\tau)\|Pv\|_\pi^2`$ by unfolding in each component. Subtract the diagonal and divide by $`m A_R`$, using $`A_R\asymp H`$ for $`R\ge1`$. This gives (CTO1) on the unsmoothed physical point data.

## An exponentially small absolute error on the actual packet

The support of an off-diagonal overlap permits a shorter slab. At the critical height, in the same Salem families,
```math
 \left\|S_R-\frac43c_FA_R P\right\|_{\ell^2(\pi)\to\ell^2(\pi)}
       \le 2^{-d/2+o_B(d)},\qquad \cosh(2R)=D^2 .                    \tag{CTO7}
```
Here $`S_R`$ also denotes the self-adjoint operator associated with its signed form. In particular this controls absolute cancellation on the orthogonal complement, even if all records lie in one component. The actual finite compact evaluation frame qualifies: the normal core of the open stabilizer of its Schwartz vector acts trivially on its finite orbit span, hence also on every quotient. Restriction to the marked stabilizer contains the intersection with a principal congruence subgroup. [Finite flat bundle and its open kernel](quaternary-cyclic-orbit-collar.md). [Realized rank-six quotient](quaternion-auxiliary-rallis-interface.md#12-the-same-compact-frame-and-the-mass-weighted-tube-bound).

Take $`b_0=d\log(2)/2\le b`$ and $`T_0=\mathop{\mathrm{arcosh}}(S/\sinh b_0)`$. Here $`b_0\ge3`$ and $`R\ge b_0+1`$ eventually since $`D^{1/d}\to\infty`$. At $`|\tau|>T_0`$ the spatial support radius $`L`$ is less than $`b_0`$, so the distinct-center intersections are empty. Throughout the shorter slab $`c\le C S e^{-b_0}`$. Thus the integral $`S\int_{-T_0}^{T_0}c\,d\tau`$ in the high-frequency and diagonal estimates is $`O(H e^{-b_0})`$. The near kernel costs at most $`CH e^{-2b_0}N`$ by its $`\int c^2\,d\tau`$ bound.

For complementary eigenvalues write $`\lambda=z(3-z)`$ with real $`1\le z\le3/2`$. Uniformly in this closed interval,
```math
 e^{-zl}\le\phi(l),\qquad
 |\phi(l)|+|\phi'(l)|/\sqrt\lambda\le C(1+l)e^{-zl}.
```
The first inequality follows directly from the positive spherical integral. For the upper inequality put $`u=1-\xi_1`$. For $`l\ge1`$ the factor $`\cosh l-\xi_1\sinh l`$ is comparable to $`e^l(u+e^{-2l})`$ and the integration density is $`O(\sqrt u)\,du`$. Integration from zero to two loses at most $`C(1+l)`$ at $`z=3/2`$, uniformly also at smaller exponents. Differentiation has the same bound. For $`\lambda=9/4+t^2`$, $`|t|\le1`$, the same upper bound holds with exponent $`3/2`$ by absolute values.

As in (CTO4), the far kernel on the shortened slab has squared multiplier bounded by
```math
 C(1+R)^2 S^{4-2z}\int_{-T_0}^{T_0} c^{2z-2}\,d\tau
      \le C H(1+R)^3 e^{-2(z-1)b_0}.                                  \tag{CTO8}
```
The factor $`1+R`$ in a single amplitude covers the preceding spherical bound since $`l\le R`$. For a real interval $`z_-\le z\le z_+`$, the unnormalized $`b_0`$-ball multiplier is at least $`c_1e^{(3-z_+)b_0}`$ by integrating over the last unit of radius, with absolute $`c_1>0`$. The argument of (CTO6) bounds the total projected mass on this entire interval by $`C e^{-(3-2z_+)b_0}N`$. Partition $`[1,3/2]`$ into at most $`2+b_0`$ intervals of width at most $`1/b_0`$, assigning each spectral endpoint once. Multiply this mass bound by (CTO8) at $`z_-`$. The product of exponential factors is at most $`e^2 e^{-b_0}`$. At bounded tempered frequencies take $`z=3/2`$ in (CTO8) and use the bounded spectral window of (CTO6). For $`|t|\ge1`$ sum the sharpened $`CH e^{-b_0}|t|^{-5}`$ estimate against the same point spectral mass as before. Altogether the noninvariant energy and the diagonal cost at most $`C H(1+R)^4e^{-b_0}N`$.

Replacing the truncated invariant integral by $`4/3`$ adds at most $`C c_F A_R e^{-4T_0}\|v\|_\pi^2`$ after normalization. At $`H=D^2`$ one has $`c_F A_R=\exp(O_B(d))`$ by (UT1), and $`e^{-4T_0}\ll e^{4b_0}/S^4=D^{-4+o_B(1)}`$. Finally $`R=O_B(d\log(2d))`$, proving (CTO7).

## Several marked tangent directions on one physical packet

Take principal records, or a selection of oriented records in the joint packet, of total mass $`m_* = \sum_i w_i^{-1}`$. As before their input norm has weights $`1/(m_*w_i)`$. At each record choose finitely many rational tangent lines in the binary plane, up to its primitive translations. Transport the choices to all lifts. Count an ordered pair of **distinct geometric axes** when its common tangent line is marked at both ends. Use the original axial orientations, coefficient vectors and signed one-form overlap; the normalization is $`1/(m_* A_R)`$. Let $`S_{R,\mathcal L}(v)`$ denote this form. Fix $`A\ge1`$ and set $`H=A^dD^2`$.

Take both orientations of every selected rational tangent line. In each ambient physical component group the rays into orbits under its arithmetic group. For a representative ray the group fixing it fixes its rational vector: a real isometry acts on a spacelike vector by a scalar of absolute value one if it preserves its line. Its positive action on the ray is the identity. The stabilizer on the perpendicular four-space is the proper sheet-preserving arithmetic group of that rational complement, with finite compact subgroup given by intersection with the full integral lattice stabilizer. It is a compact hyperbolic congruence orbifold as in (UST2), and the finite coefficient bundle again trivializes on a congruence cover. Denote this quotient by $`O_C`$. Every selected axis containing that ray gives a unique future foot there; conversely the ray and a future foot determine the geometric axis. Its point stabilizer acts identically on the binary plane, and is just its quaternion stabilizer of order $`w_i`$. [Stabilizers and oriented records JP2–3](joint-binary-quaternion-packet.md#2-joint-axes-on-the-actual-compact-quotient).

At a center of $`O_C`$ transport each participating coefficient into its fiber, multiplying it by $`+1`$ or $`-1`$ according as its axial tangent there agrees or disagrees with the chosen ray. Let $`V_x`$ be the sum of these signed vectors. At most two vectors occur, one per oriented lift of the same geometric axis by (JP3). Markings are taken as sets of lines up to the oriented record stabilizer, so the same oriented axis contributes at most once at this ray. Let $`m_C=\sum_x1/w_x`$ over the distinct selected center orbits, $`\rho_C=m_C/\mathop{\mathrm{vol}}(O_C)`$, and let $`\bar V_C`$ be the conditional invariant mean with those weights. All sums below omit empty selections. Then
```math
 S_{R,\mathcal L}(v)=
 \frac{2 A_R}{3m_*}\sum_C\rho_C m_C\|\bar V_C\|^2+
 O\left(\frac{1}{m_*}\sum_C E_C\sum_{x\in C}
                             \frac{\|V_x\|^2}{w_x}\right).             \tag{CTO9}
```
One can take $`E_C=2^{-d/2+o_B(d)}`$ uniformly in the choice and number of markings, for each fixed $`A`$. For comparison with the original signed sum, a distinct coplanar pair has precisely one common spacelike line, the intersection of its two binary planes. It appears on its two rays. Dividing by two gives the coefficient in (CTO9), also if a group element exchanges the rays: orbit unfolding with the ray stabilizer counts both representatives before this division. Subtract the *whole* diagonal of the coalesced center data, including cross terms at coincident geometric axes. Each remaining pair contributes exactly its original signed inner product, since changing axial orientation changes the real one-form by the same sign used in $`V_x`$. These conclusions allow arbitrary unitary transports.

Indeed the point separation is uniform for every marked ray and every binary label by (IPR2). Use $`b_0=d\log(2)/2`$ in the shortened-slab argument of (CTO7–8). The ball bound $`\rho_C V_4(b_0)\le1`$ holds even for an incomplete selection of centers. Thus extending the invariant integral to $`4/3`$ costs at most $`C A_R e^{-4T_0}/V_4(b_0)\ll e^{b_0}/H`$ in each off-diagonal operator norm. This and $`(1+R)^4 e^{-b_0}`$ imply the stated error as $`\log H=2\log D+d\log A`$. [Separation for all ideal labels IPR2](integral-binary-coefficients-and-coplanar-axis-counts.md#distances-at-every-degree).

There is also a linewise arithmetic upper bound for every $`\rho_C`$. Let $`\mathfrak q_C`$ be the integral normal ideal (CR1) on a selected center. It is independent of the choice: the canonical isometry between two axes fixing the tangent identifies the scalar saturation ideal of the timelike normal in both binary lattices, by (CR4), and preserves its element norm. The same holds for translates of one center. For a fixed target in $`C`$, every other selected lifted center gives a distinct incoming geometric axis with that target normal line. Its foot on the target is fixed; no nonzero target translation identifies two such lifts. At fixed field their ordinary ball count divided by $`V_4(u)`$ tends to $`\rho_C`$ as the distance radius $`u\to\infty`$, by lattice counting with point stabilizers. Counting from **all** source labels on this single target line gives limiting density $`c(\mathfrak q_C)`$ by (CR6–7). Consequently
```math
 \rho_C\le c(\mathfrak q_C).                                           \tag{CTO10}
```
The comparison is at fixed field between two limits, so no rate or uniformity of geometric equidistribution is needed. [One-line density and the all-source count](counting-coplanar-returns-from-every-binary-label.md#density-summed-over-all-normal-directions). [Geometric point counting with the stabilizer weight](spectral-tail-of-the-unit-marked-perpendicular-count.md#the-ordinary-count-and-the-volume-of-each-component).

Finally put $`Q_C=N_F\mathfrak q_C`$. For each distinct pair in the component, (CR2) gives $`w=1+2k`$ with $`w_0=\cosh\Delta`$, $`\mathfrak q_C\mid k(k+1)`$ and $`|k_\sigma(k_\sigma+1)|\le1/4`$ at all compact embeddings. Its nonzero ideal norm therefore forces $`\sinh^2\Delta\ge4^d Q_C`$. We may use the separated center-ball radius $`b_C=b_0+\tfrac14\log Q_C`$. For $`Q_C\le A_0^d`$ with any fixed $`A_0\ge1`$, the same proof gives
```math
 E_C\ll (1+R)^4 e^{-b_C}+e^{b_C}/H
      \le 2^{-d/2+o_B(d)}Q_C^{-1/4}.                                  \tag{CTO11}
```
The second inequality holds uniformly for fixed $`A,A_0`$ since $`D^{1/d}\to\infty`$. Select every target line with $`Q_C\le X\le A_0^d`$; the cutoff is symmetric between the two ends. At a fixed binary label each primitive integral $`E`$-ideal in (CR1) corresponds to at most two translation orbits of normal lines. Its absolute norm is $`Q_C`$. Thus the sum of $`Q_C^{-1/4}`$ over the marked unoriented lines of this record is bounded by
```math
 2\sum_{N_E\mathfrak l\le X}(N_E\mathfrak l)^{-1/4}
    \le 2\zeta_E(1+\varepsilon)X^{3/4+\varepsilon}.
```
Here $`\log\zeta_E(1+\varepsilon)\le2\log\zeta_F(1+\varepsilon)=o_{B,\varepsilon}(d)`$ for fixed $`\varepsilon>0`$. Each mark supplies two rays, and coalescing at most two coefficient vectors costs at most a factor two in their squared norms. Hence the **total operator error** in (CTO9) is at most $`2^{-d/2+o_{B,\varepsilon}(d)}X^{3/4+\varepsilon}`$. For $`X=\exp(\kappa d)`$ with fixed $`0\le\kappa<(2/3)\log2`$ it tends to zero exponentially. [Primitive ideals per normal line](counting-coplanar-returns-from-every-binary-label.md#density-summed-over-all-normal-directions). [Zeta bounds for bounded Salem families](relative-lvalue-damping.md).
