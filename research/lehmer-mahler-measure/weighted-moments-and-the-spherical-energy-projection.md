# Weighted moments and the spherical projection of period energy

Work on the finite cover of the maximal adapted Hilbert modular quotient from EC2, with the original probability measure and compact mass $`\kappa'`$. Write $`d=[F:\mathbb Q]`$, $`D=|\mathop{\rm disc}F|`$, $`V_{\rm src}=D^{3/2}\zeta_F(2)/\pi^d`$, and $`U_*=\max_v U_v`$ for the maximal-quotient height pulled back to the cover. Take any nonnegative weighted sum $`e=\sum_j w_j|f_j|^2`$ of finitely many actual joint synthesis directions, using invariant absolute values throughout. Put $`\bar e=\int e\,d\mu`$. The bounds are uniform in the number and choice of directions. They apply to arbitrary positive semidefinite weights on a finite input space by diagonalization. [Product level EC2](covariance-outside-the-unit-return-sector.md#a-cusp-at-the-adapted-compact-level). [Actual weight-three synthesis AC6](all-binary-genus-covariance.md#4-the-full-tensor-domain-and-its-centered-part).

With $`W=\min(\sqrt D,1+\sqrt{U_*})`$ and an absolute constant $`C`$, one has
```math
 e(z)\le C^d(V_{\rm src}/\kappa')\,W(z)\bar e,\qquad
 \int e^p W^{1-p}\,d\mu
       \le \bigl(C^d V_{\rm src}/\kappa'\bigr)^{p-1}\bar e^{\,p}
       \quad(p\ge1).                                                   \tag{WM1}
```
In particular the standardized fourth moment of any nonzero output satisfies $`\|f\|_4^4/\|f\|_2^4\le C^d D^2/\kappa'`$. For the count $`C_u`$ of rational lines of height at least $`u`$, two or more such lines imply $`U_*\le1/u`$. Consequently
```math
 \int_{\{C_u\ge2\}}e^2\,d\mu\le C^d(V_{\rm src}/\kappa')
        \min(\sqrt D,1+u^{-1/2})\bar e^2 .                             \tag{WM2}
```

## Evaluation in the full quotient

It suffices to prove the pointwise inequality for one $`e=|f|^2`$. In the marginal at any finite point, use the SU4–SU7 alternatives. The real product neighborhood either embeds, or a nonidentity unipotent fixing a rational line supplies an embedded cusp band up to the stated translation and sign multiplicity. The trace-integrality and band arguments depend only on the group. The actual line group here is EC2, of exactly the form used there. In the embedded neighborhood the disk mean-value inequality applies to parallel weight three: the factor comparing the unweighted disk element to the weight-three invariant norm is a bounded absolute constant on the fixed disk at each real place. Including the fixed angle arc gives a bound $`C^d`$ times the real component squared norm.

In the cusp alternative, choose a determinant-one basis splitting the maximal lattice as $`I e_1\oplus J e_2`$, and put $`\mathfrak a=IJ^{-1}`$. Write $`Y=\prod y_j`$ at the point. The fixed line's normalized height is $`Y/N\mathfrak a`$, by AH4 and the maximal translation width. In the split coordinates the translation ideal of the cover is $`\mathfrak b\subset\mathfrak a`$. The quadratic line character is trivial on $`\Lambda=2\mathfrak b`$. Thus the classical Fourier indices are totally positive members of $`\mathfrak c=\mathfrak D^{-1}\Lambda^{-1}`$, with $`N\mathfrak c=(D N\Lambda)^{-1}`$. A fixed choice of signed real charts gives the same calculation using the positive coordinates of the Fourier cone. [Width, trace alternative and band multiplicity SU4–SU8](binary-multiplier-and-centered-covariance.md#6-a-real-group-neighborhood-with-its-angle-arc). [Normalized cusp heights AH4](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md#ideal-classes-widths-and-normalized-height).

Let $`I_{\rm band}`$ denote the integral of the squared invariant form over all horizontal coordinates modulo $`\Lambda`$ and $`2y_j/3<y'_j<5y_j/6`$ at each real place. The band has degree at most $`2^{d+1}`$ over the quotient, including its finite line character and rational sign. For weight three the vertical measure in horizontal Parseval is $`\prod_j y'_j\,dy'_j`$. Each integral contributes at least an absolute constant times $`y_j^2\exp(-4\pi(5/6)y_j\xi_j)`$. Apply Cauchy–Schwarz to the remaining pointwise Fourier sum. Writing $`F(z)`$ for the classical form so $`|f(z)|^2=Y^3|F(z)|^2`$, this gives
```math
 |f(z)|^2\le C^d I_{\rm band}\frac{Y}{\sqrt D\,N\Lambda}
    \sum_{\xi\in\mathfrak c,\ \xi\gg0}
              \exp\bigl(-(2\pi/3)\sum_j y_j\xi_j\bigr).               \tag{WM3}
```
The two powers of $`Y`$ supplied by the band cancel two of the three pointwise powers.

Put $`T=D N\Lambda/Y`$. Partition the positive orthant in the coordinates $`y_j\xi_j`$ into translates of a unit cube. The translated ideal-box bound GI1 makes the count in every cube at most $`C^d(1+\sqrt T+T/\sqrt D)`$. Summing with the exponential weights of their lower corners costs a constant to the degree. The elementary positive-frequency estimate SU3 independently bounds the exponential sum by $`C^d T`$. Multiplying the smaller bound by $`\sqrt D/T`$ as in WM3 gives
```math
 C^d\min\bigl(\sqrt D,1+\sqrt{Y/N\Lambda}\bigr).
```
Indeed for $`T\ge1`$ the term $`\sqrt D/T`$ is at most $`\sqrt{D/T}`$, and for $`T<1`$ one uses the elementary estimate. Since $`N\Lambda\ge N\mathfrak a`$, the second square root is at most $`\sqrt{U_*}`$. Finite-coset disintegration bounds the component squared norm by $`(V_{\rm src}/\kappa')\|f\|_2^2`$. Strong approximation also allows a point on any finite patch to be viewed on the same cover after rational translation, with its maximal lattice and height transported together. This proves the pointwise estimate; multiply its $`(p-1)`$st power by $`e`$ and integrate to get WM1. The determinant inequality $`U_vU_{v'}\le1`$ gives WM2. [Translated fractional-ideal boxes GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates). [Positive-frequency estimate SU3](binary-multiplier-and-centered-covariance.md#5-positive-frequency-packing-without-a-shape-constant).

## The energy component seen by the cusp count

Let $`K=(2\pi)^d h_F R_F/(4D\zeta_F(2))`$, so $`M=K/u=\int C_u\,d\mu`$. For a real or complex smooth compactly supported seed $`b(y)`$ on $`(0,\infty)`$, define
```math
 S b=\sum_v b(U_v)-K\int_0^\infty b(y)\frac{dy}{y^2}.
```
On the actual cover let $`P`$ be the orthogonal projection onto the closed span of these pullback functions. This is the spherical continuous channel induced by the trivial character with the HC2 finite translate. Let $`H_e(y)`$ be the average of $`e`$ over the finite fibers and then over the base horospheres at normalized height $`y`$, giving the $`h_F`$ cusps equal weights. Each horosphere uses probability measure on its translation torus and unit-shape quotient. For $`e\in L^2`$, including the packet intensities by WM1, one has the exact identities
```math
 \begin{aligned}
  \int(C_u-M)e\,d\mu
     &=K\int_u^\infty (H_e(y)-\bar e)\frac{dy}{y^2},
  \\ K\int_0^\infty |H_e(y)-\bar e|^2\frac{dy}{y^2}
     &=2\|P e\|_2^2 .
 \end{aligned}                                                        \tag{WM4}
```
The covariance in WM4 obeys $`|\int(C_u-M)e\,d\mu|\le\sqrt{2M}\|P e\|_2`$. This identifies the part of the intensity needed for the multiplicity-weighted count. The uncovered event $`C_u=0`$ is a nonlinear function of the count and has no such projection identity here.

Use the source Hilbert measure $`K\,dy/y^2`$. At $`s=1/2+it`$, write $`\widehat b(s)=\int b(y)y^{-s}dy/y`$. Define $`J`$ on the Mellin transform by $`\widehat{Jb}(s)=\phi(\bar s)\widehat b(\bar s)`$, with the scalar $`\phi(s)=\Lambda_F(2s-1)/\Lambda_F(2s)`$ from HC2. It satisfies $`\phi(s)\phi(\bar s)=1`$ and $`\phi(\bar s)=\overline{\phi(s)}`$ almost everywhere on this line. Thus $`J`$ is a linear self-adjoint unitary involution. Polarizing the unfolded HC1 contour identity gives $`S^*S=1+J`$: the two terms are the source inner product and its reflected Mellin integral. This extends $`S`$ boundedly to the source. The operator $`S/\sqrt2`$ is a partial isometry with final projection $`P`$, so $`SS^*=2P`$. Unfolding shows $`S^*e=H_e-\bar e`$. Applying it to the indicator of $`[u,\infty)`$ and taking its squared norm proves the two equalities of WM4. [Second-moment contour, sole scalar residue and finite pullbacks HC1–HC3](second-moment-for-coverage-by-the-adapted-cusps.md#unfolding-the-second-moment).

## A positive all-cusp Dirichlet series for the actual intensity

For $`\mathop{\rm Re}s>1`$ let $`Z_e(s)=\int e(z)E(z,s)\,d\mu(z)`$, with the HC2 all-line Eisenstein series pulled back to the cover. At each base cusp $`c`$ use the coordinates above and write $`\mathfrak a_c`$ for the maximal translation ideal. One may Fourier expand over a common subideal of all translated finite-cover periodicity lattices above this cusp. The average over all branches descends to the base torus. In each branch horizontal Parseval gives squared moduli of the actual weight-three coefficients. Let $`B_{c,\xi}`$ denote their branch average, including the weights $`w_j`$ and assigning zero to absent coefficients. The common subideal may be chosen invariant under units, as every fractional ideal is. Base unit squares permute the branches, with unit-modulus phases on forms; the averaged $`B_{c,\xi}`$ are constant on their unit-square orbits. With $`R_0=2^{d-1}R_F`$ one obtains
```math
 Z_e(s)=\frac{K}{h_F R_0}
    \left(\frac{\Gamma(s+2)}{(4\pi)^{s+2}}\right)^d
    \sum_c (N\mathfrak a_c)^{1-s}
    \sum_{[\xi]\bmod O_F^{\times2}}
                \frac{B_{c,\xi}}{|N\xi|^{s+2}} .                     \tag{WM5}
```
Indeed $`Z_e=K\int_0^\infty H_e(y)y^{s-2}dy`$. In the cusp chart the product of imaginary parts is $`Y=y N\mathfrak a_c`$. The invariant square contributes $`Y^3`$, and $`y^{s-1}=(Y/N\mathfrak a_c)^{s-1}`$. Unfolding the unit-square orbits and integrating over all logarithmic height coordinates gives the $`d`$ gamma integrals in WM5. Positivity for real $`s>1`$ permits Tonelli; absolute convergence follows from bounded intensity at the small-height end and cuspidal decay at large height for each fixed field. The latter follows from strictly positive Fourier indices and compactness of a fixed-field unit-shape domain. No coefficient identity between different cusps or finite branches is required.

Continue the right-hand side as $`Z_e(s)`$ by subtracting $`\bar e`$ on $`0<y<1`$ and adding $`K\bar e/(s-1)`$. The subtracted integral is absolutely convergent for $`\mathop{\rm Re}s>1/2`$ by WM4 and Cauchy–Schwarz. In $`1/2<\mathop{\rm Re}s<1`$ the result is $`K\int(H_e-\bar e)y^{s-2}dy`$ over the entire positive line. Mellin Plancherel at the boundary gives
```math
 \|P e\|_2^2=\frac1{4\pi K}\int_{\mathbb R}
                |Z_e(1/2+it)|^2\,dt .                                \tag{WM6}
```
Here the boundary is in $`L^2(dt)`$. Indeed near zero the Mellin input gains $`y^{\mathop{\rm Re}s-1/2}\le1`$; near infinity $`H_e-\bar e`$ is bounded and the same input is dominated in squared norm when $`\mathop{\rm Re}s\le3/4`$. Thus the transforms converge in $`L^2`$ as the critical line is approached. WM6 gives a scalar spectral moment of the actual coefficients across all cusp classes and all sheets. A small relative error in the weighted count follows if $`\|P e\|_2^2=o(M\bar e^2)`$. WM1 alone allows growth of order $`C^d D^2/\kappa'`$ for its ratio to $`\bar e^2`$.

## The identity cusp gives a lower bound on the projected energy

Assume the bounded-Salem, growing-degree and growing-root-discriminant hypotheses of EL1. Take a principal or cusp-top direction there, $`e=|f|^2`$, and denote by $`s_f`$ the fraction of its total energy on the embedded identity cusp. The localized set from EL1–EL3 lies in $`U_*\ge t=D/C_B^d>1`$ eventually, on enlarging a fixed constant. Its energy is at least $`s_f\bar e/2`$. The determinant inequality makes $`C_t`$ the indicator of that deep region, of exact mean $`m=K/t`$. Since $`C_t-m`$ belongs to the range of $`P`$, projection and Cauchy–Schwarz give
```math
 \frac{\|Pe\|_2^2}{\bar e^2}\ge
       \frac{(s_f/2-m)_+^2}{m(1-m)}.                                  \tag{WM7}
```
The unfolded first-moment estimate AH1 gives $`K\le D^{-1/2+o(1)}`$, so $`m\le D^{-3/2+o(1)}`$. The lower bound $`s_f\ge c_B^d\kappa'/(LD)`$ of EL3–EL4 is larger than $`m`$ by a factor tending to infinity, since $`L\le\log B`$ and $`1/\kappa'\le C_B^d`$. Thus WM7 bounds the normalized projected energy below by $`c_B^d (D/K)s_f^2`$. If it is at most $`M=K/u`$ for $`u\ge c_0^d/D`$ with fixed $`c_0>0`$, then $`s_f\le D^{-1/2+o(1)}`$. This consequence concerns the sufficient projected-moment criterion in WM4. [Localization and unconditional share estimates EL1–EL4](where-the-adapted-cusp-energy-lives.md#global-moments-forced-by-the-cusp). [Haar first-moment estimate AH1](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md#volume-and-covering).

## How many cusp sectors can overlap

For $`0<u\le1`$ the angular spacing of the lines gives the pointwise bounds
```math
 C_u(z)\le\left\lfloor\frac{\pi}{\arcsin u}\right\rfloor .
 \qquad C_u(z)\ge n\ge2\ \Longrightarrow
       \ u^{1/d}\le\frac{n^{1/(n-1)}}2 .                               \tag{WM8}
```
For $`u>1`$ the count is at most one by AH4. In particular $`C_{1/2}\le6`$ at every degree, and at most two lines can occur for $`u>(\sqrt3/2)^d`$.

For each rational column $`v=(a,c)`$ and each real place $`\sigma`$, take the unoriented angle $`\theta_{v,\sigma}`$ of the nonzero vector $`((a_\sigma-c_\sigma x_\sigma)/\sqrt{y_\sigma},c_\sigma\sqrt{y_\sigma})`$. The real transformation has determinant one. The product of the vector lengths over all places is $`\sqrt D\,N\mathfrak j_v/\sqrt{U_v}`$ by AH4. Hence for distinct lines
```math
 \prod_\sigma|\sin(\theta_{v,\sigma}-\theta_{w,\sigma})|
   =\frac{|N\det(v,w)|}{D\,N\mathfrak j_v\,N\mathfrak j_w}
                    \sqrt{U_vU_w}\ \ge\ \sqrt{U_vU_w}.
```
Indeed $`\det(v,w)\in\mathfrak D\mathfrak j_v\mathfrak j_w`$ is nonzero, including for nonprincipal content ideals. Among lines of height at least $`u`$, angular separations modulo $`\pi`$ at any one embedding are at least $`\arcsin u`$. Packing in that circle proves the first bound. For $`n`$ such lines at one embedding, put $`z_j=e^{2i\theta_j}`$. Hadamard's inequality on the Vandermonde matrix with rows $`(1,z_j,\ldots,z_j^{n-1})`$ gives $`\prod_{i<j}|z_i-z_j|\le n^{n/2}`$. Each difference has modulus twice the corresponding sine. Multiply over all places and use the lower bound $`u`$ on every pair's sine product to prove the second inequality.

## The deep half of the scalar mean square

Under the bounded-Salem hypotheses of EC2 and at its actual finite levels,
```math
 H_e(y)\le C\,\frac{\max(1,y)}{K}\bar e,\qquad
 \sup_{y>0} H_e(y)\le C_B^d\frac{D}{K}\bar e .
                                                                    \tag{WM9}
```
For every intensity and all sufficiently large degrees along the same growing-root-discriminant sequences,
```math
 K\int_1^\infty |H_e(y)-\bar e|^2\frac{dy}{y^2}
                    \le C_B^d\frac{D}{K}\bar e^2 .
                                                                     \tag{WM10}
```
For either of the two EL directions, the left side is at least $`c_B^d(D/K)s_f^2\bar e^2`$. Thus the low normalized horospheres $`0<y<1`$ are the part of the full scalar integral in WM4 still requiring a bound at the scale of WM10.

Dilate all archimedean heights by $`(t/y)^{1/d}`$ for $`t\le y`$. This transports normalized shape measure from one horosphere to the other. In horizontal Parseval the Fourier terms are nonnegative, with the factor $`Y^3`$ and decreasing exponential in each individual imaginary coordinate. Thus $`H_e(t)\ge(t/y)^3 H_e(y)`$. Moreover
```math
 K\int_{y/2}^{y}H_e(t)\frac{dt}{t^2}
   \le\int C_{y/2}e\,d\mu\le\|C_{y/2}\|_\infty\bar e .
```
The left side is at least $`3K H_e(y)/(8y)`$. Use $`\arcsin u\ge u`$ in WM8 when $`y\le2`$, and disjointness when $`y>2`$. This proves the first inequality of WM9.

Write $`\mathfrak n=\prod_v\mathfrak p_v^{n_v}`$ for the relative level of EC2. Its norm is at most $`1/\kappa'`$ by the local index formula for $`K_0`$. At each finite place every branch of that cover contains the principal congruence subgroup of level $`\mathfrak n`$ of the maximal lattice stabilizer. This subgroup is normal in that stabilizer and the locally conjugated $`K_0`$ contains it. In the determinant-one basis splitting the lattice as $`I e_1\oplus J e_2`$, the maximal upper translations have ideal $`\mathfrak a_c=IJ^{-1}`$. Parameters in $`\mathfrak n\mathfrak a_c`$ give principal-congruence translations since the deviation maps the lattice into $`\mathfrak n(I e_1\oplus J e_2)`$. Doubling the parameters kills the possible quadratic translation character. Thus $`2\mathfrak n\mathfrak a_c`$ is a common periodicity lattice in WM5. Trace duality gives $`|N\xi|N\mathfrak a_c\ge(2^d D N\mathfrak n)^{-1}`$ for every nonzero branch frequency. This uses fractional ideals and their norms and requires no principal cusp representative. [Actual compact, quadratic character and norm index SU1–SU2](binary-multiplier-and-centered-covariance.md#4-the-actual-adapted-binary-line-fixer).

Put $`Q=2^d D N\mathfrak n`$. At normalized height $`y`$ the product of the physical imaginary parts is $`Y=y N\mathfrak a_c`$. For every Fourier term, arithmetic–geometric mean gives $`\sum_j y_j|\xi_j|\ge d(y/Q)^{1/d}`$. Halving every $`y_j`$ changes the normalized height to $`y/2^d`$ and preserves the shape probability. Splitting the Fourier exponent between that point and its uniform saving gives
```math
 H_e(y)\le 2^{3d}\exp\{-2\pi d(y/Q)^{1/d}\} H_e(y/2^d).
```
For $`y\ge2^d`$, the first estimate of WM9 at $`y/2^d`$ and $`\sup_{x\ge0}x e^{-2\pi x}=1/(2\pi e)`$ give $`H_e(y)\le C^d Q\,\bar e/K`$. That first estimate already suffices below $`2^d`$. Use $`N\mathfrak n\le1/\kappa'\le C_B^d`$ to finish WM9.

Unfolding and disjointness give $`K\int_1^\infty H_e(y)\,dy/y^2\le\bar e`$. Equality height has zero Haar measure. Multiplying by the supremum in WM9 bounds the same integral of $`H_e^2`$. Subtracting the mean costs at most $`2K\bar e^2`$ in addition to twice this bound. Since $`K\le D^{-1/2+o(1)}`$, this proves WM10. Conversely, at the test height $`t=D/C_B^d`$ of WM7,
```math
 K\int_t^\infty |H_e(y)-\bar e|^2\frac{dy}{y^2}
     \ge \frac{(s_f/2-m)_+^2}{m}\,\bar e^2,\qquad m=K/t .
```
Apply Cauchy–Schwarz on the interval with measure $`K\,dy/y^2`$, using the first identity of WM4 and the mass on the localized region. Since $`s_f/m\to\infty`$ for these directions, this proves the lower bound.

For any fixed $`c_0>0`$, the upper bound in WM10 also holds with lower endpoint $`u_0\ge c_0^d/D`$, on increasing its exponential constant. Indeed WM9 gives $`H_e(y)\le C\bar e/K`$ below height one. Since $`K\le1`$ eventually, integrating its squared deviation for $`u_0\le y\le1`$ costs at most $`C\bar e^2/(Ku_0)`$. In particular the bound reaches the full-coverage cutoff $`u_0=(\pi/4)^d/D`$ of AH2. The remaining contribution to the complete projected norm in WM4 lies below that cutoff. The identity for the multiplicity-counted energy at $`u\ge u_0`$ uses only heights at or above $`u`$.
