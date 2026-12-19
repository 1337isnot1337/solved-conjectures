# Horizontal concentration on the two critical height bands

Let $`e_0`$ be the finite-sheet average of an actual nonzero weight-three intensity on the maximal adapted Hilbert quotient. Write $`\bar e`$ for its global probability mean, $`D=|\mathrm{disc}F|`$ and $`d=[F:\mathbb Q]`$. In any rational cusp chart prescribe all imaginary parts $`v_j`$. Let $`y=\prod_j v_j/N\mathfrak a`$ be the normalized height for the maximal translation ideal $`\mathfrak a`$. Denote the probability mean of $`e_0(x+iv)`$ over the horizontal torus by $`h(v)`$. For each fixed $`0<c\le1`$,
```math
  h(v)\le C_c^d D\sqrt y\,\bar e
       \qquad(c^d/D\le y\le1).                                      \tag{HB1}
```
The bound holds at every shape, including on a torus crossing several maximal-line charts. At the lower critical height $`y=D^{-1/2}`$ the factor is $`C_c^dD^{3/4}`$. This bounds the diagonal Fourier energy of the actual intensity at the prescribed shape. [Intensity and translation coordinates WM1–WM5](weighted-moments-and-the-spherical-energy-projection.md). [The two critical height ranges HMS4–HMS5](haar-spectral-mass-after-cusp-truncation.md).

## Multiplicity for one cusp and one shape

Take the strip with all horizontal coordinates modulo $`\mathfrak a`$ and $`2v_j/3<v'_j<5v_j/6`$ at every place. Its map into the maximal quotient has multiplicity at most $`C_c^d/\sqrt y`$ almost everywhere. To count the inverse images of a point $`z`$, fix the rational first column $`v_0`$ defining the cusp chart and put $`I=\mathfrak j(v_0)`$ for its content in the adapted lattice $`O_F\oplus\mathfrak D`$, with $`\mathfrak D`$ the different. Each inverse image gives a translate $`w=\gamma v_0`$ of content exactly $`I`$. A vector determines its translate of the strip modulo translations, since the subgroup fixing $`v_0`$ consists of the upper unipotents in this chart. Counting both signs is harmless. At place $`j`$ write $`\ell_j(w)`$ for the physical length from GPC2, in coordinates at $`z`$. Then $`\ell_j(w)=1/\sqrt{v'_j}`$. Thus $`\ell_j(w)\le L_j=(2v_j/3)^{-1/2}`$ and
```math
 u=(2/3)^d y,\qquad
 \prod_j L_j=\sqrt D\,NI/\sqrt u .
```
This follows from $`\mathfrak a=\mathfrak D^{-1}I^{-2}`$. All counted lines have normalized height at least $`u`$. [Content, width and determinant formula AH4](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md#ideal-classes-widths-and-normalized-height). [Physical lengths and the dual lattice GPC2](global-pointwise-bound-for-rational-cusp-multiplicity.md#counting-a-fixed-content-class-through-the-unit-lattice).

Let $`p`$ be a rational column of maximal line height $`U`$ at $`z`$, with $`J=\mathfrak j(p)`$. If the strip contains an inverse image then $`U\ge u`$. First suppose $`U\le1/u`$. The determinant $`\det(p,w)`$ lies in $`\mathfrak D JI`$ and each absolute conjugate is bounded by $`\ell_j(p)L_j`$. The product of these half-widths divided by the ideal norm is $`X=(uU)^{-1/2}`$. For one determinant value, differences of the vectors are $`a p`$ with $`a\in I J^{-1}`$, since both coordinates of the difference belong to $`I\oplus\mathfrak D I`$. Relative to a fixed solution they satisfy $`|a_j|\le2L_j/\ell_j(p)`$. The product of these half-widths divided by $`N(IJ^{-1})`$ is $`2^dH`$, where $`H=(U/u)^{1/2}`$. Both $`X,H`$ lie between $`1`$ and $`1/u\le(3/(2c))^dD`$. The translated ideal-box bound GI1 therefore allows $`C_c^d\sqrt X`$ determinants and $`C_c^d\sqrt H`$ vectors per determinant, since a fixed exponential enlargement beyond the GI1 transition at $`D`$ costs only a fixed exponential in $`d`$. Their product is $`C_c^d/\sqrt u`$. [Translated ideal boxes GI1](gaussian-interpolation-for-short-perpendiculars.md).

If $`U>1/u`$, every counted line is the maximal line by the determinant inequality. Any two counted representatives differ by a unit because both have content $`I`$. Their coordinate lengths are in $`[(5v_j/6)^{-1/2},(2v_j/3)^{-1/2}]`$, so every conjugate of the unit has absolute value at most $`\sqrt{5/4}`$. The number of such units is $`C^d`$ by GI1 on $`O_F`$, also counting signs. This proves the asserted multiplicity in all cases.

Horizontal Parseval in the signed holomorphic Fourier charts gives $`h(v')\ge(\prod_j v'_j/\prod_j v_j)^3 h(v)`$ throughout this strip. The exponential at each Fourier index increases when the heights decrease. This remains true after the nonnegative sum over directions and averaging over the finite sheets above the cusp. Write $`Y=\prod_j v_j`$. The integral over the strip in real hyperbolic volume is therefore at least $`c_1^d(\sqrt D\,N\mathfrak a/Y)h(v)`$, since the horizontal translation covolume is $`\sqrt D\,N\mathfrak a`$ and the integral of $`dv'_j/(v'_j)^2`$ is a fixed constant times $`1/v_j`$. The same integral is at most its multiplicity times the maximal quotient volume times $`\bar e`$. That volume is at most $`C^dD^{3/2}`$, by EC2–EC3 and $`\zeta_F(2)\le\zeta(2)^d`$. Combining the estimates and using $`Y=yN\mathfrak a`$ gives HB1 on the base, independently of the number of sheets. [Haar normalization and finite sheets](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md#volume-and-covering). [Horizontal Parseval for the actual intensities](weighted-moments-and-the-spherical-energy-projection.md#a-positive-all-cusp-dirichlet-series-for-the-actual-intensity).

## The lower band requires horizontal interference

Use the bounded-Salem, even trace-degree family of HMS1, with $`d,D^{1/d}\to\infty`$. Fix $`0<b<\theta<\pi/2`$ and $`0<\epsilon<1/12`$. Let $`I_-=[D^{-1/2-2\epsilon},D^{-1/2+2\epsilon}]`$ and $`I_+=[D^{1/2-2\epsilon},\sqrt D]`$. Write $`I_\pm^+`$ for the intervals enlarged by $`e^{a_\theta d}`$ on each side, as in HMS5. At a point of maximal height $`U`$ use $`h_*(z)=h(v)`$ in a maximizing chart. The horizontal mean is invariant under changes of cusp representative and unit shape. Ties can be settled measurably and have measure zero. Define the actual energy share
```math
 \eta_-=\bar e^{-1}\int_{\{U\in I_-^+,\ e_0>D^{1/4-3\epsilon}h_*\}}
                          e_0\,d\mu.                                  \tag{HB2}
```
At every remaining point of the enlarged lower band, HB1 bounds $`e_0`$ by $`C_\theta^d D^{1-2\epsilon}\bar e`$. Thus an intensity giving a large error there must concentrate horizontally, even after the finite-sheet average. The threshold compares its value to its own diagonal Fourier energy at that shape. For a vector Fourier expansion this ratio is the squared norm of the sum of its Fourier terms divided by the sum of their squared norms, using the branchwise horizontal expansions and their weights.

## The upper band selects finitely many actual Fourier rows

Use the cusp and positive-frequency-orbit index $`\rho=(c,[\xi])`$ and the nonnegative averaged coefficients $`B_{c,\xi}`$ of WM5, with absolute coordinates in signed cones. Put
```math
 x_\rho=N\mathfrak a_c\,|N\xi|,\qquad
 w_\rho=\frac K{h_F R_0}(4\pi)^{-2d}
                  N\mathfrak a_c\,\frac{B_{c,\xi}}{|N\xi|^2}.
```
Here $`R_0=2^{d-1}R_F`$. Let $`P`$ be the product of $`d`$ independent gamma variables of shape two and rate $`4\pi`$. For every $`0<l<h\le\infty`$,
```math
 K\int_l^h H_e(y)\frac{dy}{y^2}
       =\sum_\rho w_\rho\,\Pr(x_\rho l\le P\le x_\rho h),\qquad
 \sum_{x_\rho\le X}w_\rho\le C^d(1+X)\bar e.                        \tag{HB3}
```
For the identity, unfold horizontal Parseval over unit squares as in WM5, retaining the height restriction and setting $`T_j=v_j|\xi_j|`$ in the gamma integral. Then $`P=x_\rho y`$. For the bound, take $`a=1/(8\pi)`$. Since $`\mathbb E P^{-1}=(4\pi)^d`$, each row with $`x_\rho\le X`$ retains probability at least one half on $`y\ge a^d/X`$. Unfolding on that half-line gives $`\int C_{a^d/X} e\,d\mu`$. For thresholds below one use the angular packing bound $`C_t\le\pi/t`$, and for thresholds above one use disjointness. [All-cusp expansion WM5 and angular bound WM8](weighted-moments-and-the-spherical-energy-projection.md).

Set $`J_\epsilon=[D^{-1/2-\epsilon},D^{-1/2+3\epsilon}]`$. Let $`l,h`$ be the endpoints of $`I_+^+`$. Define
```math
 \eta_+=\bar e^{-1}\sum_{x_\rho\in J_\epsilon}w_\rho
                              \Pr(x_\rho l\le P\le x_\rho h).
```
Then the actual mass on $`U\in I_+^+`$, divided by $`\bar e`$, differs from $`\eta_+`$ by a nonnegative quantity at most $`C_\theta^d D^{-\epsilon}`$. The interval lies above one eventually, so unfolding counts its points exactly once. For $`x_\rho<D^{-1/2-\epsilon}`$, the probability in HB3 is at most $`(4\pi)^dx_\rho h\le C_\theta^dD^{-\epsilon}`$. Apply the cumulative bound in HB3 to these rows. For larger $`x_\rho`$ above $`X=D^{-1/2+3\epsilon}<1`$ use dyadic intervals $`[2^k X,2^{k+1}X]`$. Markov's inequality with $`\mathbb EP^2=(6/(4\pi)^2)^d`$ bounds the probability there by $`C_\theta^d 2^{-2k}D^{-2\epsilon}`$. Multiplication by $`C^d(1+2^{k+1}X)\bar e`$ and summation finishes the estimate. All rows in $`J_\epsilon`$ are finite in number: $`(\xi)\mathfrak D(2\mathfrak n)\mathfrak a_c`$ is integral at the actual common translation level $`2\mathfrak n\mathfrak a_c`$, and has norm $`2^dD N\mathfrak n\,x_\rho`$. Each ideal has only finitely many generator classes modulo unit squares. [Common actual Fourier period in WM9](weighted-moments-and-the-spherical-energy-projection.md#the-deep-half-of-the-scalar-mean-square).

## Consequence for the signed spectrum

For the explicit polarized transform of CR6 at $`T=\sqrt D`$, almost every real $`t`$ satisfies
```math
 |Z_e(1/2+it)-Z_{e,\theta}^{>\sqrt D}(1/2+it)|
 \le C_{B,b,\theta}^d e^{-bd|t|}\bar e
       \left[D^{1/4-\epsilon}+D^{1/4}(\eta_-+\eta_+)\right].         \tag{HB4}
```
For the transform $`Z_{e,\theta}^{>1}`$ the same estimate holds with $`\eta_-`$ alone. Indeed on the original lower band use the polarization majorant $`Q_\theta e_0`$ of HMS4. Its two real translates have preimages in $`I_-^+`$. The good input there has essential supremum $`C_\theta^dD^{1-2\epsilon}\bar e`$ by HB1–HB2 and integral at most $`\bar e`$. Its $`L^2`$ norm is thus at most $`C_\theta^dD^{1/2-\epsilon}\bar e`$, also after the probability-preserving average $`Q_\theta`$. Apply HMS1 and $`K\le C_B^d/\sqrt D`$ to the truncated kernel to obtain the $`D^{1/4-\epsilon}`$ term after absorbing its logarithm and spectral growth as in HMS4. The excluded input costs at most $`C_B^d(1+|t|)^{2d+1}D^{1/4}\eta_-\bar e`$ by FRE1. Outside the lower band the nonconstant remainder saves $`D^\epsilon`$ pointwise. For $`T=1`$ the remaining radial terms on $`U\le1`$ have modulus at most two. For $`T=\sqrt D`$, the retained radial terms reach $`2D^{1/4-\epsilon}`$ only on the upper band or its boundary. There the integral of the polarized intensity is at most $`C_\theta^d`$ times the actual mass on $`I_+^+`$, just computed by HB3. Finally the multiplier bound in CR6 absorbs the spectral polynomial. [Truncated Haar estimate and the real translates HMS1–HMS5](haar-spectral-mass-after-cusp-truncation.md). [Remainder FRE1–FRE5](a-fourth-root-bound-for-the-nonconstant-eisenstein-remainder.md).

The unknowns in HB4 are the horizontally concentrated share in HB2 and the finite sum of actual coefficients in the upper band. Their required decay along bounded-Salem sequences remains open.
