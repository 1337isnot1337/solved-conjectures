# Haar mass and Fourier cost of lowering the adapted cusp

Let $`F`$ be the totally real trace field of degree $`d>1`$, discriminant $`D`$, root discriminant $`r=D^{1/d}`$ and absolute different $`\mathfrak D`$. At the identity adapted cusp the embedded strip starts at $`Y=\prod_\sigma\mathop{\rm Im}z_\sigma>1/D`$. Let $`\Gamma=\mathrm{SL}(O_F\oplus\mathfrak D)`$ and $`\mathscr U(u)`$ be the union over its rational lines of cusp regions of normalized height at least $`u`$, with height $`DY`$ at infinity. For $`u>0`$ its normalized Haar probability satisfies
```math
 \mu(\mathscr U(u))\le\min\left(1,
 \frac{C^d}{u\sqrt D}
       \left(\frac{e\log D}{2(d-1)}\right)^{d-1}\right).              \tag{AH1}
```
The same holds for its full preimage on any finite-index adapted cover. Along $`d,r\to\infty`$, even $`u=C_0^{-d}`$ for fixed $`C_0\ge1`$ gives probability at most $`D^{-1/2+o(1)}`$. A positive lower limit for this probability requires $`u\le D^{-1/2+o(1)}`$. A sufficient cutoff for full coverage is
```math
                            u=(\pi/4)^d/D.                              \tag{AH2}
```

On the original identity patch use the even-degree, finite-split unweighted packet and notation of FC1. Write $`T_u`$ for synthesis into the **unfolded strip** $`Y>u/D`$ and $`T_{{\rm mix},u}`$ for its nonconstant quaternion terms. For any fixed $`0<c\le1`$ and $`c^d/D\le u\le1`$, uniformly along the same bounded-Salem sequences,
```math
 hL\|T_{{\rm mix},u}\|_{\rm HS}^2\le C_{B,c}^d\frac{\kappa'}L D^{-3}u^{-3},
 \qquad hL\|T_u\|_{\rm HS}^2\le C_{B,c}^d\frac{\kappa'}L
                       \bigl(D^{-2}+D^{-3}u^{-3}\bigr).                 \tag{AH3}
```
At the covering cutoff AH2 the mixed bound loses all three powers of $`D`$ saved at $`u=1`$. AH1 concerns Haar probability. The period-energy fraction requires information about the integrand. [Identity-cusp spectrum and normalization FC1–FC9](full-fourier-spectrum-of-the-adapted-cusp.md).

## Ideal classes, widths and normalized height

For a nonzero rational column $`v=(a,c_1)`$ put $`\mathfrak j=aO_F+c_1\mathfrak D^{-1}`$. In coordinates $`w=g^{-1}z`$ for any $`g\in\mathrm{SL}_2(F)`$ with first column $`v`$ set
```math
 U_v=D(N\mathfrak j)^2\prod_\sigma\mathop{\rm Im}w_\sigma
     =\frac{D(N\mathfrak j)^2 Y}{\prod_\sigma|a_\sigma-c_{1,\sigma}z_\sigma|^2}.
                                                                         \tag{AH4}
```
This is invariant under rescaling $`v`$. The group $`\Gamma`$ preserves the content ideal and permutes the height functions. Conjugating the upper unipotent of parameter $`t`$ by $`g`$ gives diagonal deviations $`\pm ac_1t`$ and off-diagonal entries $`a^2t,-c_1^2t`$. These must lie respectively in $`O_F,\mathfrak D^{-1},\mathfrak D`$, equivalently $`t\mathfrak D\mathfrak j^2\subset O_F`$. The translation ideal $`\mathfrak D^{-1}\mathfrak j^{-2}`$ therefore has covolume $`1/(\sqrt D(N\mathfrak j)^2)`$. The determinant of two independent columns belongs to $`\mathfrak D\mathfrak j\mathfrak j'`$, so the determinant inequality in each upper half-plane gives $`U_vU_{v'}\le1`$. This explains the disjoint normalized threshold $`1`$. [Determinant bound EF9](full-level-genus-fourier-coefficients.md).

The orbits of rational lines correspond to ordinary ideal classes. Their saturated submodules in $`P=O_F\oplus\mathfrak D`$ are $`\mathfrak j^{-1}v`$. Each torsion-free rank-one quotient is projective over the Dedekind domain and splits off. Its class is determined by $`\det P`$ and the class of $`\mathfrak j`$. Two equal ideal classes thus give isomorphisms of the two summands and an automorphism of $`P`$ carrying one line to the other. Correct its unit determinant on the complementary summand. Every class occurs. For an integral ideal $`\mathfrak j`$, choose $`0\ne a\in\mathfrak j`$ and use the Chinese remainder theorem on the ideal $`\mathfrak D\mathfrak j`$ to choose $`c_1`$ in it with exact valuation $`v_{\mathfrak p}(\mathfrak D\mathfrak j)`$ at each of the finitely many primes where $`v_{\mathfrak p}(a)>v_{\mathfrak p}(\mathfrak j)`$. This gives the prescribed content. The splitting also gives the full unit group in the line stabilizer, acting on the complement by inverse units and on the cusp heights by unit squares.

## Volume and covering

Write $`R_F,h_F`$ for the ordinary regulator and class number. In coordinates $`\log y_1,\ldots,\log y_{d-1},l=\sum_\sigma\log y_\sigma`$, the height part of the hyperbolic volume element is $`e^{-l}dl\,d\log y_1\cdots d\log y_{d-1}`$. The unit squares have fundamental log volume $`2^{d-1}R_F`$ in the first $`d-1`$ coordinates. Multiply the horizontal translation covolume by this volume and integrate $`e^{-l}`$ above $`\log(u/(D(N\mathfrak j)^2))`$. The unfolded volume per cusp is $`2^{d-1}R_F\sqrt D/u`$ up to an absolute ineffective-sign factor. Overlaps only lower the volume of the image. In this real measure the ambient volume is $`D^{3/2}\zeta_F(2)`$ up to absolute factors to the degree. Indeed the finite stabilizer of $`P`$ is locally conjugate in $`\mathrm{GL}_2`$ to the standard maximal compact with equal Haar measure, and strong approximation for $`\mathrm{SL}_2`$ identifies the real quotient with the adelic component. [Probability volume and finite compact conventions EC2–EC3](covariance-outside-the-unit-return-sector.md#a-cusp-at-the-adapted-compact-level).

Summing over $`h_F`$ cusps gives probability at most $`C^dh_F R_F/(Du)`$. The analytic class number formula is $`h_F R_F=2^{1-d}\sqrt D\,\mathop{\rm Res}_{s=1}\zeta_F(s)`$. Louboutin’s Theorem 1(1) bounds the residue of every degree-$`d`$ number field, $`d>1`$, by $`(e\log D/(2(d-1)))^{d-1}`$. This proves AH1, since normalized Haar probability on a finite cover pushes forward to normalized Haar probability on the base. The logarithm of the residue majorant is $`O(d\log(2+\log r))=o(\log D)`$ as $`r\to\infty`$. [Class number conventions](auxiliary-norm-one-class-mass.md#2-exact-residue-and-regulator-conversion). [Louboutin, Canadian Journal of Mathematics 53 (2001), Theorem 1(1), p. 1195](https://doi.org/10.4153/CJM-2001-045-5).

At $`z_\sigma=x_\sigma+iy_\sigma`$ send $`(a,c_1)\in O_F\oplus\mathfrak D`$ to the real pairs $`((a_\sigma-x_\sigma c_{1,\sigma})/\sqrt{y_\sigma},c_{1,\sigma}\sqrt{y_\sigma})`$. The real maps have determinant one, leaving lattice covolume $`D^2`$. Minkowski's theorem on a product of $`d`$ disks gives a nonzero pair with common radius $`t`$ at $`t^{2d}=4^dD^2/\pi^d`$ by passage to the limit. The denominator of AH4 divided by $`Y`$ is at most $`t^{2d}`$ and the coordinate ideal is integral. This proves AH2, corresponding to physical height $`(\pi/4)^d/D^2`$ at infinity. [Product-of-disks reduction for the standard lattice](global-upper-bound-for-the-genus-multiplication-norm.md#3-the-region-outside-all-deep-cusps).

## Fourier mass below the disjoint cutoff

Integrate over the upper triangular stabilizer of the identity patch, counting overlaps with multiplicity. The original horizontal coefficients, unit-square generator orbits and measure in FC9 are unchanged. Set $`A=N\eta`$ and $`A_0=D/u`$. The archimedean weight becomes $`J_d((A/A_0)^{1/d})`$. Up to $`A\le D^4`$, FC7 applies with the same two powers, $`(A/D)^{3/2}`$ up to $`D`$ and $`(A/D)^4`$ above $`D`$. Indeed take Gram-discriminant exponent $`9`$ in SM2 and norm exponent $`4`$ in the divisor and greatest-common-divisor bounds. These are fixed powers, so only the exponential base changes.

For $`A\le D`$ the ideal sum after dividing out the factor $`C^d(\kappa'/L)D^{-2}`$ is at most $`C_B^d/D`$ as in FC1. For $`D\le A\le D^4`$ it is bounded, up to constants to the degree, by
```math
 D^{-4}\sum_{\mathfrak n}(N\mathfrak n)^2\min(1,(A_0/N\mathfrak n)^5)
       \le C_{B,c}^d D^{-4}A_0^3.
```
Use moments zero and five in FC8. With $`\eta_0=1/\log d`$ the bare sum is at most $`2A_0^{3+\eta_0}\zeta_F(1+\eta_0)`$ by splitting at $`A_0`$. Since $`A_0\le c^{-d}D^2`$, LF2 and SM4 absorb $`A_0^{\eta_0}\zeta_F(1+\eta_0)`$ into $`C_{B,c}^d`$. Above $`D^4`$ the elementary squared row bound is $`C^d A^{6+1/8}/L^2`$. Here $`A_0\le c^{-d}\sqrt A`$, and FC8 with moment sixteen saves $`C_c^d A^{-8}`$, so the tail ideal sum is at most $`C_c^d/D`$. The at most $`2^{d-1}`$ unit-square generators per ideal are included in the exponential constants. Multiplying by the factor from FC9 gives the first bound of AH3. The pure-binary trace is at most $`C_B^d(\kappa'/L)D^{-2}`$ independently of $`u`$, using PF12, the squared-divisor Euler sum and $`J_d(0)`$. The triangle inequality gives the second bound.

At $`u=C_0^{-d}`$ the same moments cost at most a constant to the degree for each fixed moment. The low-row count is unchanged, so FC2 continues to hold on this unfolded strip with an adjusted exponential base. FC3 also survives: the protected unit Gram can only increase as the strip expands and AH3 still makes the mixed term negligible in degree-root. A sum over different cusps would require the transformed finite coefficients at those cusps, their widths and the multiplicities of overlaps. [Adapted-cusp Gram and frequency estimates FC1–FC9](full-fourier-spectrum-of-the-adapted-cusp.md).
