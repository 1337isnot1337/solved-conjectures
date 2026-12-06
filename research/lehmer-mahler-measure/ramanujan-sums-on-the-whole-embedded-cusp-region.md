# Rational-line multiplicity on the whole region of maximal height above one

Use the bounded-Salem, even-degree hypotheses of WM7, with $`d=[F:\mathbb Q]`$, $`D=|\mathop{\rm disc}F|`$ and $`d,D^{1/d}\to\infty`$. Fix $`c>0`$, set $`u=c^d/D`$, and let $`C_u`$ count rational lines of normalized height at least $`u`$. Write $`U_*`$ for the maximal height and $`e`$ for any finite nonnegative sum of actual squared weight-three synthesis outputs of mean $`\bar e`$ on the adapted cover. Then

```math
 \int_{U_*>1} C_u e\,d\mu\le D^{1/2+o(1)}\bar e .                    \tag{HCF1}
```

This estimates the count on the union of all embedded maximal cusps, including every finite sheet. Replacing $`C_u`$ by its horizontal mean at each shape incurs total error at most $`C_{B,c,\epsilon}^d D^{1/2+2\epsilon}\bar e`$ for any fixed $`0<\epsilon<1/2`$, even after taking the absolute value of each horizontal covariance separately. Frequencies whose scaled sum of absolute values exceeds $`T\ge0`$ contribute at most this bound times $`e^{-\pi T/2}`$. [Heights and actual intensities WM1–WM5](weighted-moments-and-the-spherical-energy-projection.md). [Horizontal mean HSC1–HSC5](horizontal-mean-of-the-rational-line-count.md).

## Fourier coefficients at a fixed height and shape

At a rational line take the maximal translation ideal $`\mathfrak a`$, physical heights $`v=(v_j)`$, and normalized height $`y=(\prod_j v_j)/N\mathfrak a`$. For $`0\ne\xi\in\mathfrak D^{-1}\mathfrak a^{-1}`$ write $`\lambda=(v_j\xi_j)`$ and $`\mathfrak m=(\xi)\mathfrak D\mathfrak a`$, where $`\mathfrak D`$ is the different. Use probability Fourier coefficients on the horizontal torus, with character $`e^{2\pi i\mathop{\rm Tr}(\xi x)}`$. Put $`\Omega_t=\{w:\prod_j(1+w_j^2)\le1/t\}`$ and use the Euclidean Fourier transform with phase $`e^{-2\pi i\lambda\cdot w}`$. For $`n=N\mathfrak b`$ the exact coefficient is

```math
 \widehat C_u(\xi)=\frac y{\sqrt D}\sum_{n\le(uy)^{-1/2}}
    c_{\mathfrak b}(\mathfrak m)\widehat{1_{\Omega_{uy n^2}}}(\lambda),
 \qquad c_{\mathfrak b}(\mathfrak m)=
    \sum_{\mathfrak l\mid(\mathfrak b,\mathfrak m)}
       N\mathfrak l\,\mu_F(\mathfrak b/\mathfrak l).                    \tag{HCF2}
```

The outer sum runs over integral ideals. For slopes with denominator dividing $`\mathfrak l`$, the character sum on $`\mathfrak a\mathfrak l^{-1}/\mathfrak a`$ is its order $`N\mathfrak l`$ if $`\mathfrak l\mid\mathfrak m`$ and zero otherwise by trace duality. Möbius inversion gives $`c_{\mathfrak b}`$. Tiling the real horizontal space by translates of a period cell gives the Fourier integral and factor $`y/\sqrt D`$ as in CM4. The region is symmetric in the displacement and the displayed line contributes only at zero frequency. [Slope formula and tiling CM3–CM4](cusp-multiplicity-on-the-period-energy.md#slopes-at-a-given-rational-line).

For $`a=1/2+\epsilon`$ let $`J_a=\int_{\mathbb R}(1+w^2)^{-a}dw`$. Then $`\mathop{\rm vol}(\Omega_t)\le J_a^d t^{-a}`$. Along the coordinate of largest $`|\lambda_j|`$, each nonempty fiber is an interval. Its oscillatory integral has modulus at most $`1/(\pi|\lambda_j|)`$, and its projection lies in the corresponding region in $`d-1`$ coordinates. Thus $`|\widehat{1_{\Omega_t}}(\lambda)|\le C_\epsilon^d t^{-a}/(1+\|\lambda\|_\infty)`$. Moreover

```math
 \sum_{\mathfrak b}|c_{\mathfrak b}(\mathfrak m)|(N\mathfrak b)^{-2a}
 \le \zeta_F(2a)\sum_{\mathfrak l\mid\mathfrak m}(N\mathfrak l)^{1-2a}
 \le \zeta(2a)^d\tau_F(\mathfrak m).
```

Here $`\tau_F`$ counts integral ideal divisors. Therefore at every shape

```math
 |\widehat C_u(\xi)|\le C_\epsilon^d\sqrt{\frac y{Du}}(uy)^{-\epsilon}
   \frac{\tau_F(\mathfrak m)}{1+\|\lambda\|_\infty}.                  \tag{HCF3}
```

## Damping the frequency differences of the actual intensity

Average the squared outputs over each horizontal torus and the finite branches above it. A common translation subideal may be used for all branches. The pulled-back count pairs only with frequencies in the dual of the maximal translation ideal. For such $`\xi`$ let $`\widehat e_v(\xi)`$ denote the branch-averaged coefficient. Positivity of the weights and Cauchy–Schwarz give

```math
 |\widehat e_v(\xi)|\le 2^{3d}e^{-\pi\|\lambda\|_1}\langle e_{v/2}\rangle_x .
                                                                    \tag{HCF4}
```

Indeed terms in a squared holomorphic Fourier expansion have two frequencies $`\nu,\nu'`$ in the same signed positive cone with $`\nu-\nu'=\xi`$. Halving all imaginary coordinates leaves exponential damping $`\exp(-\pi\sum_j v_j(|\nu_j|+|\nu'_j|))\le e^{-\pi\|\lambda\|_1}`$. The invariant square at $`v`$ carries $`2^{3d}`$ times its height factor at $`v/2`$. For a fixed difference the remaining products of coefficients at $`v/2`$ sum in absolute value to at most their full squared norm by Cauchy–Schwarz under translation of the index. Parseval identifies this norm with the horizontal mean. This reasoning applies to each weight and branch before averaging. [Fourier cones and branch periods WM3–WM5](weighted-moments-and-the-spherical-energy-projection.md#a-positive-all-cusp-dirichlet-series-for-the-actual-intensity).

The divisor bound $`\tau_F(\mathfrak m)\le C_\epsilon^d(N\mathfrak m)^\epsilon`$ is uniform. For a prime ideal of norm $`q\ge2^{1/\epsilon}`$, $`k+1\le q^{\epsilon k}`$ for all $`k\ge0`$. Among the smaller prime ideals at most $`d`$ lie over each of the finitely many rational primes below this threshold, and $`\sup_k(k+1)2^{-\epsilon k}<\infty`$. We have $`N\mathfrak m=(D/y)\prod_j|\lambda_j|`$, so the product of coordinate powers is bounded by $`C_\epsilon^d\exp(\pi\|\lambda\|_1/4)`$.

Each translated unit cube contains at most $`C^d(1+\sqrt{D/y}+\sqrt D/y)`$ points of the scaled base dual. Its preimage under scaling is a box in $`\mathfrak D^{-1}\mathfrak a^{-1}`$ with product of half-widths divided by the ideal norm at most $`D/y`$, as required by GI1. Summing $`e^{-\pi\|\lambda\|_1/4}`$ over the cubes costs another constant to the degree because the weight factors by coordinate. This yields, for $`1\le y\le1/u`$,

```math
 \sum_{\|\lambda\|_1>T}|\widehat C_u(\xi)\widehat e_v(-\xi)|
 \le C_{B,c,\epsilon}^d D^{1/2+2\epsilon}e^{-\pi T/2}
                 \langle e_{v/2}\rangle_x .                            \tag{HCF5}
```

Indeed HCF3 contributes $`\sqrt{y/(Du)}(uy)^{-\epsilon}`$ and the divisor bound contributes $`(D/y)^\epsilon`$. Here $`(uy)^{-\epsilon}(D/y)^\epsilon\le c^{-\epsilon d}D^{2\epsilon}`$. The remaining factor $`\sqrt y(1+\sqrt{D/y}+\sqrt D/y)`$ is at most $`(c^{-d/2}+2)\sqrt D`$. The exponential in HCF4 pays for both cube summation and the displayed tail. Absolute convergence justifies the Fourier pairing with the bounded sharp count. [Translated ideal-box estimate GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates).

## Integrating over the disjoint cusps

If $`y>1/u`$ and $`u\le1`$, only the displayed line is counted. On $`U_*>1`$ the unique maximizing line supplies complete horizontal tori in disjoint maximal cusps. There $`P_u(y)=1+A_u(y)`$ is their count mean. By HSC2, $`P_u(y)\le1+C_{B,c}^d\sqrt D`$ throughout $`y>1`$ for all sufficiently large fields. Indeed $`V_d(t)\le\pi^d/t`$, $`\varphi_F(\mathfrak b)\le N\mathfrak b`$ and the contributing denominator norms are at most $`u^{-1/2}`$. Their reciprocal sum is bounded by $`u^{-1/(2\log d)}\zeta_F(1+1/\log d)\le C_{B,c}^d`$. [Prime-ideal estimate SM4](second-moment-of-realized-rank-one-returns.md). [Trace discriminant bound LF2](relative-lvalue-damping.md).

At each shape HCF5 with $`T=0`$ bounds the discrepancy between $`\langle C_u e_v\rangle_x`$ and $`P_u(y)\langle e_v\rangle_x`$. The integral of its majorant uses

```math
 \int_{U_*>1}\langle e_{v/2}\rangle_x\,d\mu
 =2^{-d}K\int_{2^{-d}}^\infty H_e(t)\frac{dt}{t^2}
 =2^{-d}\int C_{2^{-d}}e\,d\mu\le\pi\bar e .                         \tag{HCF6}
```

Halving the heights preserves the unit shape and sends $`y`$ to $`2^{-d}y`$. The unfolded measure is $`K\,dy/y^2`$ after averaging over shape, cusp and branches. The last inequality follows from angular packing $`C_v\le\pi/v`$ for $`v\le1`$. Thus the total absolute horizontal covariance and the integrated high-frequency truncation error satisfy the stated bounds. Adding the radial term and letting $`\epsilon\downarrow0`$ after the field limit proves HCF1. The region $`U_*\le1`$ remains open at the full covering cutoff, where the maximizing chart can change along one horizontal torus. [Unfolding WM4 and angular packing WM8](weighted-moments-and-the-spherical-energy-projection.md#how-many-cusp-sectors-can-overlap).
