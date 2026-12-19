# A pointwise rational-line count on both sides of height one

Let $`F`$ be a Salem trace field of degree $`d`$ and absolute discriminant $`D`$, with Salem measure bounded by a fixed $`B`$. Write $`U_\ell(z)`$ for the normalized height of a rational line on the maximal adapted Hilbert modular quotient, $`U=\max_\ell U_\ell(z)`$, and $`C_u(z)=\#\{\ell:U_\ell(z)\ge u\}`$. All counts pull back to finite covers. For fixed $`c>0`$, take $`u=c^d/D`$ and assume $`d,D^{1/d}\to\infty`$. Uniformly in the point,

```math
 C_u(z)\le C_{B,c}^{\,d}\sqrt D
 \begin{cases}
  1, & U\ge 1,
  \\ 1+\min\{\sqrt{DU},U^{-1/2}\}, & U\le 1 .
 \end{cases}                                                        \tag{SPC1}
```

In particular the bound below height one is $`C_{B,c}^dD^{3/4}`$. Its two height-dependent terms coincide at $`U=D^{-1/2}`$. The argument uses only the spherical series and applies before choosing a period intensity. [Height normalization HC2](second-moment-for-coverage-by-the-adapted-cusps.md#the-scalar-series-on-the-adapted-component). [Critical-line estimate FRE1](a-fourth-root-bound-for-the-nonconstant-eisenstein-remainder.md).

## Smoothing the positive count

Choose any maximizing line at the point and use its chart. Hold the imaginary coordinates fixed, so the displayed line has height $`U`$ on the entire horizontal torus. It can cease to be maximal elsewhere on that torus. Let $`P_w(U)`$ denote the horizontal probability mean of $`C_w`$ in this chart. Let $`Z`$ be a real centered Gaussian of variance $`2d`$, and put $`F_d(x)=\Pr(Z\le\log x)`$ for $`x>0`$. Monotonicity and symmetry give

```math
 C_u(z)\le 2\,\mathbb E C_{u e^Z}(z),\qquad
 F_d(x)=\frac1{2\pi i}\int_{(2)}
               \frac{e^{ds^2}}{s}\,x^s\,ds.                         \tag{SPC2}
```

Indeed $`F_d(x)\ge1/2`$ for $`x\ge1`$. For the Mellin identity, integrating the Gaussian step against $`x^{-s-1}dx`$ gives $`\mathbb E e^{-sZ}/s=e^{ds^2}/s`$ on each positive real-part line. At real part two, the positive Eisenstein series $`\sum_\ell U_\ell(z)^2`$ is finite, justifying summation inside the integral by absolute convergence.

## The horizontal mean at random thresholds

For a nonzero integral ideal $`\mathfrak b`$ write $`n=N\mathfrak b`$ and $`\varphi_F(\mathfrak b)=|(O_F/\mathfrak b)^\times|`$. By HSC2,

```math
 P_w(U)=1_{\{U\ge w\}}+\frac U{\sqrt D}
       \sum_{\mathfrak b}\varphi_F(\mathfrak b)\,V_d(wUn^2),
 \qquad V_d(t)=\mathop{\mathrm{vol}}\{v:\prod_j(1+v_j^2)\le t^{-1}\}.
```

The volume vanishes for $`t\ge1`$ and is at most $`\pi^d/t`$ by integrating $`\prod_j(1+v_j^2)^{-1}`$. Set $`\eta=1/\log d`$. Using $`\varphi_F(\mathfrak b)\le n`$ and $`\sum_{n\le X}1/n\le X^\eta\zeta_F(1+\eta)`$, where the sum is over ideals and is empty for $`X<1`$, gives for every $`w>0`$

```math
 P_w(U)\le1+
 \frac{\pi^d\zeta_F(1+\eta)}{w\sqrt D}(wU)^{-\eta/2},
 \qquad \mathbb E P_{u e^Z}(U)\le C_{B,c}^{\,d}\sqrt D .             \tag{SPC3}
```

For the second estimate, $`U\ge(\pi/4)^d/D`$, $`D^\eta\le C_B^d`$ and $`\zeta_F(1+\eta)\le C_B^d`$. Inserting $`w=u e^Z`$ costs the Gaussian moment $`\mathbb E e^{-(1+\eta/2)Z}=\exp(d(1+\eta/2)^2)`$. Thus arbitrarily low random thresholds are included. [Horizontal count HSC2](horizontal-mean-of-the-rational-line-count.md). [Covering height AH2](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md). [Moving Euler estimate SM4](second-moment-of-realized-rank-one-returns.md). [Discriminant bound LF2](relative-lvalue-damping.md).

## The fluctuation on a fixed horizontal torus

Let $`E(z,s)=\sum_\ell U_\ell(z)^s`$ initially for $`\mathop{\mathrm{Re}}s>1`$. Its nonconstant part in the chosen chart is $`R_U(z,s)=E(z,s)-U^s-\phi(s)U^{1-s}`$. At real part two the exact constant term, absolute convergence, and SPC2 give

```math
 \mathbb E\big[C_{ue^Z}(z)-P_{ue^Z}(U)\big]
    =\frac1{2\pi i}\int_{(1/2)}
              \frac{e^{ds^2}}s\,u^{-s}R_U(z,s)\,ds .                \tag{SPC4}
```

To move the original line of integration from two to one half, GS4 shows that $`\Lambda_F(2s)R_U(z,s)`$ is entire and bounded at large ordinates on this fixed vertical strip for fixed $`F,z`$. The subtraction includes the residue at one. The reciprocal of $`\zeta_F(2s)`$ has at most polynomial growth there at fixed field by the zero-free-line estimate used in HSC1, and its value at $`s=1/2`$ is a zero. Stirling bounds the inverse archimedean gamma factors by an exponential times a polynomial in the ordinate at fixed field. The Gaussian makes the horizontal end integrals tend to zero, so this contour shift introduces no field-dependent loss in the final estimate. [Completed remainder GS3–GS4](global-critical-mean-square-of-the-period-energy.md#subtracting-the-maximal-line). [Fixed-field reciprocal zeta bound HSC1](horizontal-mean-of-the-rational-line-count.md).

In SPC4 the chart line is maximal at the original point, so FRE1 applies there. For $`U\le D`$ its height factor is $`1+\min(\sqrt{DU},U^{-1/2})`$, and for $`U>D`$ it is $`(D/U)^{3/2}`$. Its remaining factor is $`C_B^d(1+|t|)^{2d+1}`$ at $`s=1/2+it`$. The modulus of the kernel is bounded by $`2u^{-1/2}e^{d/4-dt^2}`$, and integrating the product contributes at most $`C_B'^d u^{-1/2}`$ times the height factor. For example, $`(1+|t|)^2e^{-t^2/2}`$ has an absolute finite supremum. For $`U\ge1`$ the height factor is at most two, and $`u^{-1/2}=c^{-d/2}\sqrt D`$. Combining SPC2–SPC4 proves SPC1. No horizontal averaging of the input point or its maximal line remains in the bound.
